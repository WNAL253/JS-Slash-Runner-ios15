// Safari 15.4 / iOS 15 WebKit ES-Module & Script Compatibility Loader
// 1. Fetches remote ES modules (import 'https://...' / import('https://...')) via parent fetch (Tauri IPC/proxy)
//    with concurrency limiting and cycle detection.
// 2. Lexes JS accurately and rewrites:
//    - Safari 16.4+ regex lookbehind literals /(?<=...) /(?<!...) and /v flag literals -> new RegExp(...)
//    - When window.localStorage / sessionStorage / indexedDB is null/blocked in iOS 15.4 iframes,
//      rewrites storage references to window.__TT_LS__ / __TT_SS__ / __TT_IDB__ (backed by parent storage).
//    - Static & dynamic import specifiers to recursively transpiled Blob (or Data URL fallback) modules.
// 3. Intercepts dynamically appended remote <script src="https://..."> elements (appendChild/insertBefore/append/prepend)
//    so classic scripts (e.g., auto-updating loaders) also get Safari 15.4 lookbehind + storage compatibility.
(function installIos15ModuleLoader(globalObj) {
    if (globalObj.__TT_IOS15_MODULE_LOADER_INSTALLED__) return;
    globalObj.__TT_IOS15_MODULE_LOADER_INSTALLED__ = true;

    const REGEX_PREV_KEYWORDS = new Set([
        'return', 'throw', 'case', 'in', 'instanceof', 'typeof', 'void',
        'delete', 'new', 'yield', 'await', 'of', 'else', 'do', 'export', 'default',
    ]);

    const DECL_KEYWORDS = new Set(['var', 'let', 'const', 'function', 'class', 'import']);
    const METHOD_PREFIX_KEYWORDS = new Set(['async', 'static', 'get', 'set', 'function']);
    const STORAGE_MAP = {
        localStorage: 'window.__TT_LS__',
        sessionStorage: 'window.__TT_SS__',
        indexedDB: 'window.__TT_IDB__',
    };
    const GLOBAL_OBJ_NAMES = new Set(['window', 'globalThis', 'self']);

    function isIdentStart(code) {
        return (code >= 65 && code <= 90) || (code >= 97 && code <= 122) || code === 95 || code === 36 || code > 127;
    }

    function isIdentPart(code) {
        return isIdentStart(code) || (code >= 48 && code <= 57);
    }

    function isSpace(code) {
        return code === 32 || code === 9 || code === 10 || code === 13 || code === 12 || code === 11 || code === 0xa0;
    }

    function regexNeedsPolyfill(pattern, flags) {
        if (flags.includes('v')) return true;
        let inClass = false;
        for (let i = 0; i < pattern.length; i++) {
            const ch = pattern[i];
            if (ch === '\\') {
                i++;
                continue;
            }
            if (inClass) {
                if (ch === ']') inClass = false;
                continue;
            }
            if (ch === '[') {
                inClass = true;
                continue;
            }
            if (ch === '(' && pattern[i + 1] === '?' && pattern[i + 2] === '<') {
                const next = pattern[i + 3];
                if (next === '=' || next === '!') return true;
            }
        }
        return false;
    }

    function canStartRegex(prevType, prevValue) {
        if (!prevType) return true;
        if (prevType === 'ident') return REGEX_PREV_KEYWORDS.has(prevValue);
        if (prevType === 'number' || prevType === 'string' || prevType === 'regex' || prevType === 'template') return false;
        if (prevType === 'punct') {
            if (prevValue === ')' || prevValue === ']' || prevValue === '}' || prevValue === '++' || prevValue === '--') {
                return false;
            }
            return true;
        }
        return true;
    }

    /**
     * Single-pass JS scanner/rewriter that handles comments, strings, nested template literals,
     * and regex literals without corrupting string/comment contents.
     *
     * @param {string} code
     * @param {{
     *   rewriteLookbehind?: boolean,
     *   patchStorage?: boolean,
     *   collectImports?: boolean,
     *   rewriteDynamicImport?: boolean,
     *   baseUrl?: string,
     * }} [options]
     */
    function transpileForSafari15(code, options) {
        const opts = options || {};
        const rewriteLookbehind = opts.rewriteLookbehind !== false;
        const patchStorage = Boolean(opts.patchStorage);
        const collectImports = Boolean(opts.collectImports);
        const rewriteDynamicImport = Boolean(opts.rewriteDynamicImport);
        const baseUrl = opts.baseUrl || '';

        const len = code.length;
        const edits = []; // { start, end, text }
        const staticImports = []; // { start, end, quote, spec }

        // Template brace depth stack: each entry is open `{` count inside a `${...}` expression.
        const templateStack = [];

        let i = 0;
        let prevType = '';
        let prevValue = '';
        let prev2Type = '';
        let prev2Value = '';
        let prevEnd = 0;

        // Track static `import` / `export` statement context to locate module specifier strings.
        // 0=none, 1=saw import/re-export, 2=saw from, 3=just closed brace of import/export { ... }
        let importStmtMode = 0;
        let parenDepthAtStmt = 0;
        let braceDepthAtStmt = 0;

        function pushToken(type, value, start, end) {
            prev2Type = prevType;
            prev2Value = prevValue;
            prevType = type;
            prevValue = value;
            prevEnd = end;
        }

        function peekNextNonSpace(pos) {
            let p = pos;
            let crossedNewline = false;
            while (p < len) {
                const c = code.charCodeAt(p);
                if (isSpace(c)) {
                    if (c === 10 || c === 13) crossedNewline = true;
                    p++;
                    continue;
                }
                if (c === 47 && code.charCodeAt(p + 1) === 47) {
                    p += 2;
                    while (p < len && code.charCodeAt(p) !== 10) p++;
                    continue;
                }
                if (c === 47 && code.charCodeAt(p + 1) === 42) {
                    p += 2;
                    while (p < len && !(code.charCodeAt(p) === 42 && code.charCodeAt(p + 1) === 47)) {
                        if (code.charCodeAt(p) === 10 || code.charCodeAt(p) === 13) crossedNewline = true;
                        p++;
                    }
                    p += 2;
                    continue;
                }
                return { ch: code[p], pos: p, crossedNewline };
            }
            return { ch: '', pos: len, crossedNewline };
        }

        function peekNextNonSpaceChar(pos) {
            return peekNextNonSpace(pos).ch;
        }

        function readString(startPos, quoteChar) {
            let p = startPos + 1;
            while (p < len) {
                const ch = code[p];
                if (ch === '\\') {
                    p += 2;
                    continue;
                }
                if (ch === quoteChar) {
                    return p + 1;
                }
                p++;
            }
            return len;
        }

        function readTemplateSegment(startPos) {
            let p = startPos;
            while (p < len) {
                const ch = code[p];
                if (ch === '\\') {
                    p += 2;
                    continue;
                }
                if (ch === '`') {
                    return { end: p + 1, entersExpr: false };
                }
                if (ch === '$' && code[p + 1] === '{') {
                    return { end: p + 2, entersExpr: true };
                }
                p++;
            }
            return { end: len, entersExpr: false };
        }

        // Scan from an opening '(' to its matching ')' and inspect the next non-space token after ')'.
        function peekAfterMatchingParen(openParenPos) {
            let p = openParenPos + 1;
            let depth = 1;
            while (p < len && depth > 0) {
                const c = code.charCodeAt(p);
                if (c === 34 || c === 39) {
                    p = readString(p, code[p]);
                    continue;
                }
                if (c === 96) {
                    // Simple skip for template literal inside parens
                    p++;
                    while (p < len) {
                        const tc = code[p];
                        if (tc === '\\') { p += 2; continue; }
                        if (tc === '`') { p++; break; }
                        p++;
                    }
                    continue;
                }
                if (c === 47) {
                    const nx = code.charCodeAt(p + 1);
                    if (nx === 47) {
                        p += 2;
                        while (p < len && code.charCodeAt(p) !== 10) p++;
                        continue;
                    }
                    if (nx === 42) {
                        p += 2;
                        while (p < len && !(code.charCodeAt(p) === 42 && code.charCodeAt(p + 1) === 47)) p++;
                        p += 2;
                        continue;
                    }
                }
                if (c === 40) depth++;
                else if (c === 41) depth--;
                p++;
            }
            return peekNextNonSpace(p);
        }

        function isDynamicImportCall(openParenPos) {
            if (prevValue === '.' || prevValue === '?.') return false;
            if (prevType === 'ident' && METHOD_PREFIX_KEYWORDS.has(prevValue)) return false;
            if (prevValue === '*') return false;
            const after = peekAfterMatchingParen(openParenPos);
            // `import(...) {` on the same line (or with no separator) is an object/class method definition,
            // never a dynamic import() call expression.
            if (after.ch === '{' && !after.crossedNewline) return false;
            return true;
        }

        while (i < len) {
            const c = code.charCodeAt(i);

            // Whitespace
            if (isSpace(c)) {
                i++;
                continue;
            }

            // Comments or Regex or Division
            if (c === 47) { // '/'
                const next = code.charCodeAt(i + 1);
                if (next === 47) { // '//'
                    i += 2;
                    while (i < len && code.charCodeAt(i) !== 10) i++;
                    continue;
                }
                if (next === 42) { // '/*'
                    i += 2;
                    while (i < len && !(code.charCodeAt(i) === 42 && code.charCodeAt(i + 1) === 47)) i++;
                    i += 2;
                    continue;
                }

                if (canStartRegex(prevType, prevValue)) {
                    const start = i;
                    let p = i + 1;
                    let inClass = false;
                    let validRegex = false;
                    while (p < len) {
                        const ch = code[p];
                        if (ch === '\\') {
                            p += 2;
                            continue;
                        }
                        if (ch === '\n' || ch === '\r') {
                            break;
                        }
                        if (inClass) {
                            if (ch === ']') inClass = false;
                            p++;
                            continue;
                        }
                        if (ch === '[') {
                            inClass = true;
                            p++;
                            continue;
                        }
                        if (ch === '/') {
                            validRegex = true;
                            p++;
                            break;
                        }
                        p++;
                    }
                    if (validRegex) {
                        const patternEnd = p - 1;
                        let flagsEnd = p;
                        while (flagsEnd < len && isIdentStart(code.charCodeAt(flagsEnd))) flagsEnd++;
                        const pattern = code.slice(start + 1, patternEnd);
                        const flags = code.slice(p, flagsEnd);
                        if (rewriteLookbehind && regexNeedsPolyfill(pattern, flags)) {
                            const needLeadSpace = prevType === 'ident' && prevEnd === start;
                            const replacement = (needLeadSpace ? ' ' : '')
                                + `new RegExp(${JSON.stringify(pattern)},${JSON.stringify(flags)})`;
                            edits.push({ start, end: flagsEnd, text: replacement });
                        }
                        pushToken('regex', '', start, flagsEnd);
                        i = flagsEnd;
                        continue;
                    }
                }
                // Division operator
                const isAssign = next === 61;
                const end = isAssign ? i + 2 : i + 1;
                pushToken('punct', isAssign ? '/=' : '/', i, end);
                i = end;
                continue;
            }

            // String literals
            if (c === 34 || c === 39) { // " or '
                const quote = code[i];
                const start = i;
                const end = readString(start, quote);
                const rawInner = code.slice(start + 1, end - 1);

                if (collectImports && importStmtMode > 0 && parenDepthAtStmt === 0 && braceDepthAtStmt === 0) {
                    // `import 'spec'` (mode 1 right after import) OR `import/export ... from 'spec'` (mode 2 right after from)
                    if ((importStmtMode === 1 && prevType === 'ident' && prevValue === 'import')
                        || (importStmtMode === 2 && prevType === 'ident' && prevValue === 'from')) {
                        staticImports.push({ start, end, quote, spec: rawInner });
                        importStmtMode = 0;
                    } else if (importStmtMode === 3) {
                        importStmtMode = 0;
                    }
                }
                pushToken('string', rawInner, start, end);
                i = end;
                continue;
            }

            // Template literals
            if (c === 96) { // '`'
                if (importStmtMode === 3) importStmtMode = 0;
                const start = i;
                const seg = readTemplateSegment(i + 1);
                if (seg.entersExpr) {
                    templateStack.push(0);
                    pushToken('punct', '${', start, seg.end);
                } else {
                    pushToken('template', '', start, seg.end);
                }
                i = seg.end;
                continue;
            }

            // Numbers
            if ((c >= 48 && c <= 57) || (c === 46 && code.charCodeAt(i + 1) >= 48 && code.charCodeAt(i + 1) <= 57)) {
                if (importStmtMode === 3) importStmtMode = 0;
                const start = i;
                i++;
                while (i < len) {
                    const ch = code.charCodeAt(i);
                    if ((ch >= 48 && ch <= 57) || (ch >= 65 && ch <= 90) || (ch >= 97 && ch <= 122) || ch === 46 || ch === 95) {
                        if ((ch === 101 || ch === 69) && (code[i + 1] === '+' || code[i + 1] === '-')) {
                            i += 2;
                            continue;
                        }
                        i++;
                        continue;
                    }
                    break;
                }
                pushToken('number', code.slice(start, i), start, i);
                continue;
            }

            // Identifiers & keywords
            if (isIdentStart(c)) {
                const start = i;
                i++;
                while (i < len && isIdentPart(code.charCodeAt(i))) i++;
                const ident = code.slice(start, i);

                // If we just closed `export { a, b }` or `import { a, b }`, only `from` continues the statement.
                if (importStmtMode === 3 && ident !== 'from') {
                    importStmtMode = 0;
                }

                // Track import/export statement state
                const isMemberProp = prevValue === '.' || prevValue === '?.';
                if (ident === 'import' && !isMemberProp) {
                    const nextInfo = peekNextNonSpace(i);
                    if (nextInfo.ch === '(') {
                        if (rewriteDynamicImport && isDynamicImportCall(nextInfo.pos)) {
                            edits.push({ start, end: i, text: 'window.__TT_DYN_IMPORT__' });
                        }
                    } else if (nextInfo.ch === '.') {
                        // import.meta
                    } else if (nextInfo.ch === ':' && (prevValue === '{' || prevValue === ',')) {
                        // Object literal key `{ import: ... }`
                    } else if (collectImports) {
                        importStmtMode = 1;
                        parenDepthAtStmt = 0;
                        braceDepthAtStmt = 0;
                    }
                } else if (collectImports && ident === 'export' && !isMemberProp) {
                    const nextCh = peekNextNonSpaceChar(i);
                    // Only `export { ... } from '...'` and `export * [as ns] from '...'` have a module specifier.
                    if (nextCh === '{' || nextCh === '*') {
                        importStmtMode = 1;
                        parenDepthAtStmt = 0;
                        braceDepthAtStmt = 0;
                    }
                } else if (collectImports && ident === 'from' && (importStmtMode === 1 || importStmtMode === 3) && parenDepthAtStmt === 0 && braceDepthAtStmt === 0) {
                    importStmtMode = 2;
                }

                // Patch localStorage / sessionStorage / indexedDB when broken in Safari 15.4 iframes
                if (patchStorage && Object.prototype.hasOwnProperty.call(STORAGE_MAP, ident)) {
                    const replacement = STORAGE_MAP[ident];
                    const nextInfo = peekNextNonSpace(i);
                    const nextCh = nextInfo.ch;
                    const isObjKey = nextCh === ':' && (prevValue === '{' || prevValue === ',');
                    const isShorthandOrDestruct = prevValue === '{' && (nextCh === '}' || nextCh === ',' || nextCh === '=');
                    const isDecl = prevType === 'ident' && DECL_KEYWORDS.has(prevValue);
                    let isSingleFuncParam = false;
                    if (prevValue === '(' && nextCh === ')') {
                        const afterClose = peekNextNonSpace(nextInfo.pos + 1);
                        if (afterClose.ch === '{' || (afterClose.ch === '=' && code[afterClose.pos + 1] === '>')) {
                            isSingleFuncParam = true;
                        }
                    }
                    if (isMemberProp) {
                        // Rewrite `window.localStorage`, `window?.localStorage`, `globalThis.localStorage`, `self.localStorage`
                        if (prev2Type === 'ident' && GLOBAL_OBJ_NAMES.has(prev2Value)) {
                            const propName = replacement.slice('window.'.length);
                            edits.push({ start, end: i, text: propName });
                        }
                    } else if (!isObjKey && !isShorthandOrDestruct && !isDecl && !isSingleFuncParam) {
                        edits.push({ start, end: i, text: replacement });
                    }
                }

                pushToken('ident', ident, start, i);
                continue;
            }

            // Punctuation & Template closing brace
            const ch = code[i];
            if (importStmtMode === 3) {
                importStmtMode = 0;
            }
            if (ch === '{') {
                if (templateStack.length > 0) templateStack[templateStack.length - 1]++;
                if (importStmtMode > 0) braceDepthAtStmt++;
                pushToken('punct', '{', i, i + 1);
                i++;
                continue;
            }
            if (ch === '}') {
                if (templateStack.length > 0) {
                    if (templateStack[templateStack.length - 1] === 0) {
                        templateStack.pop();
                        const seg = readTemplateSegment(i + 1);
                        if (seg.entersExpr) {
                            templateStack.push(0);
                            pushToken('punct', '${', i, seg.end);
                        } else {
                            pushToken('template', '', i, seg.end);
                        }
                        i = seg.end;
                        continue;
                    } else {
                        templateStack[templateStack.length - 1]--;
                    }
                }
                if (importStmtMode > 0 && braceDepthAtStmt > 0) {
                    braceDepthAtStmt--;
                    if (braceDepthAtStmt === 0 && importStmtMode === 1) {
                        importStmtMode = 3;
                    }
                }
                pushToken('punct', '}', i, i + 1);
                i++;
                continue;
            }
            if (ch === '(') {
                if (importStmtMode > 0) parenDepthAtStmt++;
                pushToken('punct', '(', i, i + 1);
                i++;
                continue;
            }
            if (ch === ')') {
                if (importStmtMode > 0 && parenDepthAtStmt > 0) parenDepthAtStmt--;
                pushToken('punct', ')', i, i + 1);
                i++;
                continue;
            }
            if (ch === ';') {
                importStmtMode = 0;
                pushToken('punct', ';', i, i + 1);
                i++;
                continue;
            }

            // Two-char punctuation needed for regex/division/optional-chain disambiguation
            const two = code.slice(i, i + 2);
            if (two === '++' || two === '--' || two === '=>') {
                pushToken('punct', two, i, i + 2);
                i += 2;
                continue;
            }
            if (two === '?.') {
                const afterDot = code.charCodeAt(i + 2);
                if (!(afterDot >= 48 && afterDot <= 57)) {
                    pushToken('punct', '?.', i, i + 2);
                    i += 2;
                    continue;
                }
            }

            pushToken('punct', ch, i, i + 1);
            i++;
        }

        // Bind baseUrl at dynamic import call time so relative dynamic imports resolve against the original remote URL.
        if (rewriteDynamicImport && baseUrl) {
            for (const e of edits) {
                if (e.text === 'window.__TT_DYN_IMPORT__') {
                    e.text = `(function(u){return window.__TT_DYN_IMPORT__(u,${JSON.stringify(baseUrl)});})`;
                }
            }
        }

        return {
            code: applyEdits(code, edits),
            editsCount: edits.length,
            staticImports,
            rawCode: code,
            rawEdits: edits,
        };
    }

    function applyEdits(source, edits) {
        if (!edits.length) return source;
        const sorted = edits.slice().sort((a, b) => a.start - b.start);
        let out = '';
        let cursor = 0;
        for (const e of sorted) {
            if (e.start < cursor) continue;
            out += source.slice(cursor, e.start) + e.text;
            cursor = e.end;
        }
        out += source.slice(cursor);
        return out;
    }

    // Export transpiler for unit testing in Node.js as well as runtime use.
    globalObj.__TT_TRANSPILE_SAFARI15__ = transpileForSafari15;

    if (typeof window === 'undefined' || typeof document === 'undefined') {
        return;
    }

    // Install a same-realm Safari 15.4 RegExp lookbehind (?<=...) / (?<!...) & /v polyfill
    // directly inside this iframe so `new RegExp(...)` rewritten from lookbehind literals
    // never suffers cross-realm `instanceof SyntaxError` mismatches.
    (function installSameRealmLookbehindRegExp() {
        const BaseRegExp = window.RegExp;
        let nativeSupportsLookbehind = false;
        try {
            new BaseRegExp('(?<=a)(?<!b)');
            nativeSupportsLookbehind = true;
        } catch {
            nativeSupportsLookbehind = false;
        }
        if (nativeSupportsLookbehind) return;

        function normalizeFlags(flags) {
            if (flags === undefined) return '';
            const str = String(flags);
            const order = 'dgimsuvy';
            let out = '';
            for (const ch of order) {
                if (str.includes(ch)) out += ch;
            }
            return out;
        }

        function rewriteLookbehindPattern(pattern) {
            const lookbehinds = [];
            const syntheticGroups = new Set();
            const origToNewGroup = [];
            let origGroupCount = 0;
            let newGroupCount = 0;
            const tokens = [];
            let inCharClass = false;
            let i = 0;

            while (i < pattern.length) {
                const ch = pattern[i];
                if (ch === '\\') {
                    if (i + 1 >= pattern.length) {
                        tokens.push({ type: 'raw', text: ch });
                        i += 1;
                        continue;
                    }
                    const next = pattern[i + 1];
                    if (!inCharClass && next >= '1' && next <= '9') {
                        let j = i + 1;
                        while (j < pattern.length && pattern[j] >= '0' && pattern[j] <= '9') j++;
                        tokens.push({ type: 'backref', digits: pattern.slice(i + 1, j) });
                        i = j;
                        continue;
                    }
                    tokens.push({ type: 'raw', text: pattern.slice(i, i + 2) });
                    i += 2;
                    continue;
                }
                if (inCharClass) {
                    if (ch === ']') inCharClass = false;
                    tokens.push({ type: 'raw', text: ch });
                    i += 1;
                    continue;
                }
                if (ch === '[') {
                    inCharClass = true;
                    tokens.push({ type: 'raw', text: ch });
                    i += 1;
                    continue;
                }
                if (ch === '(') {
                    if (pattern.startsWith('(?<=', i) || pattern.startsWith('(?<!', i)) {
                        const negated = pattern[i + 3] === '!';
                        let depth = 1;
                        let j = i + 4;
                        let innerClass = false;
                        while (j < pattern.length && depth > 0) {
                            const c = pattern[j];
                            if (c === '\\') { j += 2; continue; }
                            if (innerClass) { if (c === ']') innerClass = false; j += 1; continue; }
                            if (c === '[') { innerClass = true; j += 1; continue; }
                            if (c === '(') depth += 1;
                            else if (c === ')') depth -= 1;
                            j += 1;
                        }
                        if (depth !== 0) {
                            throw new SyntaxError('Invalid regular expression: Unterminated lookbehind group');
                        }
                        const innerSource = pattern.slice(i + 4, j - 1);
                        newGroupCount += 1;
                        syntheticGroups.add(newGroupCount);
                        lookbehinds.push({ syntheticGroupIndex: newGroupCount, negated, innerSource });
                        tokens.push({ type: 'raw', text: '()' });
                        i = j;
                        continue;
                    }
                    const isNonCapturing = pattern.startsWith('(?:', i)
                        || pattern.startsWith('(?=', i)
                        || pattern.startsWith('(?!', i);
                    if (!isNonCapturing) {
                        origGroupCount += 1;
                        newGroupCount += 1;
                        origToNewGroup[origGroupCount] = newGroupCount;
                    }
                    tokens.push({ type: 'raw', text: ch });
                    i += 1;
                    continue;
                }
                tokens.push({ type: 'raw', text: ch });
                i += 1;
            }

            if (lookbehinds.length === 0) return null;

            let strippedSource = '';
            for (const tok of tokens) {
                if (tok.type === 'raw') {
                    strippedSource += tok.text;
                } else {
                    const num = Number(tok.digits);
                    if (num >= 1 && num <= origGroupCount && origToNewGroup[num]) {
                        strippedSource += '\\' + origToNewGroup[num];
                    } else {
                        strippedSource += '\\' + tok.digits;
                    }
                }
            }
            return { strippedSource, lookbehinds, syntheticGroups };
        }

        function compileInnerLookbehind(innerSource, lbFlags) {
            const wrapped = '(?:' + innerSource + ')(?![\\s\\S])';
            try {
                return new BaseRegExp(wrapped, lbFlags);
            } catch (err) {
                if (err && err.name === 'SyntaxError' && (innerSource.includes('(?<=') || innerSource.includes('(?<!'))) {
                    return new PatchedRegExp(wrapped, lbFlags);
                }
                throw err;
            }
        }

        class LookbehindRegExp extends BaseRegExp {
            constructor(originalSource, originalFlags, compiled) {
                const normFlags = normalizeFlags(originalFlags);
                const innerFlags = normalizeFlags(normFlags + 'gd');
                super(compiled.strippedSource, innerFlags);
                const lbFlags = normFlags.replace(/[gyd]/g, '');
                this._origSource = originalSource;
                this._origFlags = normFlags;
                this._origGlobal = normFlags.includes('g');
                this._origSticky = normFlags.includes('y');
                this._origHasIndices = normFlags.includes('d');
                this._origIgnoreCase = normFlags.includes('i');
                this._origMultiline = normFlags.includes('m');
                this._origDotAll = normFlags.includes('s');
                this._origUnicode = normFlags.includes('u');
                this._syntheticGroups = compiled.syntheticGroups;
                this._inner = new BaseRegExp(compiled.strippedSource, innerFlags);
                this._lookbehinds = compiled.lookbehinds.map(lb => ({
                    syntheticGroupIndex: lb.syntheticGroupIndex,
                    negated: lb.negated,
                    lbRegex: compileInnerLookbehind(lb.innerSource, lbFlags),
                }));
            }

            static get [Symbol.species]() { return PatchedRegExp; }
            get source() { return this._origSource; }
            get flags() { return this._origFlags; }
            get global() { return this._origGlobal; }
            get sticky() { return this._origSticky; }
            get hasIndices() { return this._origHasIndices; }
            get ignoreCase() { return this._origIgnoreCase; }
            get multiline() { return this._origMultiline; }
            get dotAll() { return this._origDotAll; }
            get unicode() { return this._origUnicode; }
            toString() { return `/${this._origSource}/${this._origFlags}`; }

            exec(input) {
                const str = String(input);
                const isStateful = this._origGlobal || this._origSticky;
                let searchPos = isStateful ? (Number(this.lastIndex) || 0) : 0;
                if (searchPos < 0) searchPos = 0;
                if (searchPos > str.length) {
                    if (isStateful) this.lastIndex = 0;
                    return null;
                }

                while (searchPos <= str.length) {
                    this._inner.lastIndex = searchPos;
                    const raw = this._inner.exec(str);
                    if (!raw) {
                        if (isStateful) this.lastIndex = 0;
                        return null;
                    }
                    if (this._origSticky && raw.index !== searchPos) {
                        this.lastIndex = 0;
                        return null;
                    }

                    let passed = true;
                    for (const lb of this._lookbehinds) {
                        const span = raw.indices ? raw.indices[lb.syntheticGroupIndex] : undefined;
                        if (!span) continue;
                        const prefix = str.slice(0, span[0]);
                        const matched = lb.lbRegex.test(prefix);
                        if (lb.negated ? matched : !matched) {
                            passed = false;
                            break;
                        }
                    }

                    if (passed) {
                        if (isStateful) {
                            this.lastIndex = raw.index + raw[0].length;
                        }
                        const out = [raw[0]];
                        const outIndices = this._origHasIndices ? [raw.indices[0]] : null;
                        for (let idx = 1; idx < raw.length; idx++) {
                            if (this._syntheticGroups.has(idx)) continue;
                            out.push(raw[idx]);
                            if (outIndices && raw.indices) outIndices.push(raw.indices[idx]);
                        }
                        out.index = raw.index;
                        out.input = raw.input;
                        out.groups = raw.groups;
                        if (outIndices) {
                            outIndices.groups = raw.indices?.groups;
                            out.indices = outIndices;
                        }
                        return out;
                    }

                    if (this._origSticky) {
                        this.lastIndex = 0;
                        return null;
                    }
                    searchPos = raw.index + 1;
                }

                if (isStateful) this.lastIndex = 0;
                return null;
            }
        }

        function PatchedRegExp(pattern, flags) {
            const isRegExpObj = pattern instanceof BaseRegExp || pattern instanceof LookbehindRegExp;
            if (!new.target && isRegExpObj && flags === undefined) {
                return pattern;
            }
            const source = isRegExpObj
                ? pattern.source
                : (pattern === undefined ? '' : String(pattern));
            const resolvedFlags = flags !== undefined
                ? String(flags)
                : (isRegExpObj ? pattern.flags : '');

            try {
                return new BaseRegExp(source, resolvedFlags);
            } catch (err) {
                if (!err || err.name !== 'SyntaxError') {
                    throw err;
                }
                let fallbackFlags = resolvedFlags;
                if (fallbackFlags.includes('v')) {
                    fallbackFlags = fallbackFlags.replace(/v/g, 'u');
                    try {
                        return new BaseRegExp(source, fallbackFlags);
                    } catch { /* continue to lookbehind rewrite */ }
                }
                const compiled = rewriteLookbehindPattern(source);
                if (!compiled) {
                    throw err;
                }
                return new LookbehindRegExp(source, fallbackFlags, compiled);
            }
        }

        PatchedRegExp.prototype = BaseRegExp.prototype;
        Object.setPrototypeOf(PatchedRegExp, BaseRegExp);
        Object.defineProperty(PatchedRegExp, Symbol.species, {
            get() { return PatchedRegExp; },
            configurable: true,
        });

        const legacyStaticProps = [
            '$1', '$2', '$3', '$4', '$5', '$6', '$7', '$8', '$9',
            'input', '$_', 'lastMatch', '$&', 'lastParen', '$+',
            'leftContext', '$`', 'rightContext', '$\'', 'multiline', '$*',
        ];
        for (const prop of legacyStaticProps) {
            if (prop in BaseRegExp) {
                Object.defineProperty(PatchedRegExp, prop, {
                    get() { return BaseRegExp[prop]; },
                    set(v) { BaseRegExp[prop] = v; },
                    configurable: true,
                });
            }
        }
        if (typeof BaseRegExp.escape === 'function') {
            Object.defineProperty(PatchedRegExp, 'escape', {
                value: BaseRegExp.escape,
                writable: true,
                configurable: true,
            });
        }
        window.RegExp = PatchedRegExp;
    })();

    const origParent = window.parent;

    function createMemStorage() {
        const map = Object.create(null);
        return {
            get length() { return Object.keys(map).length; },
            key(idx) { return Object.keys(map)[idx] ?? null; },
            getItem(k) { k = String(k); return Object.prototype.hasOwnProperty.call(map, k) ? map[k] : null; },
            setItem(k, v) { map[String(k)] = String(v); },
            removeItem(k) { delete map[String(k)]; },
            clear() { for (const k in map) delete map[k]; },
        };
    }

    function resolveStorage(name, fallbackMem) {
        try {
            const cur = window[name];
            if (cur && (name === 'indexedDB' ? typeof cur.open === 'function' : typeof cur.getItem === 'function')) {
                if (name !== 'indexedDB') {
                    // Verify reading doesn't throw SecurityError in opaque/custom-scheme iframe.
                    cur.getItem('__tt_storage_probe__');
                }
                return { value: cur, broken: false };
            }
        } catch {
            // Broken in this iframe realm.
        }
        try {
            if (origParent && origParent[name]) {
                const pVal = origParent[name];
                if (name === 'indexedDB' ? typeof pVal.open === 'function' : typeof pVal.getItem === 'function') {
                    return { value: pVal, broken: true };
                }
            }
        } catch {
            // Fall through to memory storage.
        }
        return { value: fallbackMem ? createMemStorage() : null, broken: true };
    }

    const lsInfo = resolveStorage('localStorage', true);
    const ssInfo = resolveStorage('sessionStorage', true);
    const idbInfo = resolveStorage('indexedDB', false);
    window.__TT_LS__ = lsInfo.value;
    window.__TT_SS__ = ssInfo.value;
    window.__TT_IDB__ = idbInfo.value;

    const needsStoragePatch = lsInfo.broken || ssInfo.broken || idbInfo.broken;
    // Test regex LITERAL parsing (not window.RegExp, which may already be polyfilled by __thIos15IframeBootstrap).
    const needsLookbehindPatch = (() => {
        try {
            new Function('/(?<=a)(?<!b)/');
            return false;
        } catch {
            return true;
        }
    })();

    const rawFetchFn = (input, init) => {
        if (origParent && typeof origParent.fetch === 'function') {
            return origParent.fetch(input, init);
        }
        return window.fetch(input, init);
    };

    // Shared fetch concurrency queue across iframes on parent so large dependency graphs
    // (like MVU's 50+ CDN modules) don't saturate iOS 15 WKWebView sockets.
    const MAX_CONCURRENT_FETCHES = 6;
    const fetchState = (origParent && (origParent.__TT_FETCH_QUEUE__ || (origParent.__TT_FETCH_QUEUE__ = { active: 0, queue: [] })))
        || { active: 0, queue: [] };

    function queuedFetch(url) {
        return new Promise((resolve, reject) => {
            const run = () => {
                fetchState.active++;
                Promise.resolve()
                    .then(() => rawFetchFn(url))
                    .then(resolve, reject)
                    .finally(() => {
                        fetchState.active--;
                        const next = fetchState.queue.shift();
                        if (next) next();
                    });
            };
            if (fetchState.active < MAX_CONCURRENT_FETCHES) {
                run();
            } else {
                fetchState.queue.push(run);
            }
        });
    }

    function getIframeTag() {
        try {
            return window.__TH_IFRAME_ID || (window.frameElement && window.frameElement.id) || window.name || 'iframe';
        } catch {
            return 'iframe';
        }
    }

    function reportLoaderError(prefix, err) {
        try {
            const msg = err instanceof Error
                ? `${err.name}: ${err.message}${err.stack ? '\n' + err.stack : ''}`
                : String(err);
            console.error(`[${prefix}]`, msg);
        } catch { /* ignore */ }
    }

    function logDiagOnce(msg) {
        try {
            if (origParent && origParent.__TT_DIAG_LOG__ && typeof origParent.__TT_DIAG_LOG__.push === 'function') {
                origParent.__TT_DIAG_LOG__.push('INFO', msg);
            }
        } catch { /* ignore */ }
    }

    // Shared in-memory raw text cache across iframes on parent to avoid duplicate CDN downloads.
    const textCache = (origParent && (origParent.__TT_REMOTE_SCRIPT_CACHE__ || (origParent.__TT_REMOTE_SCRIPT_CACHE__ = new Map())))
        || new Map();

    async function fetchTextCached(url) {
        if (textCache.has(url)) {
            return textCache.get(url);
        }
        const promise = (async () => {
            const res = await queuedFetch(url);
            if (!res.ok) {
                throw new Error(`HTTP ${res.status} fetching ${url}`);
            }
            const finalUrl = res.url || url;
            const text = await res.text();
            return { text, finalUrl };
        })();
        textCache.set(url, promise);
        try {
            return await promise;
        } catch (err) {
            textCache.delete(url);
            throw err;
        }
    }

    function makeModuleBlobUrl(source) {
        return URL.createObjectURL(new Blob([source], { type: 'application/javascript' }));
    }

    function makeModuleDataUrl(source) {
        const bytes = new TextEncoder().encode(source);
        let bin = '';
        for (let i = 0; i < bytes.length; i += 0x8000) {
            bin += String.fromCharCode.apply(null, bytes.subarray(i, i + 0x8000));
        }
        return 'data:text/javascript;base64,' + btoa(bin);
    }

    // Probe once whether this iframe's WebKit supports `import('blob:...')`.
    // If not (e.g. strict custom-scheme / opaque-origin WKWebView), automatically use `data:` URLs for the whole graph.
    let moduleUrlModePromise = null;
    function getModuleUrlMode() {
        if (!moduleUrlModePromise) {
            moduleUrlModePromise = (async () => {
                let mode = 'data';
                try {
                    const testUrl = makeModuleBlobUrl('export const ok = 1;');
                    try {
                        const mod = await import(testUrl);
                        if (mod && mod.ok === 1) mode = 'blob';
                    } finally {
                        try { URL.revokeObjectURL(testUrl); } catch { /* ignore */ }
                    }
                } catch {
                    mode = 'data';
                }
                if (origParent && !origParent.__TT_IOS15_MOD_PROBED__) {
                    origParent.__TT_IOS15_MOD_PROBED__ = true;
                    logDiagOnce(
                        `[IOS15-MOD-INIT] mode=${mode} lsBroken=${lsInfo.broken} idbBroken=${idbInfo.broken} lbPatch=${needsLookbehindPatch} origin=${window.location.origin}`,
                    );
                }
                return mode;
            })();
        }
        return moduleUrlModePromise;
    }

    async function makeModuleUrl(source) {
        const mode = await getModuleUrlMode();
        return mode === 'blob' ? makeModuleBlobUrl(source) : makeModuleDataUrl(source);
    }

    // Per-iframe compiled module URL cache (modules must execute in THIS iframe's realm!).
    const moduleUrlCache = new Map();

    async function compileRemoteModule(url, ancestors) {
        const chain = ancestors || new Set();
        if (chain.has(url)) {
            // Circular static import detected: break cycle by keeping original URL for back-edge.
            return url;
        }
        if (moduleUrlCache.has(url)) {
            return moduleUrlCache.get(url);
        }
        const nextChain = new Set(chain);
        nextChain.add(url);

        const promise = (async () => {
            const { text, finalUrl } = await fetchTextCached(url);
            const resolvedBase = finalUrl || url;
            if (resolvedBase !== url) nextChain.add(resolvedBase);
            return compileModuleSource(text, resolvedBase, nextChain);
        })();
        moduleUrlCache.set(url, promise);
        try {
            return await promise;
        } catch (err) {
            moduleUrlCache.delete(url);
            throw err;
        }
    }

    async function compileModuleSource(code, baseUrl, ancestors) {
        const scan = transpileForSafari15(code, {
            rewriteLookbehind: true,
            patchStorage: needsStoragePatch,
            collectImports: true,
            rewriteDynamicImport: true,
            baseUrl,
        });

        const allEdits = scan.rawEdits.slice();

        if (scan.staticImports.length > 0) {
            const resolvedMap = new Map();
            const uniqueSpecs = [];
            for (const imp of scan.staticImports) {
                let targetUrl;
                try {
                    targetUrl = new URL(imp.spec, baseUrl).href;
                } catch {
                    continue;
                }
                if (!resolvedMap.has(imp.spec)) {
                    resolvedMap.set(imp.spec, targetUrl);
                    uniqueSpecs.push({ spec: imp.spec, url: targetUrl });
                }
            }

            const compiledEntries = await Promise.all(uniqueSpecs.map(async ({ spec, url }) => {
                if (/^https?:\/\//i.test(url)) {
                    const compiledUrl = await compileRemoteModule(url, ancestors);
                    return [spec, compiledUrl];
                }
                return [spec, url];
            }));
            const specToCompiled = new Map(compiledEntries);

            for (const imp of scan.staticImports) {
                const replacementUrl = specToCompiled.get(imp.spec);
                if (replacementUrl) {
                    allEdits.push({
                        start: imp.start,
                        end: imp.end,
                        text: JSON.stringify(replacementUrl),
                    });
                }
            }
        }

        const sourceComment = baseUrl && /^https?:\/\//i.test(baseUrl) ? `\n//# sourceURL=${baseUrl}` : '';
        const finalCode = applyEdits(scan.rawCode, allEdits) + sourceComment;
        return makeModuleUrl(finalCode);
    }

    window.__TT_DYN_IMPORT__ = async function dynImport(specifier, fromUrl) {
        const rawSpec = String(specifier || '');
        let targetUrl = rawSpec;
        try {
            targetUrl = new URL(rawSpec, fromUrl || window.location.href).href;
        } catch { /* keep raw */ }

        if (/^https?:\/\//i.test(targetUrl)) {
            const compiledUrl = await compileRemoteModule(targetUrl, new Set());
            return import(compiledUrl);
        }
        return import(targetUrl);
    };

    function whenDomParsed() {
        if (document.readyState !== 'loading') return Promise.resolve();
        return new Promise((resolve) => {
            document.addEventListener('DOMContentLoaded', () => resolve(), { once: true });
        });
    }

    window.__TT_RUN_USER_MODULE__ = async function runUserModule(code, baseUrl) {
        try {
            const [compiledUrl] = await Promise.all([
                compileModuleSource(code, baseUrl || window.location.href, new Set()),
                whenDomParsed(),
            ]);
            await import(compiledUrl);
        } catch (err) {
            reportLoaderError('TT-IOS15-MODULE ' + getIframeTag(), err);
        }
    };

    window.__TT_RUN_REMOTE_MODULE__ = async function runRemoteModule(url, baseUrl) {
        try {
            const targetUrl = new URL(String(url || ''), baseUrl || window.location.href).href;
            const compilePromise = /^https?:\/\//i.test(targetUrl)
                ? compileRemoteModule(targetUrl, new Set())
                : Promise.resolve(targetUrl);
            const [compiledUrl] = await Promise.all([compilePromise, whenDomParsed()]);
            await import(compiledUrl);
        } catch (err) {
            reportLoaderError('TT-IOS15-REMOTE-MOD ' + getIframeTag() + ' ' + url, err);
        }
    };

    window.__TT_RUN_USER_CLASSIC__ = function runUserClassic(code, baseUrl) {
        try {
            const res = transpileForSafari15(code, {
                rewriteLookbehind: true,
                patchStorage: needsStoragePatch,
                collectImports: false,
                rewriteDynamicImport: true,
                baseUrl: baseUrl || window.location.href,
            });
            const s = document.createElement('script');
            s.__ttIntercepted = true;
            s.textContent = res.code;
            const cur = document.currentScript;
            if (cur && cur.parentNode) {
                cur.parentNode.insertBefore(s, cur.nextSibling);
            } else {
                (document.body || document.head || document.documentElement).appendChild(s);
            }
        } catch (err) {
            reportLoaderError('TT-IOS15-CLASSIC ' + getIframeTag(), err);
        }
    };

    // Intercept dynamically appended remote <script src="https://..."> elements inside iframes
    // so classic auto-update scripts (like dice stable.js / ACU) get Safari 15.4 storage & lookbehind fixes too!
    if (needsStoragePatch || needsLookbehindPatch) {
        const origAppendChild = Node.prototype.appendChild;
        const origInsertBefore = Node.prototype.insertBefore;
        const origAppend = Element.prototype.append;
        const origPrepend = Element.prototype.prepend;

        function interceptRemoteScript(node, insertFn) {
            if (!node || node.tagName !== 'SCRIPT') {
                return insertFn(node);
            }
            const src = node.getAttribute && node.getAttribute('src');
            if (!src || !/^https?:\/\//i.test(src)) {
                return insertFn(node);
            }
            if (node.__ttIntercepted) {
                return insertFn(node);
            }
            node.__ttIntercepted = true;
            const isModule = String(node.type || '').toLowerCase() === 'module';
            const scriptUrl = src;

            // Remove src so browser doesn't double-fetch unpatched code.
            node.removeAttribute('src');
            if (isModule) {
                compileRemoteModule(scriptUrl, new Set())
                    .then((compiledUrl) => import(compiledUrl))
                    .then(() => {
                        if (typeof node.onload === 'function') node.onload(new Event('load'));
                        node.dispatchEvent(new Event('load'));
                    })
                    .catch((err) => {
                        reportLoaderError('TT-IOS15-SCRIPT-MOD ' + scriptUrl, err);
                        if (typeof node.onerror === 'function') node.onerror(err);
                        node.dispatchEvent(new Event('error'));
                    });
                return node;
            }

            fetchTextCached(scriptUrl)
                .then(({ text }) => {
                    const res = transpileForSafari15(text, {
                        rewriteLookbehind: true,
                        patchStorage: needsStoragePatch,
                        collectImports: false,
                        rewriteDynamicImport: true,
                        baseUrl: scriptUrl,
                    });
                    node.textContent = res.code + `\n//# sourceURL=${scriptUrl}`;
                    insertFn(node);
                    if (typeof node.onload === 'function') node.onload(new Event('load'));
                    node.dispatchEvent(new Event('load'));
                })
                .catch((err) => {
                    reportLoaderError('TT-IOS15-SCRIPT ' + scriptUrl, err);
                    if (typeof node.onerror === 'function') node.onerror(err);
                    node.dispatchEvent(new Event('error'));
                });
            return node;
        }

        Node.prototype.appendChild = function (child) {
            return interceptRemoteScript(child, (n) => origAppendChild.call(this, n));
        };
        Node.prototype.insertBefore = function (newNode, refNode) {
            return interceptRemoteScript(newNode, (n) => origInsertBefore.call(this, n, refNode));
        };
        if (typeof origAppend === 'function') {
            Element.prototype.append = function () {
                const parent = this;
                for (let i = 0; i < arguments.length; i++) {
                    const item = arguments[i];
                    if (item && item.tagName === 'SCRIPT' && item.getAttribute && /^https?:\/\//i.test(item.getAttribute('src') || '')) {
                        interceptRemoteScript(item, (n) => origAppendChild.call(parent, n));
                    } else {
                        origAppend.call(parent, item);
                    }
                }
            };
        }
        if (typeof origPrepend === 'function') {
            Element.prototype.prepend = function () {
                const parent = this;
                for (let i = arguments.length - 1; i >= 0; i--) {
                    const item = arguments[i];
                    if (item && item.tagName === 'SCRIPT' && item.getAttribute && /^https?:\/\//i.test(item.getAttribute('src') || '')) {
                        interceptRemoteScript(item, (n) => origInsertBefore.call(parent, n, parent.firstChild));
                    } else {
                        origPrepend.call(parent, item);
                    }
                }
            };
        }
    }
})(typeof globalThis !== 'undefined' ? globalThis : window);
