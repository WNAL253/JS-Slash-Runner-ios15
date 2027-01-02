// Safari 15.4 / iOS 15 WebKit ES-Module, Script, Runtime API & CSS Compatibility Loader
// Safe to run inside both TH/srcdoc iframes AND the main TauriTavern host window (window === window.parent).
// 1. Lexes JS accurately and rewrites:
//    - Safari 16.4+ regex lookbehind literals /(?<=...) /(?<!...) and /v flag literals -> new RegExp(...)
//    - When window.localStorage / sessionStorage / indexedDB is null/blocked in iOS 15.4 iframes,
//      rewrites storage references to window.__TT_LS__ / __TT_SS__ / __TT_IDB__ (backed by parent storage).
//    - Static & dynamic import specifiers to recursively transpiled Blob (or Data URL fallback) modules.
// 2. Intercepts dynamic eval / Function / AsyncFunction / GeneratorFunction / AsyncGeneratorFunction
//    with O(1) fast-path short-circuit and bounded LRU cache for packed scripts.
// 3. Installs spec-compliant Safari 15.4 RegExp lookbehind (?<=...) / (?<!...) & /v runtime polyfill
//    (captures & named groups inside lookbehinds, top-level alternation backtracking, surrogate-safe advance, cross-realm).
// 4. Polyfills missing Safari 15.4 Web APIs: crypto.randomUUID, DecompressionStream (gzip/deflate/deflate-raw),
//    and Popover API (showPopover/hidePopover/togglePopover/:popover-open/light-dismiss).
// 5. Normalizes Safari 15.4 incompatible CSS (cq* units, unprefixed backdrop-filter, color-mix) across
//    <style>, ShadowRoot.innerHTML, and HTMLIFrameElement.srcdoc / setAttribute('srcdoc', ...).
// 6. Fetches remote ES modules & dynamically appended remote <script src="https://..."> via parent fetch
//    with concurrency limiting and cycle detection.
(function installIos15ModuleLoader(globalObj) {
    if (globalObj.__TT_IOS15_MODULE_LOADER_INSTALLED__) return;
    globalObj.__TT_IOS15_MODULE_LOADER_INSTALLED__ = true;

    const REGEX_PREV_KEYWORDS = new Set([
        'return', 'throw', 'case', 'in', 'instanceof', 'typeof', 'void',
        'delete', 'new', 'yield', 'await', 'of', 'else', 'do', 'export', 'default',
    ]);
    const CONTROL_PAREN_KEYWORDS = new Set(['if', 'while', 'for', 'with', 'catch', 'switch']);
    const STMT_BLOCK_KEYWORDS = new Set(['else', 'do', 'try', 'finally', 'catch']);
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

    function isLineTerminator(code) {
        return code === 10 || code === 13 || code === 0x2028 || code === 0x2029;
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

    function canStartRegex(prevType, prevValue, prevIsMemberProp, prevClosedControlParen, prevClosedBraceKind, hadNewline) {
        if (!prevType) return true;
        if (prevType === 'ident') {
            if (prevIsMemberProp) return false;
            return REGEX_PREV_KEYWORDS.has(prevValue);
        }
        if (prevType === 'number' || prevType === 'string' || prevType === 'regex' || prevType === 'template') return false;
        if (prevType === 'punct') {
            if (prevValue === ')') return Boolean(prevClosedControlParen);
            if (prevValue === '}') return prevClosedBraceKind === 'stmt_block';
            if (prevValue === ']') return false;
            if (prevValue === '++' || prevValue === '--') return Boolean(hadNewline);
            return true;
        }
        return true;
    }

    function isDeclStmtPosition(prevType, prevValue, prevIsMemberProp, prevClosedBraceKind, prevClosedControlParen, hadNewline, enclosingBraceKind) {
        if (!prevType) return true;
        if (prevValue === ';') return true;
        if (prevValue === '{' && enclosingBraceKind === 'stmt_block') return true;
        if (prevValue === '}' && prevClosedBraceKind === 'stmt_block') return true;
        if (prevClosedControlParen) return true;
        if (prevType === 'ident' && !prevIsMemberProp && (prevValue === 'else' || prevValue === 'export' || prevValue === 'default')) {
            return true;
        }
        if (hadNewline) {
            if (prevType === 'number' || prevType === 'string' || prevType === 'template' || prevType === 'regex') return true;
            if (prevValue === ')' || prevValue === ']' || prevValue === '}' || prevValue === '++' || prevValue === '--') return true;
            if (prevType === 'ident' && (prevIsMemberProp || !REGEX_PREV_KEYWORDS.has(prevValue))) return true;
        }
        return false;
    }

    /**
     * Single-pass JS scanner/rewriter that handles comments, strings, nested template literals,
     * and regex literals without corrupting string/comment contents.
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
        // Track whether each open `(` belongs to a control-flow keyword (if/while/for/with/catch/switch).
        const parenStack = [];
        // Track whether each open `{` starts a statement block ('stmt_block') or expression ('expr').
        const braceStack = [];
        // Pending function/class declaration-vs-expression body brace classification.
        const pendingDeclStack = [];

        let i = 0;
        let prevType = '';
        let prevValue = '';
        let prev2Type = '';
        let prev2Value = '';
        let prevEnd = 0;
        let prevIsMemberProp = false;
        let prevClosedControlParen = false;
        let prevClosedBraceKind = '';
        let hadNewline = false;
        let asyncWasStmtStart = false;

        // Track static `import` / `export` statement context to locate module specifier strings.
        // 0=none, 1=saw import/re-export, 2=saw from, 3=just closed brace of import/export { ... }
        let importStmtMode = 0;
        let parenDepthAtStmt = 0;
        let braceDepthAtStmt = 0;

        function pushToken(type, value, start, end, closedControlParen, closedBraceKind) {
            const nextIsMemberProp = type === 'ident' && (prevValue === '.' || prevValue === '?.');
            prev2Type = prevType;
            prev2Value = prevValue;
            prevType = type;
            prevValue = value;
            prevEnd = end;
            prevIsMemberProp = nextIsMemberProp;
            prevClosedControlParen = Boolean(closedControlParen);
            prevClosedBraceKind = closedBraceKind || '';
            hadNewline = false;
        }

        function peekNextNonSpace(pos) {
            let p = pos;
            let crossedNewline = false;
            while (p < len) {
                const c = code.charCodeAt(p);
                if (isSpace(c) || isLineTerminator(c)) {
                    if (isLineTerminator(c)) crossedNewline = true;
                    p++;
                    continue;
                }
                if (c === 47 && code.charCodeAt(p + 1) === 47) {
                    p += 2;
                    while (p < len && !isLineTerminator(code.charCodeAt(p))) p++;
                    continue;
                }
                if (c === 47 && code.charCodeAt(p + 1) === 42) {
                    p += 2;
                    while (p < len && !(code.charCodeAt(p) === 42 && code.charCodeAt(p + 1) === 47)) {
                        if (isLineTerminator(code.charCodeAt(p))) crossedNewline = true;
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
                        while (p < len && !isLineTerminator(code.charCodeAt(p))) p++;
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
            if (prevType === 'ident' && !prevIsMemberProp && METHOD_PREFIX_KEYWORDS.has(prevValue)) return false;
            if (prevValue === '*') return false;
            const after = peekAfterMatchingParen(openParenPos);
            if (after.ch === '{' && !after.crossedNewline) return false;
            return true;
        }

        while (i < len) {
            const c = code.charCodeAt(i);

            // Whitespace & line terminators
            if (isSpace(c) || isLineTerminator(c)) {
                if (isLineTerminator(c)) hadNewline = true;
                i++;
                continue;
            }

            // Comments or Regex or Division
            if (c === 47) { // '/'
                const next = code.charCodeAt(i + 1);
                if (next === 47) { // '//'
                    i += 2;
                    while (i < len && !isLineTerminator(code.charCodeAt(i))) i++;
                    if (i < len) {
                        hadNewline = true;
                        i++;
                    }
                    continue;
                }
                if (next === 42) { // '/*'
                    i += 2;
                    while (i < len && !(code.charCodeAt(i) === 42 && code.charCodeAt(i + 1) === 47)) {
                        if (isLineTerminator(code.charCodeAt(i))) hadNewline = true;
                        i++;
                    }
                    i += 2;
                    continue;
                }

                if (canStartRegex(prevType, prevValue, prevIsMemberProp, prevClosedControlParen, prevClosedBraceKind, hadNewline)) {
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
                        pushToken('regex', '', start, flagsEnd, false, '');
                        i = flagsEnd;
                        continue;
                    }
                }
                // Division operator
                const isAssign = next === 61;
                const end = isAssign ? i + 2 : i + 1;
                pushToken('punct', isAssign ? '/=' : '/', i, end, false, '');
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
                    if ((importStmtMode === 1 && prevType === 'ident' && !prevIsMemberProp && prevValue === 'import')
                        || (importStmtMode === 2 && prevType === 'ident' && !prevIsMemberProp && prevValue === 'from')) {
                        staticImports.push({ start, end, quote, spec: rawInner });
                        importStmtMode = 0;
                    } else if (importStmtMode === 3) {
                        importStmtMode = 0;
                    }
                }
                pushToken('string', rawInner, start, end, false, '');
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
                    pushToken('punct', '${', start, seg.end, false, '');
                } else {
                    pushToken('template', '', start, seg.end, false, '');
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
                pushToken('number', code.slice(start, i), start, i, false, '');
                continue;
            }

            // Identifiers & keywords
            if (isIdentStart(c)) {
                const start = i;
                i++;
                while (i < len && isIdentPart(code.charCodeAt(i))) i++;
                const ident = code.slice(start, i);

                if (importStmtMode === 3 && ident !== 'from') {
                    importStmtMode = 0;
                }

                const isMemberProp = prevValue === '.' || prevValue === '?.';
                const enclosingBraceKind = braceStack.length > 0 ? braceStack[braceStack.length - 1] : 'stmt_block';

                if (!isMemberProp) {
                    if (ident === 'async') {
                        asyncWasStmtStart = isDeclStmtPosition(
                            prevType, prevValue, prevIsMemberProp, prevClosedBraceKind, prevClosedControlParen, hadNewline, enclosingBraceKind,
                        );
                    } else if (ident === 'function' || ident === 'class') {
                        let isStmtDecl;
                        if (ident === 'function' && prevType === 'ident' && !prevIsMemberProp && prevValue === 'async' && !hadNewline) {
                            isStmtDecl = asyncWasStmtStart;
                        } else {
                            isStmtDecl = isDeclStmtPosition(
                                prevType, prevValue, prevIsMemberProp, prevClosedBraceKind, prevClosedControlParen, hadNewline, enclosingBraceKind,
                            );
                        }
                        pendingDeclStack.push({ kind: isStmtDecl ? 'stmt_block' : 'expr', parenDepth: parenStack.length });
                    }
                }

                // Track import/export statement state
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
                    const isDecl = prevType === 'ident' && !prevIsMemberProp && DECL_KEYWORDS.has(prevValue);
                    let isSingleFuncParam = false;
                    if (prevValue === '(' && nextCh === ')') {
                        const afterClose = peekNextNonSpace(nextInfo.pos + 1);
                        if (afterClose.ch === '{' || (afterClose.ch === '=' && code[afterClose.pos + 1] === '>')) {
                            isSingleFuncParam = true;
                        }
                    }
                    if (isMemberProp) {
                        if (prev2Type === 'ident' && GLOBAL_OBJ_NAMES.has(prev2Value)) {
                            const propName = replacement.slice('window.'.length);
                            edits.push({ start, end: i, text: propName });
                        }
                    } else if (!isObjKey && !isShorthandOrDestruct && !isDecl && !isSingleFuncParam) {
                        edits.push({ start, end: i, text: replacement });
                    }
                }

                pushToken('ident', ident, start, i, false, '');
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

                let braceKind = 'expr';
                if (pendingDeclStack.length > 0 && pendingDeclStack[pendingDeclStack.length - 1].parenDepth === parenStack.length) {
                    braceKind = pendingDeclStack.pop().kind;
                } else if (prevClosedControlParen) {
                    braceKind = 'stmt_block';
                } else if (prevType === 'ident' && !prevIsMemberProp && STMT_BLOCK_KEYWORDS.has(prevValue)) {
                    braceKind = 'stmt_block';
                } else if (prevValue === '=>' || prevValue === ')' || !prevType || prevValue === ';') {
                    braceKind = 'stmt_block';
                } else if (prevValue === '{' && braceStack.length > 0 && braceStack[braceStack.length - 1] === 'stmt_block') {
                    braceKind = 'stmt_block';
                } else if (prevValue === '}' && prevClosedBraceKind === 'stmt_block') {
                    braceKind = 'stmt_block';
                }
                braceStack.push(braceKind);

                pushToken('punct', '{', i, i + 1, false, '');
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
                            pushToken('punct', '${', i, seg.end, false, '');
                        } else {
                            pushToken('template', '', i, seg.end, false, '');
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
                const closedKind = braceStack.length > 0 ? braceStack.pop() : 'stmt_block';
                pushToken('punct', '}', i, i + 1, false, closedKind);
                i++;
                continue;
            }
            if (ch === '(') {
                if (importStmtMode > 0) parenDepthAtStmt++;
                const isControlParen = prevType === 'ident' && !prevIsMemberProp && CONTROL_PAREN_KEYWORDS.has(prevValue);
                parenStack.push(isControlParen);
                pushToken('punct', '(', i, i + 1, false, '');
                i++;
                continue;
            }
            if (ch === ')') {
                if (importStmtMode > 0 && parenDepthAtStmt > 0) parenDepthAtStmt--;
                const closedControl = parenStack.length > 0 ? parenStack.pop() : false;
                pushToken('punct', ')', i, i + 1, closedControl, '');
                i++;
                continue;
            }
            if (ch === ';') {
                importStmtMode = 0;
                while (pendingDeclStack.length > 0 && pendingDeclStack[pendingDeclStack.length - 1].parenDepth >= parenStack.length) {
                    pendingDeclStack.pop();
                }
                pushToken('punct', ';', i, i + 1, false, '');
                i++;
                continue;
            }

            // Two-char punctuation needed for regex/division/optional-chain disambiguation (zero temp string allocs)
            const c2 = code.charCodeAt(i + 1);
            if (c === 43 && c2 === 43) { // '++'
                pushToken('punct', '++', i, i + 2, false, '');
                i += 2;
                continue;
            }
            if (c === 45 && c2 === 45) { // '--'
                pushToken('punct', '--', i, i + 2, false, '');
                i += 2;
                continue;
            }
            if (c === 61 && c2 === 62) { // '=>'
                pushToken('punct', '=>', i, i + 2, false, '');
                i += 2;
                continue;
            }
            if (c === 63 && c2 === 46) { // '?.'
                const afterDot = code.charCodeAt(i + 2);
                if (!(afterDot >= 48 && afterDot <= 57)) {
                    pushToken('punct', '?.', i, i + 2, false, '');
                    i += 2;
                    continue;
                }
            }

            pushToken('punct', ch, i, i + 1, false, '');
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

    function getEffectiveBaseUrl() {
        try {
            if (typeof window !== 'undefined' && window.location && window.location.href
                && window.location.href !== 'about:srcdoc' && window.location.href !== 'about:blank') {
                return window.location.href;
            }
            if (typeof window !== 'undefined' && window.parent && window.parent !== window
                && window.parent.location && window.parent.location.href
                && window.parent.location.href !== 'about:srcdoc') {
                return window.parent.location.href;
            }
        } catch { /* ignore */ }
        return 'tauri://localhost/';
    }

    // Zero-false-positive detector for regex `/.../v` flag literals (avoids matching `</div>`, `<\/div>`, `https://.../dev`).
    function mightHaveRegexVFlag(code) {
        if (code.indexOf('v') === -1 || code.indexOf('/') === -1) return false;
        const len = code.length;
        let idx = code.indexOf('/');
        while (idx !== -1) {
            const prev = idx > 0 ? code.charCodeAt(idx - 1) : 0;
            const next = idx + 1 < len ? code.charCodeAt(idx + 1) : 0;
            // Count preceding backslashes: an odd count (`\/`) escapes `/` and can NEVER close a regex literal!
            let bs = 0;
            let bPos = idx - 1;
            while (bPos >= 0 && code.charCodeAt(bPos) === 92) {
                bs++;
                bPos--;
            }
            if ((bs & 1) === 0 && prev !== 47 && prev !== 60 && prev !== 42 && next !== 47 && next !== 42) {
                let p = idx + 1;
                let mask = 0;
                let validFlags = true;
                while (p < len && (p - idx) <= 9) {
                    const ch = code.charCodeAt(p);
                    let bit = 0;
                    if (ch === 100) bit = 1;       // d
                    else if (ch === 103) bit = 2;  // g
                    else if (ch === 105) bit = 4;  // i
                    else if (ch === 109) bit = 8;  // m
                    else if (ch === 115) bit = 16; // s
                    else if (ch === 117) bit = 32; // u
                    else if (ch === 118) bit = 64; // v
                    else if (ch === 121) bit = 128;// y
                    else break;
                    // Duplicate flags or combining `u` + `v` is invalid in JS
                    if (mask & bit) { validFlags = false; break; }
                    mask |= bit;
                    p++;
                }
                const afterCh = p < len ? code.charCodeAt(p) : 0;
                if (validFlags && (mask & 64) !== 0 && (mask & 32) === 0
                    && afterCh !== 62 /* '>' in </div> */
                    && (p >= len || !isIdentPart(afterCh))) {
                    let back = idx - 1;
                    while (back >= 0 && !isLineTerminator(code.charCodeAt(back))) {
                        if (code.charCodeAt(back) === 47) return true;
                        back--;
                    }
                }
            }
            idx = code.indexOf('/', idx + 1);
        }
        return false;
    }

    // O(1) strided 64-bit fingerprint (samples <= 128 code units regardless of MB size; exact equality verified via `entry.source === code`).
    function fastFingerprint(str) {
        const len = str.length;
        let h1 = 0x811c9dc5 ^ len;
        let h2 = 0x9e3779b9 ^ len;
        const step = len > 128 ? (len >> 7) : 1;
        for (let k = 0; k < len; k += step) {
            const c = str.charCodeAt(k);
            h1 = Math.imul(h1 ^ c, 0x01000193);
            h2 = Math.imul(h2 ^ c, 0x85ebca6b);
        }
        if (len > 0) {
            const last = str.charCodeAt(len - 1);
            h1 = Math.imul(h1 ^ last, 0x01000193);
        }
        return (h1 >>> 0).toString(36) + '_' + (h2 >>> 0).toString(36);
    }

    // Shared, hash-keyed, auto-expiring boot cache so cross-iframe eval/Function compilations
    // (like __campusParts across 03/05/10) share results in <1.5ms while releasing 100% of RAM after boot!
    const DYNAMIC_CACHE_MAX_ENTRIES = 16;
    const DYNAMIC_CACHE_MAX_TOTAL_CHARS = 6500000;
    const DYNAMIC_CACHE_MAX_SINGLE_LEN = 3500000;
    const DYNAMIC_CACHE_TTL_MS = 20000;

    function getSharedDynamicCache() {
        try {
            if (typeof window !== 'undefined') {
                const host = (window.parent && window.parent !== window) ? window.parent : window;
                if (host) {
                    if (!host.__TT_SHARED_DYN_CACHE__) {
                        host.__TT_SHARED_DYN_CACHE__ = { map: new Map(), totalChars: 0, timer: null };
                    }
                    return host.__TT_SHARED_DYN_CACHE__;
                }
            }
        } catch { /* cross-origin fallback */ }
        if (!globalObj.__TT_SHARED_DYN_CACHE__) {
            globalObj.__TT_SHARED_DYN_CACHE__ = { map: new Map(), totalChars: 0, timer: null };
        }
        return globalObj.__TT_SHARED_DYN_CACHE__;
    }

    function scheduleDynamicCachePurge(state) {
        if (typeof setTimeout !== 'function') return;
        if (state.timer) clearTimeout(state.timer);
        state.timer = setTimeout(() => {
            state.map.clear();
            state.totalChars = 0;
            state.timer = null;
        }, DYNAMIC_CACHE_TTL_MS);
        if (state.timer && typeof state.timer.unref === 'function') {
            state.timer.unref();
        }
    }

    function transpileDynamicCode(code, patchStorageFlag) {
        if (typeof code !== 'string') return code;
        const hasLb = code.indexOf('(?<=') !== -1 || code.indexOf('(?<!') !== -1;
        const hasStorage = Boolean(patchStorageFlag) && (
            code.indexOf('localStorage') !== -1
            || code.indexOf('sessionStorage') !== -1
            || code.indexOf('indexedDB') !== -1
        );
        const hasImport = code.indexOf('import') !== -1;
        const hasVFlag = !hasLb && !hasStorage && !hasImport ? mightHaveRegexVFlag(code) : false;
        if (!hasLb && !hasVFlag && !hasStorage && !hasImport) {
            return code;
        }

        const cacheable = code.length <= DYNAMIC_CACHE_MAX_SINGLE_LEN;
        const state = cacheable ? getSharedDynamicCache() : null;
        const cacheKey = cacheable ? ((patchStorageFlag ? '1:' : '0:') + code.length + ':' + fastFingerprint(code)) : '';
        if (state && state.map.has(cacheKey)) {
            const entry = state.map.get(cacheKey);
            if (entry && entry.source === code) {
                state.map.delete(cacheKey);
                state.map.set(cacheKey, entry);
                scheduleDynamicCachePurge(state);
                return entry.output;
            }
        }

        const res = transpileForSafari15(code, {
            rewriteLookbehind: true,
            patchStorage: Boolean(patchStorageFlag),
            collectImports: false,
            rewriteDynamicImport: true,
            baseUrl: getEffectiveBaseUrl(),
        });
        const out = res.code;
        if (state && out.length <= DYNAMIC_CACHE_MAX_SINGLE_LEN) {
            const entryChars = code.length + out.length;
            while (state.map.size > 0 && (state.map.size >= DYNAMIC_CACHE_MAX_ENTRIES || state.totalChars + entryChars > DYNAMIC_CACHE_MAX_TOTAL_CHARS * 2)) {
                const oldestKey = state.map.keys().next().value;
                const oldEntry = state.map.get(oldestKey);
                state.map.delete(oldestKey);
                state.totalChars -= oldEntry ? (oldEntry.source.length + oldEntry.output.length) : 0;
            }
            state.map.set(cacheKey, { source: code, output: out });
            state.totalChars += entryChars;
            scheduleDynamicCachePurge(state);
        }
        return out;
    }

    // =========================================================================
    // Self-contained Safari 15.4 RegExp lookbehind (?<=...) / (?<!...) & /v polyfill.
    // Must remain 100% self-contained (zero outer closure references) so it can be
    // serialized via `.toString()` into Web Workers (e.g. v8-regex-worker.js).
    // =========================================================================
    function installSameRealmLookbehindRegExp(targetGlobal) {
        const g = targetGlobal || (typeof globalThis !== 'undefined' ? globalThis : self);
        if (!g || !g.RegExp) return g && g.RegExp;
        if (g.__TT_LOOKBEHIND_REGEXP_V2__) return g.RegExp;

        const BaseRegExp = g.__TT_NATIVE_REGEXP__ || g.RegExp;
        let nativeSupportsLookbehind = false;
        try {
            new BaseRegExp('(?<=a)(?<!b)');
            nativeSupportsLookbehind = true;
        } catch {
            nativeSupportsLookbehind = false;
        }
        if (nativeSupportsLookbehind) return g.RegExp;

        try {
            Object.defineProperty(g, '__TT_NATIVE_REGEXP__', {
                value: BaseRegExp,
                configurable: true,
                writable: true,
            });
        } catch { /* ignore */ }

        function normalizeFlags(flags) {
            if (flags === undefined) return '';
            const str = String(flags);
            const order = 'dgimsuvy';
            let out = '';
            for (let k = 0; k < order.length; k++) {
                const ch = order[k];
                if (str.includes(ch)) out += ch;
            }
            return out;
        }

        function advanceStringIndex(str, index, unicode) {
            if (!unicode || index + 1 >= str.length) return index + 1;
            const first = str.charCodeAt(index);
            if (first < 0xd800 || first > 0xdbff) return index + 1;
            const second = str.charCodeAt(index + 1);
            if (second < 0xdc00 || second > 0xdfff) return index + 1;
            return index + 2;
        }

        function scanInnerCaptures(innerSource) {
            let count = 0;
            const namedGroupNames = [];
            let inClass = false;
            let k = 0;
            while (k < innerSource.length) {
                const ch = innerSource[k];
                if (ch === '\\') {
                    k += 2;
                    continue;
                }
                if (inClass) {
                    if (ch === ']') inClass = false;
                    k += 1;
                    continue;
                }
                if (ch === '[') {
                    inClass = true;
                    k += 1;
                    continue;
                }
                if (ch === '(') {
                    if (innerSource.startsWith('(?:', k)
                        || innerSource.startsWith('(?=', k)
                        || innerSource.startsWith('(?!', k)
                        || innerSource.startsWith('(?<=', k)
                        || innerSource.startsWith('(?<!', k)) {
                        k += 1;
                        continue;
                    }
                    count += 1;
                    if (innerSource[k + 1] === '?' && innerSource[k + 2] === '<') {
                        const gt = innerSource.indexOf('>', k + 3);
                        if (gt !== -1) {
                            namedGroupNames.push(innerSource.slice(k + 3, gt));
                        }
                    }
                }
                k += 1;
            }
            return { innerCaptureCount: count, namedGroupNames };
        }

        /**
         * Statically computes UTF-16 code-unit length bounds [minUnits, maxUnits] of a lookbehind
         * pattern so `exec` can slice an O(1) window instead of O(N) `str.slice(0, pos)` and
         * jump across non-matching regions via native C++ RegExp seek.
         */
        function estimateLookbehindWindow(innerSource) {
            const len = innerSource.length;
            let pos = 0;
            let hasCaret = false;
            let hasWordBoundary = false;
            let bailed = false;

            function parseDisjunction() {
                let minU = Infinity;
                let maxU = 0;
                for (;;) {
                    const alt = parseAlternative();
                    if (alt.min < minU) minU = alt.min;
                    if (alt.max > maxU) maxU = alt.max;
                    if (pos < len && innerSource[pos] === '|') {
                        pos++;
                    } else {
                        break;
                    }
                }
                return { min: minU === Infinity ? 0 : minU, max: maxU };
            }

            function parseAlternative() {
                let sumMin = 0;
                let sumMax = 0;
                while (pos < len && !bailed) {
                    const ch = innerSource[pos];
                    if (ch === '|' || ch === ')') break;
                    const atom = parseAtom();
                    const q = parseQuantifier(atom.min, atom.max);
                    sumMin += q.min;
                    sumMax = (sumMax === Infinity || q.max === Infinity || sumMax + q.max > 4096)
                        ? Infinity
                        : (sumMax + q.max);
                }
                return { min: sumMin, max: sumMax };
            }

            function parseAtom() {
                const ch = innerSource[pos];
                if (ch === '^') {
                    pos++;
                    hasCaret = true;
                    bailed = true;
                    return { min: 0, max: Infinity };
                }
                if (ch === '$') {
                    pos++;
                    return { min: 0, max: 0 };
                }
                if (ch === '.') {
                    pos++;
                    return { min: 1, max: 2 };
                }
                if (ch === '\\') {
                    pos++;
                    if (pos >= len) return { min: 1, max: 2 };
                    const esc = innerSource[pos++];
                    if (esc === 'b' || esc === 'B') {
                        hasWordBoundary = true;
                        return { min: 0, max: 0 };
                    }
                    if ((esc >= '1' && esc <= '9') || esc === 'k') {
                        bailed = true;
                        return { min: 0, max: Infinity };
                    }
                    if (esc === 'x') {
                        pos = Math.min(len, pos + 2);
                        return { min: 1, max: 1 };
                    }
                    if (esc === 'u') {
                        if (innerSource[pos] === '{') {
                            const close = innerSource.indexOf('}', pos);
                            pos = close === -1 ? len : close + 1;
                        } else {
                            pos = Math.min(len, pos + 4);
                        }
                        return { min: 1, max: 2 };
                    }
                    if ((esc === 'p' || esc === 'P') && innerSource[pos] === '{') {
                        const close = innerSource.indexOf('}', pos);
                        pos = close === -1 ? len : close + 1;
                        return { min: 1, max: 2 };
                    }
                    if (esc === 'c') {
                        pos = Math.min(len, pos + 1);
                        return { min: 1, max: 1 };
                    }
                    return { min: 1, max: 2 };
                }
                if (ch === '[') {
                    pos++;
                    while (pos < len && innerSource[pos] !== ']') {
                        pos += innerSource[pos] === '\\' ? 2 : 1;
                    }
                    if (pos < len) pos++;
                    return { min: 1, max: 2 };
                }
                if (ch === '(') {
                    pos++;
                    if (innerSource[pos] === '?') {
                        const m1 = innerSource[pos + 1];
                        const m2 = innerSource[pos + 2];
                        if (m1 === ':') {
                            pos += 2;
                        } else if (m1 === '=' || m1 === '!' || (m1 === '<' && (m2 === '=' || m2 === '!'))) {
                            // Nested lookaround inside lookbehind: disable bounded slice
                            bailed = true;
                            return { min: 0, max: Infinity };
                        } else if (m1 === '<') {
                            const gt = innerSource.indexOf('>', pos + 2);
                            if (gt === -1) { bailed = true; return { min: 0, max: Infinity }; }
                            pos = gt + 1;
                        } else {
                            bailed = true;
                            return { min: 0, max: Infinity };
                        }
                    }
                    const inner = parseDisjunction();
                    if (innerSource[pos] === ')') pos++;
                    return inner;
                }
                const c0 = innerSource.charCodeAt(pos);
                if (c0 >= 0xd800 && c0 <= 0xdbff && pos + 1 < len) {
                    const c1 = innerSource.charCodeAt(pos + 1);
                    if (c1 >= 0xdc00 && c1 <= 0xdfff) {
                        pos += 2;
                        return { min: 1, max: 2 };
                    }
                }
                pos++;
                return { min: 1, max: 2 };
            }

            function parseQuantifier(aMin, aMax) {
                if (pos >= len) return { min: aMin, max: aMax };
                const ch = innerSource[pos];
                let qMin = aMin;
                let qMax = aMax;
                if (ch === '*') {
                    pos++;
                    qMin = 0;
                    qMax = Infinity;
                } else if (ch === '+') {
                    pos++;
                    qMin = aMin;
                    qMax = Infinity;
                } else if (ch === '?') {
                    pos++;
                    qMin = 0;
                    qMax = aMax;
                } else if (ch === '{') {
                    let p = pos + 1;
                    while (p < len && innerSource[p] >= '0' && innerSource[p] <= '9') p++;
                    if (p > pos + 1 && p < len && (innerSource[p] === '}' || innerSource[p] === ',')) {
                        const n = Number(innerSource.slice(pos + 1, p));
                        if (innerSource[p] === '}') {
                            pos = p + 1;
                            qMin = aMin * n;
                            qMax = aMax === Infinity ? Infinity : aMax * n;
                        } else {
                            let p2 = p + 1;
                            while (p2 < len && innerSource[p2] >= '0' && innerSource[p2] <= '9') p2++;
                            if (p2 < len && innerSource[p2] === '}') {
                                const m = p2 === p + 1 ? Infinity : Number(innerSource.slice(p + 1, p2));
                                pos = p2 + 1;
                                qMin = aMin * n;
                                qMax = (m === Infinity || aMax === Infinity) ? Infinity : aMax * m;
                            } else {
                                return { min: aMin, max: aMax };
                            }
                        }
                    } else {
                        return { min: aMin, max: aMax };
                    }
                } else {
                    return { min: aMin, max: aMax };
                }
                if (pos < len && innerSource[pos] === '?') pos++;
                if (qMax > 4096) qMax = Infinity;
                return { min: qMin, max: qMax };
            }

            const res = parseDisjunction();
            if (bailed || hasCaret || pos !== len || res.max === Infinity) {
                return { minUnits: 0, maxUnits: Infinity, canForwardSeek: false };
            }
            const windowUnits = res.max + (hasWordBoundary ? 2 : 0);
            return {
                minUnits: res.min,
                maxUnits: windowUnits,
                canForwardSeek: !hasWordBoundary && windowUnits < Infinity,
            };
        }

        function splitTopLevelAlternations(pattern) {
            const branches = [];
            let depth = 0;
            let inClass = false;
            let start = 0;
            for (let k = 0; k < pattern.length; k++) {
                const ch = pattern[k];
                if (ch === '\\') {
                    k += 1;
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
                if (ch === '(') depth += 1;
                else if (ch === ')' && depth > 0) depth -= 1;
                else if (ch === '|' && depth === 0) {
                    branches.push(pattern.slice(start, k));
                    start = k + 1;
                }
            }
            branches.push(pattern.slice(start));
            return branches;
        }

        function remapBranchBackrefs(branchSource, groupStart, totalOrigGroups) {
            if (groupStart === 0) return branchSource;
            let out = '';
            let inClass = false;
            let k = 0;
            while (k < branchSource.length) {
                const ch = branchSource[k];
                if (ch === '\\') {
                    if (k + 1 >= branchSource.length) {
                        out += ch;
                        k += 1;
                        continue;
                    }
                    const next = branchSource[k + 1];
                    if (!inClass && next >= '1' && next <= '9') {
                        let j = k + 1;
                        while (j < branchSource.length && branchSource[j] >= '0' && branchSource[j] <= '9') j++;
                        const digits = branchSource.slice(k + 1, j);
                        const num = Number(digits);
                        if (num >= 1 && num <= totalOrigGroups) {
                            if (num > groupStart) {
                                out += '\\' + (num - groupStart);
                            } else {
                                // Backref to a group in another untaken top-level branch matches empty string.
                                out += '(?:)';
                            }
                        } else {
                            out += '\\' + digits;
                        }
                        k = j;
                        continue;
                    }
                    out += branchSource.slice(k, k + 2);
                    k += 2;
                    continue;
                }
                if (inClass) {
                    if (ch === ']') inClass = false;
                    out += ch;
                    k += 1;
                    continue;
                }
                if (ch === '[') {
                    inClass = true;
                    out += ch;
                    k += 1;
                    continue;
                }
                out += ch;
                k += 1;
            }
            return out;
        }

        function rewriteLookbehindPattern(pattern) {
            const lookbehinds = [];
            const syntheticGroups = new Set();
            const origToNewGroup = [];
            const groupMap = []; // 1-indexed: { source: 'outer', newIdx } | { source: 'lb', lbIdx, innerCaptureIdx } | { source: 'none' }
            const allNamedGroupNames = [];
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
                        const lbIdx = lookbehinds.length;
                        const innerInfo = scanInnerCaptures(innerSource);
                        const winInfo = estimateLookbehindWindow(innerSource);
                        for (let n = 0; n < innerInfo.namedGroupNames.length; n++) {
                            allNamedGroupNames.push(innerInfo.namedGroupNames[n]);
                        }
                        lookbehinds.push({
                            syntheticGroupIndex: newGroupCount,
                            negated,
                            innerSource,
                            innerCaptureCount: innerInfo.innerCaptureCount,
                            namedGroupNames: innerInfo.namedGroupNames,
                            minUnits: winInfo.minUnits,
                            maxUnits: winInfo.maxUnits,
                            canForwardSeek: winInfo.canForwardSeek,
                        });
                        for (let cIdx = 1; cIdx <= innerInfo.innerCaptureCount; cIdx++) {
                            origGroupCount += 1;
                            groupMap[origGroupCount] = negated
                                ? { source: 'none' }
                                : { source: 'lb', lbIdx, innerCaptureIdx: cIdx };
                        }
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
                        groupMap[origGroupCount] = { source: 'outer', newIdx: newGroupCount };
                        if (pattern[i + 1] === '?' && pattern[i + 2] === '<') {
                            const gt = pattern.indexOf('>', i + 3);
                            if (gt !== -1) {
                                allNamedGroupNames.push(pattern.slice(i + 3, gt));
                            }
                        }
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
            for (let t = 0; t < tokens.length; t++) {
                const tok = tokens[t];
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

            // Prepare top-level alternation metadata for lazy backtracking if a lookbehind fails.
            const rawBranches = splitTopLevelAlternations(pattern);
            let branchMeta = null;
            if (rawBranches.length > 1) {
                branchMeta = [];
                let offset = 0;
                for (let b = 0; b < rawBranches.length; b++) {
                    const bSrc = rawBranches[b];
                    const info = scanInnerCaptures(bSrc);
                    branchMeta.push({
                        source: remapBranchBackrefs(bSrc, offset, origGroupCount),
                        groupStart: offset,
                        groupCount: info.innerCaptureCount,
                    });
                    offset += info.innerCaptureCount;
                }
            }

            return {
                strippedSource,
                lookbehinds,
                syntheticGroups,
                groupMap,
                totalOrigGroups: origGroupCount,
                allNamedGroupNames,
                branchMeta,
            };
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
                // Pass `normFlags` (NOT `innerFlags`) to super so C++ internal flags match `originalFlags`!
                super(compiled.strippedSource, normFlags);
                const lbFlags = normFlags.replace(/[gy]/g, '');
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
                this._groupMap = compiled.groupMap;
                this._totalOrigGroups = compiled.totalOrigGroups;
                this._allNamedGroupNames = compiled.allNamedGroupNames;
                this._branchMeta = compiled.branchMeta;
                this._compiledBranches = null;
                this._inner = new BaseRegExp(compiled.strippedSource, innerFlags);
                this._lookbehinds = compiled.lookbehinds.map(lb => ({
                    syntheticGroupIndex: lb.syntheticGroupIndex,
                    negated: lb.negated,
                    namedGroupNames: lb.namedGroupNames,
                    minUnits: lb.minUnits,
                    maxUnits: lb.maxUnits,
                    lbRegex: compileInnerLookbehind(lb.innerSource, lbFlags),
                }));
                this._leadSeek = null;
                this._leadLb = null;
                this._pureAtomSplitSeek = null;
                if (!this._branchMeta
                    && compiled.strippedSource.startsWith('()')
                    && compiled.lookbehinds.length > 0
                    && compiled.lookbehinds[0].syntheticGroupIndex === 1
                    && !compiled.lookbehinds[0].negated
                    && compiled.lookbehinds[0].canForwardSeek
                    && compiled.lookbehinds[0].innerSource.indexOf('(?<=') === -1
                    && compiled.lookbehinds[0].innerSource.indexOf('(?<!') === -1) {
                    try {
                        const seekFlags = normalizeFlags(lbFlags.replace(/d/g, '') + 'g');
                        this._leadSeek = new BaseRegExp(compiled.lookbehinds[0].innerSource, seekFlags);
                        this._leadLb = this._lookbehinds[0];
                        // Ultra-fast native C++ path for `str.split(/(?<=singleAtom)/)` (e.g. sentence splitting `/(?<=[。！？!?；;\n])/u`)
                        if (compiled.strippedSource === '()'
                            && compiled.lookbehinds.length === 1
                            && this._totalOrigGroups === 0
                            && compiled.lookbehinds[0].minUnits === 1
                            && compiled.lookbehinds[0].maxUnits === 2) {
                            this._pureAtomSplitSeek = new BaseRegExp(compiled.lookbehinds[0].innerSource, seekFlags);
                        }
                    } catch {
                        this._leadSeek = null;
                        this._leadLb = null;
                        this._pureAtomSplitSeek = null;
                    }
                }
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

            test(input) {
                return this.exec(input) !== null;
            }

            [Symbol.split](string, limit) {
                const S = String(string);
                const lim = limit === undefined ? 0xffffffff : (limit >>> 0);
                if (lim === 0) return [];
                if (S.length === 0) {
                    const emptyCheck = new PatchedRegExp(this._origSource, this._origFlags.replace(/[gy]/g, ''));
                    return emptyCheck.exec(S) !== null ? [] : [''];
                }
                if (this._pureAtomSplitSeek) {
                    const seek = this._pureAtomSplitSeek;
                    seek.lastIndex = 0;
                    const A = [];
                    let p = 0;
                    for (let m = seek.exec(S); m !== null; m = seek.exec(S)) {
                        const splitPos = m.index + m[0].length;
                        if (splitPos === 0) continue;
                        if (splitPos >= S.length) break;
                        if (splitPos > p) {
                            A.push(S.slice(p, splitPos));
                            if (A.length === lim) return A;
                            p = splitPos;
                        }
                    }
                    A.push(S.slice(p));
                    return A;
                }
                const searchFlags = normalizeFlags(this._origFlags.replace(/y/g, '') + 'g');
                const searcher = new PatchedRegExp(this._origSource, searchFlags);
                const A = [];
                let p = 0;
                let q = 0;
                while (q < S.length) {
                    searcher.lastIndex = q;
                    const z = searcher.exec(S);
                    if (z === null || z.index >= S.length) {
                        break;
                    }
                    const start = z.index;
                    const end = start + z[0].length;
                    if (end === p && start === p) {
                        q = advanceStringIndex(S, q, this._origUnicode);
                        continue;
                    }
                    A.push(S.slice(p, start));
                    if (A.length === lim) return A;
                    p = end;
                    for (let k = 1; k < z.length; k++) {
                        A.push(z[k]);
                        if (A.length === lim) return A;
                    }
                    q = end === start ? advanceStringIndex(S, start, this._origUnicode) : end;
                }
                A.push(S.slice(p));
                return A;
            }

            _tryBranchesAt(str, pos) {
                if (!this._branchMeta) return null;
                if (!this._compiledBranches) {
                    const branchStickyFlags = normalizeFlags(this._origFlags.replace(/g/g, '') + 'y');
                    this._compiledBranches = this._branchMeta.map(b => ({
                        regex: new PatchedRegExp('(?:' + b.source + ')', branchStickyFlags),
                        groupStart: b.groupStart,
                        groupCount: b.groupCount,
                    }));
                }
                for (let b = 0; b < this._compiledBranches.length; b++) {
                    const branch = this._compiledBranches[b];
                    branch.regex.lastIndex = pos;
                    const m = branch.regex.exec(str);
                    if (m) {
                        const out = new Array(1 + this._totalOrigGroups);
                        out[0] = m[0];
                        for (let j = 1; j <= branch.groupCount; j++) {
                            out[branch.groupStart + j] = m[j];
                        }
                        out.index = m.index;
                        out.input = str;
                        if (this._allNamedGroupNames.length > 0) {
                            const groups = Object.create(null);
                            for (let n = 0; n < this._allNamedGroupNames.length; n++) {
                                groups[this._allNamedGroupNames[n]] = undefined;
                            }
                            if (m.groups) {
                                const keys = Object.keys(m.groups);
                                for (let n = 0; n < keys.length; n++) {
                                    groups[keys[n]] = m.groups[keys[n]];
                                }
                            }
                            out.groups = groups;
                        } else {
                            out.groups = undefined;
                        }
                        if (this._origHasIndices && m.indices) {
                            const outIndices = new Array(1 + this._totalOrigGroups);
                            outIndices[0] = m.indices[0];
                            for (let j = 1; j <= branch.groupCount; j++) {
                                outIndices[branch.groupStart + j] = m.indices[j];
                            }
                            if (this._allNamedGroupNames.length > 0) {
                                const idxGroups = Object.create(null);
                                for (let n = 0; n < this._allNamedGroupNames.length; n++) {
                                    idxGroups[this._allNamedGroupNames[n]] = undefined;
                                }
                                if (m.indices.groups) {
                                    const keys = Object.keys(m.indices.groups);
                                    for (let n = 0; n < keys.length; n++) {
                                        idxGroups[keys[n]] = m.indices.groups[keys[n]];
                                    }
                                }
                                outIndices.groups = idxGroups;
                            } else {
                                outIndices.groups = undefined;
                            }
                            out.indices = outIndices;
                        }
                        return out;
                    }
                }
                return null;
            }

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
                    if (!this._origSticky && this._leadSeek && this._leadLb) {
                        this._leadSeek.lastIndex = Math.max(0, searchPos - this._leadLb.maxUnits);
                        const seekHit = this._leadSeek.exec(str);
                        if (!seekHit) {
                            if (isStateful) this.lastIndex = 0;
                            return null;
                        }
                        const minEnd = seekHit.index + this._leadLb.minUnits;
                        if (minEnd > searchPos) {
                            searchPos = minEnd;
                            if (searchPos > str.length) break;
                        }
                    }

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
                    const lbMatches = new Array(this._lookbehinds.length);
                    const lbSliceStarts = this._origHasIndices ? new Array(this._lookbehinds.length) : null;
                    for (let lbIdx = 0; lbIdx < this._lookbehinds.length; lbIdx++) {
                        const lb = this._lookbehinds[lbIdx];
                        const span = raw.indices ? raw.indices[lb.syntheticGroupIndex] : undefined;
                        if (!span) {
                            lbMatches[lbIdx] = null;
                            if (lbSliceStarts) lbSliceStarts[lbIdx] = 0;
                            continue;
                        }
                        const sliceStart = lb.maxUnits < Infinity ? Math.max(0, span[0] - lb.maxUnits) : 0;
                        if (lbSliceStarts) lbSliceStarts[lbIdx] = sliceStart;
                        const prefix = (sliceStart === 0 && span[0] === str.length) ? str : str.slice(sliceStart, span[0]);
                        const lbMatch = lb.lbRegex.exec(prefix);
                        lbMatches[lbIdx] = lbMatch;
                        const matched = Boolean(lbMatch);
                        if (lb.negated ? matched : !matched) {
                            passed = false;
                            break;
                        }
                    }

                    if (passed) {
                        if (isStateful) {
                            this.lastIndex = raw.index + raw[0].length;
                        }
                        const out = new Array(1 + this._totalOrigGroups);
                        out[0] = raw[0];
                        const outIndices = this._origHasIndices ? new Array(1 + this._totalOrigGroups) : null;
                        if (outIndices && raw.indices) outIndices[0] = raw.indices[0];

                        for (let origIdx = 1; origIdx <= this._totalOrigGroups; origIdx++) {
                            const entry = this._groupMap[origIdx];
                            if (!entry || entry.source === 'none') {
                                out[origIdx] = undefined;
                                if (outIndices) outIndices[origIdx] = undefined;
                            } else if (entry.source === 'outer') {
                                out[origIdx] = raw[entry.newIdx];
                                if (outIndices && raw.indices) outIndices[origIdx] = raw.indices[entry.newIdx];
                            } else if (entry.source === 'lb') {
                                const lm = lbMatches[entry.lbIdx];
                                out[origIdx] = lm ? lm[entry.innerCaptureIdx] : undefined;
                                if (outIndices) {
                                    const rawSpan = (lm && lm.indices) ? lm.indices[entry.innerCaptureIdx] : undefined;
                                    const off = lbSliceStarts ? lbSliceStarts[entry.lbIdx] : 0;
                                    outIndices[origIdx] = rawSpan ? [rawSpan[0] + off, rawSpan[1] + off] : undefined;
                                }
                            }
                        }

                        out.index = raw.index;
                        out.input = raw.input;
                        if (this._allNamedGroupNames.length > 0) {
                            const groups = Object.create(null);
                            for (let n = 0; n < this._allNamedGroupNames.length; n++) {
                                groups[this._allNamedGroupNames[n]] = undefined;
                            }
                            if (raw.groups) {
                                const keys = Object.keys(raw.groups);
                                for (let n = 0; n < keys.length; n++) {
                                    if (raw.groups[keys[n]] !== undefined) {
                                        groups[keys[n]] = raw.groups[keys[n]];
                                    }
                                }
                            }
                            for (let lbIdx = 0; lbIdx < this._lookbehinds.length; lbIdx++) {
                                const lb = this._lookbehinds[lbIdx];
                                const lm = lbMatches[lbIdx];
                                if (!lb.negated && lm && lm.groups) {
                                    const keys = Object.keys(lm.groups);
                                    for (let n = 0; n < keys.length; n++) {
                                        if (lm.groups[keys[n]] !== undefined) {
                                            groups[keys[n]] = lm.groups[keys[n]];
                                        }
                                    }
                                }
                            }
                            out.groups = groups;
                        } else {
                            out.groups = raw.groups;
                        }

                        if (outIndices) {
                            if (this._allNamedGroupNames.length > 0) {
                                const idxGroups = Object.create(null);
                                for (let n = 0; n < this._allNamedGroupNames.length; n++) {
                                    idxGroups[this._allNamedGroupNames[n]] = undefined;
                                }
                                if (raw.indices && raw.indices.groups) {
                                    const keys = Object.keys(raw.indices.groups);
                                    for (let n = 0; n < keys.length; n++) {
                                        if (raw.indices.groups[keys[n]] !== undefined) {
                                            idxGroups[keys[n]] = raw.indices.groups[keys[n]];
                                        }
                                    }
                                }
                                for (let lbIdx = 0; lbIdx < this._lookbehinds.length; lbIdx++) {
                                    const lb = this._lookbehinds[lbIdx];
                                    const lm = lbMatches[lbIdx];
                                    const off = lbSliceStarts ? lbSliceStarts[lbIdx] : 0;
                                    if (!lb.negated && lm && lm.indices && lm.indices.groups) {
                                        const keys = Object.keys(lm.indices.groups);
                                        for (let n = 0; n < keys.length; n++) {
                                            const sp = lm.indices.groups[keys[n]];
                                            if (sp !== undefined) {
                                                idxGroups[keys[n]] = off ? [sp[0] + off, sp[1] + off] : sp;
                                            }
                                        }
                                    }
                                }
                                outIndices.groups = idxGroups;
                            } else {
                                outIndices.groups = raw.indices ? raw.indices.groups : undefined;
                            }
                            out.indices = outIndices;
                        }
                        return out;
                    }

                    // Lookbehind failed at raw.index: try top-level alternation branches at raw.index before advancing.
                    if (this._branchMeta) {
                        const branchHit = this._tryBranchesAt(str, raw.index);
                        if (branchHit) {
                            if (isStateful) {
                                this.lastIndex = branchHit.index + branchHit[0].length;
                            }
                            return branchHit;
                        }
                    }

                    if (this._origSticky) {
                        this.lastIndex = 0;
                        return null;
                    }
                    searchPos = advanceStringIndex(str, raw.index, this._origUnicode);
                }

                if (isStateful) this.lastIndex = 0;
                return null;
            }
        }

        function PatchedRegExp(pattern, flags) {
            const isRegExpObj = pattern instanceof BaseRegExp
                || pattern instanceof LookbehindRegExp
                || Object.prototype.toString.call(pattern) === '[object RegExp]';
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
        for (let p = 0; p < legacyStaticProps.length; p++) {
            const prop = legacyStaticProps[p];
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
        g.RegExp = PatchedRegExp;
        g.__TT_LOOKBEHIND_REGEXP_V2__ = true;
        return PatchedRegExp;
    }

    // =========================================================================
    // Pure-JS RFC 1951 (raw deflate) / RFC 1950 (zlib) / RFC 1952 (gzip) inflate
    // =========================================================================
    const LEN_BASE = new Uint16Array([
        3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31,
        35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258,
    ]);
    const LEN_EXTRA = new Uint8Array([
        0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2,
        3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0,
    ]);
    const DIST_BASE = new Uint16Array([
        1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193,
        257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577,
    ]);
    const DIST_EXTRA = new Uint8Array([
        0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6,
        7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13,
    ]);
    const CL_ORDER = new Uint8Array([16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15]);

    function buildHuffmanTable(lengths, numSyms) {
        let maxBits = 0;
        for (let k = 0; k < numSyms; k++) {
            if (lengths[k] > maxBits) maxBits = lengths[k];
        }
        if (maxBits === 0) {
            return { table: new Int32Array(1), maxBits: 0, mask: 0 };
        }
        if (maxBits > 15) {
            throw new TypeError('Invalid Huffman code length');
        }
        const blCount = new Int32Array(maxBits + 1);
        for (let k = 0; k < numSyms; k++) {
            if (lengths[k] > 0) blCount[lengths[k]]++;
        }
        const nextCode = new Int32Array(maxBits + 1);
        let code = 0;
        for (let bits = 1; bits <= maxBits; bits++) {
            code = (code + blCount[bits - 1]) << 1;
            nextCode[bits] = code;
        }
        const tableSize = 1 << maxBits;
        const table = new Int32Array(tableSize);
        for (let sym = 0; sym < numSyms; sym++) {
            const len = lengths[sym];
            if (len === 0) continue;
            let c = nextCode[len]++;
            // Bit-reverse `len` bits of `c` for LSB-first lookup
            let rev = 0;
            for (let b = 0; b < len; b++) {
                rev = (rev << 1) | (c & 1);
                c >>>= 1;
            }
            const entry = (sym << 5) | len;
            const step = 1 << len;
            for (let idx = rev; idx < tableSize; idx += step) {
                table[idx] = entry;
            }
        }
        return { table, maxBits, mask: tableSize - 1 };
    }

    let fixedLitLenTable = null;
    let fixedDistTable = null;
    function getFixedTables() {
        if (!fixedLitLenTable) {
            const ll = new Uint8Array(288);
            for (let k = 0; k <= 143; k++) ll[k] = 8;
            for (let k = 144; k <= 255; k++) ll[k] = 9;
            for (let k = 256; k <= 279; k++) ll[k] = 7;
            for (let k = 280; k <= 287; k++) ll[k] = 8;
            fixedLitLenTable = buildHuffmanTable(ll, 288);

            const dl = new Uint8Array(32);
            for (let k = 0; k < 32; k++) dl[k] = 5;
            fixedDistTable = buildHuffmanTable(dl, 32);
        }
        return { litLen: fixedLitLenTable, dist: fixedDistTable };
    }

    function inflateRaw(src, startOffset, endOffset) {
        let pos = startOffset;
        let bitBuf = 0;
        let bitLen = 0;

        let out = new Uint8Array(Math.max(256, (endOffset - startOffset) * 3));
        let outLen = 0;

        function ensureOut(extra) {
            if (outLen + extra <= out.length) return;
            let nextCap = out.length * 2;
            while (nextCap < outLen + extra) nextCap *= 2;
            const grown = new Uint8Array(nextCap);
            grown.set(out.subarray(0, outLen));
            out = grown;
        }

        function readBits(n) {
            while (bitLen < n) {
                if (pos >= endOffset) throw new TypeError('Unexpected end of deflate stream');
                bitBuf |= src[pos++] << bitLen;
                bitLen += 8;
            }
            const val = bitBuf & ((1 << n) - 1);
            bitBuf >>>= n;
            bitLen -= n;
            return val;
        }

        function alignByte() {
            const drop = bitLen & 7;
            if (drop > 0) {
                bitBuf >>>= drop;
                bitLen -= drop;
            }
        }

        function readAlignedByte() {
            if (bitLen >= 8) {
                const b = bitBuf & 0xff;
                bitBuf >>>= 8;
                bitLen -= 8;
                return b;
            }
            if (pos >= endOffset) throw new TypeError('Unexpected end of deflate stream');
            return src[pos++];
        }

        function decodeSym(huff) {
            if (huff.maxBits === 0) throw new TypeError('Invalid Huffman table');
            while (bitLen < huff.maxBits && pos < endOffset) {
                bitBuf |= src[pos++] << bitLen;
                bitLen += 8;
            }
            const entry = huff.table[bitBuf & huff.mask];
            const len = entry & 31;
            if (len === 0 || len > bitLen) {
                throw new TypeError('Invalid Huffman code in deflate stream');
            }
            bitBuf >>>= len;
            bitLen -= len;
            return entry >>> 5;
        }

        let bfinal = 0;
        while (!bfinal) {
            bfinal = readBits(1);
            const btype = readBits(2);
            if (btype === 0) {
                alignByte();
                const b0 = readAlignedByte();
                const b1 = readAlignedByte();
                const n0 = readAlignedByte();
                const n1 = readAlignedByte();
                const blockLen = b0 | (b1 << 8);
                const nlen = n0 | (n1 << 8);
                if ((blockLen ^ 0xffff) !== nlen) {
                    throw new TypeError('Invalid stored deflate block length');
                }
                ensureOut(blockLen);
                for (let k = 0; k < blockLen; k++) {
                    out[outLen++] = readAlignedByte();
                }
            } else if (btype === 1 || btype === 2) {
                let litLenTable;
                let distTable;
                if (btype === 1) {
                    const fixed = getFixedTables();
                    litLenTable = fixed.litLen;
                    distTable = fixed.dist;
                } else {
                    const hlit = readBits(5) + 257;
                    const hdist = readBits(5) + 1;
                    const hclen = readBits(4) + 4;
                    if (hlit > 286 || hdist > 30) {
                        throw new TypeError('Invalid dynamic Huffman header');
                    }
                    const clLens = new Uint8Array(19);
                    for (let k = 0; k < hclen; k++) {
                        clLens[CL_ORDER[k]] = readBits(3);
                    }
                    const clTable = buildHuffmanTable(clLens, 19);
                    const total = hlit + hdist;
                    const allLens = new Uint8Array(total);
                    let idx = 0;
                    while (idx < total) {
                        const sym = decodeSym(clTable);
                        if (sym < 16) {
                            allLens[idx++] = sym;
                        } else if (sym === 16) {
                            if (idx === 0) throw new TypeError('Invalid code length repeat');
                            const rep = 3 + readBits(2);
                            const prev = allLens[idx - 1];
                            if (idx + rep > total) throw new TypeError('Code length repeat overflow');
                            for (let r = 0; r < rep; r++) allLens[idx++] = prev;
                        } else if (sym === 17) {
                            const rep = 3 + readBits(3);
                            if (idx + rep > total) throw new TypeError('Code length zero repeat overflow');
                            idx += rep;
                        } else if (sym === 18) {
                            const rep = 11 + readBits(7);
                            if (idx + rep > total) throw new TypeError('Code length zero repeat overflow');
                            idx += rep;
                        } else {
                            throw new TypeError('Invalid code length symbol');
                        }
                    }
                    litLenTable = buildHuffmanTable(allLens, hlit);
                    distTable = buildHuffmanTable(allLens.subarray(hlit), hdist);
                }

                for (;;) {
                    const sym = decodeSym(litLenTable);
                    if (sym < 256) {
                        ensureOut(1);
                        out[outLen++] = sym;
                    } else if (sym === 256) {
                        break;
                    } else {
                        const li = sym - 257;
                        if (li >= 29) throw new TypeError('Invalid deflate length code');
                        const extraLen = LEN_EXTRA[li];
                        const length = LEN_BASE[li] + (extraLen ? readBits(extraLen) : 0);
                        const di = decodeSym(distTable);
                        if (di >= 30) throw new TypeError('Invalid deflate distance code');
                        const extraDist = DIST_EXTRA[di];
                        const dist = DIST_BASE[di] + (extraDist ? readBits(extraDist) : 0);
                        if (dist > outLen) throw new TypeError('Invalid deflate lookback distance');
                        ensureOut(length);
                        let srcIdx = outLen - dist;
                        for (let k = 0; k < length; k++) {
                            out[outLen++] = out[srcIdx++];
                        }
                    }
                }
            } else {
                throw new TypeError('Invalid deflate block type');
            }
        }

        return {
            bytes: out.subarray(0, outLen),
            nextPos: pos - (bitLen >> 3),
        };
    }

    function inflateBytes(input, format) {
        const bytes = input instanceof Uint8Array
            ? input
            : (input instanceof ArrayBuffer
                ? new Uint8Array(input)
                : (ArrayBuffer.isView(input)
                    ? new Uint8Array(input.buffer, input.byteOffset, input.byteLength)
                    : null));
        if (!bytes) throw new TypeError('Expected BufferSource');
        const fmt = String(format || '');
        if (fmt === 'deflate-raw') {
            return inflateRaw(bytes, 0, bytes.length).bytes;
        }
        if (fmt === 'deflate') {
            if (bytes.length < 6) throw new TypeError('Invalid zlib stream: too short');
            const cmf = bytes[0];
            const flg = bytes[1];
            if ((cmf & 0x0f) !== 8 || ((cmf << 8) + flg) % 31 !== 0) {
                throw new TypeError('Invalid zlib header');
            }
            const hasDict = (flg & 0x20) !== 0;
            const start = hasDict ? 6 : 2;
            if (start > bytes.length - 4) throw new TypeError('Invalid zlib stream');
            return inflateRaw(bytes, start, bytes.length - 4).bytes;
        }
        if (fmt === 'gzip') {
            if (bytes.length < 18) throw new TypeError('Invalid gzip stream: too short');
            const outputs = [];
            let totalOut = 0;
            let offset = 0;
            while (offset < bytes.length) {
                if (offset + 18 > bytes.length || bytes[offset] !== 0x1f || bytes[offset + 1] !== 0x8b || bytes[offset + 2] !== 8) {
                    throw new TypeError('Invalid gzip header');
                }
                const flg = bytes[offset + 3];
                offset += 10;
                if (flg & 4) { // FEXTRA
                    if (offset + 2 > bytes.length) throw new TypeError('Invalid gzip FEXTRA');
                    const xlen = bytes[offset] | (bytes[offset + 1] << 8);
                    offset += 2 + xlen;
                }
                if (flg & 8) { // FNAME
                    while (offset < bytes.length && bytes[offset] !== 0) offset++;
                    offset++;
                }
                if (flg & 16) { // FCOMMENT
                    while (offset < bytes.length && bytes[offset] !== 0) offset++;
                    offset++;
                }
                if (flg & 2) { // FHCRC
                    offset += 2;
                }
                if (offset > bytes.length - 8) throw new TypeError('Truncated gzip header');
                const res = inflateRaw(bytes, offset, bytes.length - 8);
                outputs.push(res.bytes);
                totalOut += res.bytes.length;
                offset = res.nextPos + 8; // skip 8-byte CRC32 + ISIZE trailer
                if (offset > bytes.length) offset = bytes.length;
            }
            if (outputs.length === 1) return outputs[0];
            const merged = new Uint8Array(totalOut);
            let cursor = 0;
            for (let k = 0; k < outputs.length; k++) {
                merged.set(outputs[k], cursor);
                cursor += outputs[k].length;
            }
            return merged;
        }
        throw new TypeError('Unsupported compression format: ' + fmt);
    }

    // =========================================================================
    // Safari 15.4 CSS Compatibility Normalizer (cq*, backdrop-filter, color-mix)
    // =========================================================================
    function splitTopLevelCommas(str) {
        const parts = [];
        let cur = '';
        let depth = 0;
        for (let k = 0; k < str.length; k++) {
            const ch = str[k];
            if (ch === '(') depth++;
            else if (ch === ')' && depth > 0) depth--;
            else if (ch === ',' && depth === 0) {
                parts.push(cur.trim());
                cur = '';
                continue;
            }
            cur += ch;
        }
        if (cur.trim()) parts.push(cur.trim());
        return parts;
    }

    function parseConcreteCssColor(rawToken) {
        const tok = String(rawToken || '').trim();
        if (!tok) return null;
        const lower = tok.toLowerCase();
        if (lower === 'transparent') return { r: 0, g: 0, b: 0, a: 0 };
        if (lower === 'white') return { r: 255, g: 255, b: 255, a: 1 };
        if (lower === 'black') return { r: 0, g: 0, b: 0, a: 1 };

        // var(--x, <fallback>) -> try resolving concrete fallback
        if (lower.startsWith('var(') && tok.endsWith(')')) {
            const inner = tok.slice(4, -1);
            const commaIdx = inner.indexOf(',');
            if (commaIdx !== -1) {
                return parseConcreteCssColor(inner.slice(commaIdx + 1));
            }
            return null;
        }

        // Hex color: #rgb, #rgba, #rrggbb, #rrggbbaa
        if (tok[0] === '#') {
            const hex = tok.slice(1);
            if (/^[0-9a-f]{3}$/i.test(hex)) {
                return {
                    r: parseInt(hex[0] + hex[0], 16),
                    g: parseInt(hex[1] + hex[1], 16),
                    b: parseInt(hex[2] + hex[2], 16),
                    a: 1,
                };
            }
            if (/^[0-9a-f]{4}$/i.test(hex)) {
                return {
                    r: parseInt(hex[0] + hex[0], 16),
                    g: parseInt(hex[1] + hex[1], 16),
                    b: parseInt(hex[2] + hex[2], 16),
                    a: parseInt(hex[3] + hex[3], 16) / 255,
                };
            }
            if (/^[0-9a-f]{6}$/i.test(hex)) {
                return {
                    r: parseInt(hex.slice(0, 2), 16),
                    g: parseInt(hex.slice(2, 4), 16),
                    b: parseInt(hex.slice(4, 6), 16),
                    a: 1,
                };
            }
            if (/^[0-9a-f]{8}$/i.test(hex)) {
                return {
                    r: parseInt(hex.slice(0, 2), 16),
                    g: parseInt(hex.slice(2, 4), 16),
                    b: parseInt(hex.slice(4, 6), 16),
                    a: parseInt(hex.slice(6, 8), 16) / 255,
                };
            }
            return null;
        }

        // rgb(...) / rgba(...)
        const rgbMatch = tok.match(/^rgba?\(\s*([^)]+)\s*\)$/i);
        if (rgbMatch) {
            const body = rgbMatch[1].trim();
            let nums;
            let alpha = 1;
            if (body.includes('/')) {
                const slashParts = body.split('/');
                nums = slashParts[0].trim().split(/[\s,]+/).filter(Boolean);
                const aStr = slashParts[1].trim();
                alpha = aStr.endsWith('%') ? parseFloat(aStr) / 100 : parseFloat(aStr);
            } else {
                nums = body.split(/[\s,]+/).filter(Boolean);
                if (nums.length === 4) {
                    alpha = nums[3].endsWith('%') ? parseFloat(nums[3]) / 100 : parseFloat(nums[3]);
                }
            }
            if (nums.length >= 3) {
                const parseChan = (v) => v.endsWith('%') ? Math.round((parseFloat(v) / 100) * 255) : parseFloat(v);
                const r = parseChan(nums[0]);
                const g = parseChan(nums[1]);
                const b = parseChan(nums[2]);
                if (Number.isFinite(r) && Number.isFinite(g) && Number.isFinite(b) && Number.isFinite(alpha)) {
                    return {
                        r: Math.max(0, Math.min(255, r)),
                        g: Math.max(0, Math.min(255, g)),
                        b: Math.max(0, Math.min(255, b)),
                        a: Math.max(0, Math.min(1, alpha)),
                    };
                }
            }
        }
        return null;
    }

    function parseColorMixArg(arg) {
        const s = String(arg || '').trim();
        // Trailing percentage: `<color> 25%`
        const trail = s.match(/^([\s\S]+?)\s+(\d+(?:\.\d+)?)%$/);
        if (trail) {
            return { color: trail[1].trim(), pct: parseFloat(trail[2]) };
        }
        // Leading percentage: `25% <color>`
        const lead = s.match(/^(\d+(?:\.\d+)?)%\s+([\s\S]+)$/);
        if (lead) {
            return { color: lead[2].trim(), pct: parseFloat(lead[1]) };
        }
        return { color: s, pct: null };
    }

    function resolveColorMixExpression(inner) {
        const parts = splitTopLevelCommas(inner);
        if (parts.length < 3) return null;
        const a1 = parseColorMixArg(parts[1]);
        const a2 = parseColorMixArg(parts[2]);
        let p1 = a1.pct;
        let p2 = a2.pct;
        if (p1 === null && p2 === null) {
            p1 = 50;
            p2 = 50;
        } else if (p1 === null) {
            p1 = Math.max(0, 100 - p2);
        } else if (p2 === null) {
            p2 = Math.max(0, 100 - p1);
        }

        const c1 = parseConcreteCssColor(a1.color);
        const c2 = parseConcreteCssColor(a2.color);

        if (c1 && c2) {
            const sum = p1 + p2;
            if (sum <= 0) return 'transparent';
            const w1 = p1 / sum;
            const w2 = p2 / sum;
            const alphaMult = sum < 100 ? (sum / 100) : 1;
            const mixedA = c1.a * w1 + c2.a * w2;
            const outA = mixedA * alphaMult;
            if (outA <= 0.0005) return 'transparent';
            const r = Math.round((c1.r * c1.a * w1 + c2.r * c2.a * w2) / mixedA);
            const g = Math.round((c1.g * c1.a * w1 + c2.g * c2.a * w2) / mixedA);
            const b = Math.round((c1.b * c1.a * w1 + c2.b * c2.a * w2) / mixedA);
            if (Math.abs(outA - 1) < 0.001) {
                return `rgb(${r}, ${g}, ${b})`;
            }
            return `rgba(${r}, ${g}, ${b}, ${+outA.toFixed(3)})`;
        }

        const is1Transparent = a1.color.trim().toLowerCase() === 'transparent';
        const is2Transparent = a2.color.trim().toLowerCase() === 'transparent';
        if (is2Transparent && !is1Transparent) {
            if (p1 <= 35) {
                return `rgba(128, 128, 128, ${+(p1 / 100).toFixed(3)})`;
            }
            return a1.color;
        }
        if (is1Transparent && !is2Transparent) {
            if (p2 <= 35) {
                return `rgba(128, 128, 128, ${+(p2 / 100).toFixed(3)})`;
            }
            return a2.color;
        }

        return p1 >= 50 ? a1.color : a2.color;
    }

    function replaceAllColorMix(cssText) {
        let result = cssText;
        let safety = 0;
        while (safety++ < 64) {
            const lower = result.toLowerCase();
            const start = lower.indexOf('color-mix(');
            if (start === -1) break;
            let out = '';
            let cursor = 0;
            let changed = false;
            while (cursor < result.length) {
                const idx = lower.indexOf('color-mix(', cursor);
                if (idx === -1) {
                    out += result.slice(cursor);
                    break;
                }
                let depth = 1;
                let p = idx + 'color-mix('.length;
                while (p < result.length && depth > 0) {
                    const ch = result[p];
                    if (ch === '(') depth++;
                    else if (ch === ')') depth--;
                    p++;
                }
                if (depth !== 0) {
                    out += result.slice(cursor);
                    break;
                }
                const inner = result.slice(idx + 'color-mix('.length, p - 1);
                // If nested color-mix exists inside inner, resolve inner first.
                const resolvedInner = inner.toLowerCase().includes('color-mix(')
                    ? replaceAllColorMix(inner)
                    : inner;
                const fallback = resolveColorMixExpression(resolvedInner);
                out += result.slice(cursor, idx) + (fallback || result.slice(idx, p));
                if (fallback) changed = true;
                cursor = p;
            }
            result = out;
            if (!changed) break;
        }
        return result;
    }

    function detectCssCapabilities() {
        if (typeof window === 'undefined' || !window.CSS || typeof window.CSS.supports !== 'function') {
            return {
                patchCqi: true,
                patchBackdrop: true,
                patchColorMix: true,
                patchPopoverPseudo: true,
            };
        }
        let supportsCqi = false;
        let supportsBackdrop = false;
        let supportsWebkitBackdrop = false;
        let supportsColorMix = false;
        try { supportsCqi = Boolean(window.CSS.supports('width', '1cqi')); } catch { supportsCqi = false; }
        try { supportsBackdrop = Boolean(window.CSS.supports('backdrop-filter', 'blur(2px)')); } catch { supportsBackdrop = false; }
        try { supportsWebkitBackdrop = Boolean(window.CSS.supports('-webkit-backdrop-filter', 'blur(2px)')); } catch { supportsWebkitBackdrop = false; }
        try { supportsColorMix = Boolean(window.CSS.supports('color', 'color-mix(in srgb, red 50%, blue)')); } catch { supportsColorMix = false; }
        const needsPopover = typeof HTMLElement !== 'undefined' && typeof HTMLElement.prototype.showPopover !== 'function';
        return {
            patchCqi: !supportsCqi,
            patchBackdrop: !supportsBackdrop && supportsWebkitBackdrop,
            patchColorMix: !supportsColorMix,
            patchPopoverPseudo: needsPopover,
        };
    }

    const cssCaps = detectCssCapabilities();

    function normalizeCssForSafari15(cssText, overrideOpts) {
        if (typeof cssText !== 'string' || !cssText) return cssText;
        const caps = overrideOpts || cssCaps;
        let out = cssText;

        if (caps.patchCqi && (out.indexOf('cq') !== -1 || out.indexOf('CQ') !== -1) && /cq(?:i|w|h|b|min|max)\b/i.test(out)) {
            out = out
                .replace(/(-?(?:\d+\.?\d*|\.\d+))cq(?:i|w)\b/gi, '$1vw')
                .replace(/(-?(?:\d+\.?\d*|\.\d+))cq(?:h|b)\b/gi, '$1vh')
                .replace(/(-?(?:\d+\.?\d*|\.\d+))cqmin\b/gi, '$1vmin')
                .replace(/(-?(?:\d+\.?\d*|\.\d+))cqmax\b/gi, '$1vmax');
        }

        if (caps.patchBackdrop && (out.indexOf('backdrop-filter') !== -1 || out.indexOf('BACKDROP-FILTER') !== -1) && /backdrop-filter\s*:/i.test(out)) {
            out = out.replace(/(^|[;{\s])backdrop-filter(\s*:\s*[^;{}]+)/gi, (full, lead, rest, offset, str) => {
                const blockStart = str.lastIndexOf('{', offset);
                const blockEnd = str.indexOf('}', offset);
                const blockSlice = str.slice(blockStart === -1 ? 0 : blockStart, blockEnd === -1 ? str.length : blockEnd);
                if (/-webkit-backdrop-filter\s*:/i.test(blockSlice)) {
                    return full;
                }
                return lead + '-webkit-backdrop-filter' + rest + ';backdrop-filter' + rest;
            });
        }

        if (caps.patchColorMix && (out.indexOf('color-mix') !== -1 || out.indexOf('COLOR-MIX') !== -1) && /color-mix\s*\(/i.test(out)) {
            out = replaceAllColorMix(out);
        }

        if (caps.patchPopoverPseudo && out.includes(':popover-open')) {
            out = out.replace(/:popover-open\b/g, '[data-tt-popover-open]');
        }

        return out;
    }

    // Export utilities for unit testing in Node.js as well as cross-realm runtime use.
    globalObj.__TT_TRANSPILE_SAFARI15__ = transpileForSafari15;
    globalObj.__TT_TRANSPILE_DYNAMIC_CODE__ = transpileDynamicCode;
    globalObj.__TT_INSTALL_LOOKBEHIND_REGEXP__ = installSameRealmLookbehindRegExp;
    globalObj.__TT_INFLATE_BYTES__ = inflateBytes;
    globalObj.__TT_NORMALIZE_CSS_SAFARI15__ = normalizeCssForSafari15;

    if (typeof window === 'undefined' || typeof document === 'undefined') {
        return;
    }

    // 1. Install upgraded same-realm LookbehindRegExp on this window.
    installSameRealmLookbehindRegExp(window);

    const origParent = window.parent;
    const hasDistinctParent = Boolean(origParent && origParent !== window);
    const sharedHost = hasDistinctParent ? origParent : window;

    // 2. Storage detection & fallback (safe when window === window.parent!)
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
                    cur.getItem('__tt_storage_probe__');
                }
                return { value: cur, broken: false };
            }
        } catch {
            // Broken in this realm.
        }
        if (hasDistinctParent) {
            try {
                if (origParent[name]) {
                    const pVal = origParent[name];
                    if (name === 'indexedDB' ? typeof pVal.open === 'function' : typeof pVal.getItem === 'function') {
                        return { value: pVal, broken: true };
                    }
                }
            } catch {
                // Fall through to memory storage.
            }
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
    // Test regex LITERAL parsing BEFORE wrapping window.Function.
    const needsLookbehindPatch = (() => {
        try {
            new Function('/(?<=a)(?<!b)/');
            return false;
        } catch {
            return true;
        }
    })();

    // 3. Dynamic eval & Function / AsyncFunction / GeneratorFunction / AsyncGeneratorFunction interception
    if (needsLookbehindPatch || needsStoragePatch) {
        const origEval = window.eval;
        try {
            Object.defineProperty(window, '__TT_NATIVE_EVAL__', {
                value: origEval,
                writable: true,
                configurable: true,
                enumerable: false,
            });
            Object.defineProperty(window, 'eval', {
                value: function eval(code) {
                    if (typeof code !== 'string') return origEval(code);
                    return origEval(transpileDynamicCode(code, needsStoragePatch));
                },
                writable: true,
                configurable: true,
                enumerable: false,
            });
        } catch { /* ignore */ }

        function transformDynamicFunctionArgs(argArray) {
            const count = argArray.length;
            if (count === 0) return argArray;
            const args = new Array(count);
            for (let k = 0; k < count; k++) {
                args[k] = String(argArray[k]);
            }
            for (let k = 0; k < count - 1; k++) {
                const p = args[k];
                if (p.includes('(?<=') || p.includes('(?<!')
                    || (p.includes('/') && /\/[dgimsuy]*v\b/.test(p))
                    || (needsStoragePatch && (p.includes('localStorage') || p.includes('sessionStorage') || p.includes('indexedDB')))
                    || p.includes('import')) {
                    const wrapped = 'function(' + p + '){}';
                    const transpiled = transpileDynamicCode(wrapped, needsStoragePatch);
                    if (transpiled.startsWith('function(') && transpiled.endsWith('){}')) {
                        args[k] = transpiled.slice('function('.length, transpiled.length - '){}'.length);
                    }
                }
            }
            args[count - 1] = transpileDynamicCode(args[count - 1], needsStoragePatch);
            return args;
        }

        function wrapFunctionCtor(OrigCtor, isMainFunction) {
            if (typeof OrigCtor !== 'function') return null;
            const proxy = new Proxy(OrigCtor, {
                apply(target, thisArg, argArray) {
                    return Reflect.apply(target, thisArg, transformDynamicFunctionArgs(argArray));
                },
                construct(target, argArray, newTarget) {
                    return Reflect.construct(
                        target,
                        transformDynamicFunctionArgs(argArray),
                        newTarget === proxy ? target : newTarget,
                    );
                },
            });
            try {
                if (OrigCtor.prototype) {
                    Object.defineProperty(OrigCtor.prototype, 'constructor', {
                        value: proxy,
                        writable: true,
                        configurable: true,
                        enumerable: false,
                    });
                }
            } catch { /* ignore */ }
            if (isMainFunction) {
                try {
                    Object.defineProperty(window, '__TT_NATIVE_FUNCTION__', {
                        value: OrigCtor,
                        writable: true,
                        configurable: true,
                        enumerable: false,
                    });
                    Object.defineProperty(window, 'Function', {
                        value: proxy,
                        writable: true,
                        configurable: true,
                        enumerable: false,
                    });
                } catch { /* ignore */ }
            }
            return proxy;
        }

        wrapFunctionCtor(window.Function, true);
        try { wrapFunctionCtor(Object.getPrototypeOf(async function () {}).constructor, false); } catch { /* ignore */ }
        try { wrapFunctionCtor(Object.getPrototypeOf(function* () {}).constructor, false); } catch { /* ignore */ }
        try { wrapFunctionCtor(Object.getPrototypeOf(async function* () {}).constructor, false); } catch { /* ignore */ }
    }

    // 4a. crypto.randomUUID polyfill
    try {
        if (window.crypto && typeof window.crypto.randomUUID !== 'function' && typeof window.crypto.getRandomValues === 'function') {
            Object.defineProperty(window.crypto, 'randomUUID', {
                value: function randomUUID() {
                    const b = new Uint8Array(16);
                    window.crypto.getRandomValues(b);
                    b[6] = (b[6] & 0x0f) | 0x40;
                    b[8] = (b[8] & 0x3f) | 0x80;
                    let h = '';
                    for (let k = 0; k < 16; k++) {
                        h += (b[k] < 16 ? '0' : '') + b[k].toString(16);
                    }
                    return h.slice(0, 8) + '-' + h.slice(8, 12) + '-' + h.slice(12, 16) + '-' + h.slice(16, 20) + '-' + h.slice(20);
                },
                writable: true,
                configurable: true,
            });
        }
    } catch { /* ignore */ }

    // 4b. DecompressionStream polyfill ('gzip', 'deflate', 'deflate-raw')
    const needsDecompressionPolyfill = typeof window.DecompressionStream !== 'function';
    if (needsDecompressionPolyfill && typeof window.TransformStream === 'function') {
        const VALID_DECOMPRESS_FORMATS = new Set(['gzip', 'deflate', 'deflate-raw']);
        class DecompressionStreamPolyfill {
            constructor(format) {
                const fmt = String(format);
                if (!VALID_DECOMPRESS_FORMATS.has(fmt)) {
                    throw new TypeError(`Unsupported compression format: '${fmt}'`);
                }
                const chunks = [];
                let totalLen = 0;
                const ts = new window.TransformStream({
                    transform(chunk) {
                        let view;
                        if (chunk instanceof Uint8Array) {
                            view = chunk;
                        } else if (chunk instanceof ArrayBuffer) {
                            view = new Uint8Array(chunk);
                        } else if (ArrayBuffer.isView(chunk)) {
                            view = new Uint8Array(chunk.buffer, chunk.byteOffset, chunk.byteLength);
                        } else {
                            throw new TypeError('DecompressionStream chunk must be a BufferSource');
                        }
                        chunks.push(view);
                        totalLen += view.byteLength;
                    },
                    flush(controller) {
                        const combined = new Uint8Array(totalLen);
                        let offset = 0;
                        for (let k = 0; k < chunks.length; k++) {
                            combined.set(chunks[k], offset);
                            offset += chunks[k].byteLength;
                        }
                        const out = inflateBytes(combined, fmt);
                        if (out.byteLength > 0) {
                            controller.enqueue(out);
                        }
                    },
                });
                this.readable = ts.readable;
                this.writable = ts.writable;
            }
        }
        try {
            Object.defineProperty(window, 'DecompressionStream', {
                value: DecompressionStreamPolyfill,
                writable: true,
                configurable: true,
            });
        } catch {
            window.DecompressionStream = DecompressionStreamPolyfill;
        }
    }

    // 4c. Popover API polyfill (showPopover / hidePopover / togglePopover / :popover-open / light-dismiss)
    const POPOVER_DEFAULT_CSS = '[popover]:not([data-tt-popover-open]){display:none!important}[popover][data-tt-popover-open]{z-index:2147483647}';
    const needsPopoverPolyfill = typeof HTMLElement !== 'undefined' && typeof HTMLElement.prototype.showPopover !== 'function';
    if (needsPopoverPolyfill) {
        const injectPopoverStyle = () => {
            try {
                if (typeof document.getElementById === 'function' && document.getElementById('__tt_ios15_popover_css__')) return;
                const container = document.head || document.documentElement;
                if (!container || typeof document.createElement !== 'function') return;
                const style = document.createElement('style');
                style.id = '__tt_ios15_popover_css__';
                style.textContent = POPOVER_DEFAULT_CSS;
                container.appendChild(style);
            } catch { /* ignore */ }
        };
        if (document.head || document.documentElement) {
            injectPopoverStyle();
        } else if (typeof document.addEventListener === 'function') {
            document.addEventListener('DOMContentLoaded', injectPopoverStyle, { once: true });
        }

        const rewritePopoverSelector = (sel) => {
            if (typeof sel === 'string' && sel.length >= 13 && sel.indexOf(':popover-open') !== -1) {
                return sel.replace(/:popover-open\b/g, '[data-tt-popover-open]');
            }
            return sel;
        };

        const patchSelectorMethod = (proto, methodName) => {
            if (!proto || typeof proto[methodName] !== 'function') return;
            const orig = proto[methodName];
            proto[methodName] = function (selector) {
                return orig.call(this, rewritePopoverSelector(selector));
            };
        };

        if (typeof Element !== 'undefined' && Element.prototype) {
            patchSelectorMethod(Element.prototype, 'matches');
            patchSelectorMethod(Element.prototype, 'closest');
            patchSelectorMethod(Element.prototype, 'querySelector');
            patchSelectorMethod(Element.prototype, 'querySelectorAll');
        }
        if (typeof Document !== 'undefined' && Document.prototype) {
            patchSelectorMethod(Document.prototype, 'querySelector');
            patchSelectorMethod(Document.prototype, 'querySelectorAll');
        } else if (document) {
            patchSelectorMethod(document, 'querySelector');
            patchSelectorMethod(document, 'querySelectorAll');
        }
        if (typeof DocumentFragment !== 'undefined' && DocumentFragment.prototype) {
            patchSelectorMethod(DocumentFragment.prototype, 'querySelector');
            patchSelectorMethod(DocumentFragment.prototype, 'querySelectorAll');
        }

        const openAutoPopovers = [];

        function getPopoverType(el) {
            if (!el || typeof el.hasAttribute !== 'function' || !el.hasAttribute('popover')) return null;
            const v = String(el.getAttribute('popover') || '').toLowerCase();
            return (v === '' || v === 'auto') ? 'auto' : 'manual';
        }

        function dispatchPopoverEvent(el, type, oldState, newState, cancelable) {
            let ev;
            try {
                ev = new Event(type, { bubbles: false, cancelable: Boolean(cancelable) });
            } catch {
                ev = {
                    type,
                    cancelable: Boolean(cancelable),
                    defaultPrevented: false,
                    preventDefault() { this.defaultPrevented = true; },
                };
            }
            try {
                Object.defineProperty(ev, 'oldState', { value: oldState, enumerable: true, configurable: true });
                Object.defineProperty(ev, 'newState', { value: newState, enumerable: true, configurable: true });
            } catch {
                ev.oldState = oldState;
                ev.newState = newState;
            }
            if (typeof el.dispatchEvent === 'function') {
                el.dispatchEvent(ev);
            }
            return ev;
        }

        function assertPopoverElement(el) {
            if (!el || typeof el.hasAttribute !== 'function' || !el.hasAttribute('popover')) {
                if (typeof DOMException === 'function') {
                    throw new DOMException('Not supported on elements that are not popovers.', 'NotSupportedError');
                }
                throw new Error('NotSupportedError: Element does not have a popover attribute');
            }
        }

        function removeOpenAutoPopover(el) {
            const idx = openAutoPopovers.indexOf(el);
            if (idx !== -1) openAutoPopovers.splice(idx, 1);
        }

        HTMLElement.prototype.showPopover = function showPopover() {
            assertPopoverElement(this);
            if (this.hasAttribute('data-tt-popover-open')) return;
            const beforeEv = dispatchPopoverEvent(this, 'beforetoggle', 'closed', 'open', true);
            if (beforeEv && beforeEv.defaultPrevented) return;
            const pType = getPopoverType(this);
            if (pType === 'auto') {
                // Light-dismiss other open auto popovers that do not contain this element.
                const snapshot = openAutoPopovers.slice();
                for (let k = snapshot.length - 1; k >= 0; k--) {
                    const other = snapshot[k];
                    if (other === this) continue;
                    const isAncestor = typeof other.contains === 'function' && other.contains(this);
                    if (!isAncestor && other.hasAttribute && other.hasAttribute('data-tt-popover-open')) {
                        other.hidePopover();
                    }
                }
                removeOpenAutoPopover(this);
                openAutoPopovers.push(this);
            }
            this.setAttribute('data-tt-popover-open', '');
            dispatchPopoverEvent(this, 'toggle', 'closed', 'open', false);
        };

        HTMLElement.prototype.hidePopover = function hidePopover() {
            assertPopoverElement(this);
            if (!this.hasAttribute('data-tt-popover-open')) return;
            const beforeEv = dispatchPopoverEvent(this, 'beforetoggle', 'open', 'closed', true);
            if (beforeEv && beforeEv.defaultPrevented) return;
            this.removeAttribute('data-tt-popover-open');
            removeOpenAutoPopover(this);
            dispatchPopoverEvent(this, 'toggle', 'open', 'closed', false);
        };

        HTMLElement.prototype.togglePopover = function togglePopover(force) {
            assertPopoverElement(this);
            const isOpen = this.hasAttribute('data-tt-popover-open');
            const shouldOpen = force === undefined ? !isOpen : Boolean(force);
            if (shouldOpen) {
                if (!isOpen) this.showPopover();
            } else if (isOpen) {
                this.hidePopover();
            }
            return this.hasAttribute('data-tt-popover-open');
        };

        // Auto light-dismiss on outside click or Escape key
        try {
            if (typeof document.addEventListener === 'function') {
                document.addEventListener('pointerdown', (e) => {
                    if (openAutoPopovers.length === 0) return;
                    const target = e && e.target;
                    const snapshot = openAutoPopovers.slice();
                    for (let k = snapshot.length - 1; k >= 0; k--) {
                        const pop = snapshot[k];
                        if (!pop || !pop.hasAttribute || !pop.hasAttribute('data-tt-popover-open')) {
                            removeOpenAutoPopover(pop);
                            continue;
                        }
                        if (target && (pop === target || (typeof pop.contains === 'function' && pop.contains(target)))) {
                            continue;
                        }
                        pop.hidePopover();
                    }
                }, true);
                document.addEventListener('keydown', (e) => {
                    if (!e || e.key !== 'Escape' || openAutoPopovers.length === 0) return;
                    const top = openAutoPopovers[openAutoPopovers.length - 1];
                    if (top && top.hasAttribute && top.hasAttribute('data-tt-popover-open')) {
                        top.hidePopover();
                    }
                }, true);
            }
        } catch { /* ignore */ }
    }

    // 5. CSS normalization hooks on ShadowRoot.innerHTML, Node.textContent, Element.innerHTML
    const needsCssPatch = cssCaps.patchCqi || cssCaps.patchBackdrop || cssCaps.patchColorMix || cssCaps.patchPopoverPseudo;

    function normalizeStyleBlocksInHtml(html) {
        if (typeof html !== 'string') return html;
        if (!/<style\b/i.test(html)) return html;
        return html.replace(/<script\b[^>]*>[\s\S]*?<\/script>|(<style\b[^>]*>)([\s\S]*?)(<\/style>)/gi, (full, open, css, close) => {
            if (!open) return full;
            return open + normalizeCssForSafari15(css) + close;
        });
    }

    if (needsCssPatch) {
        try {
            if (typeof ShadowRoot !== 'undefined' && ShadowRoot.prototype) {
                const srDesc = Object.getOwnPropertyDescriptor(ShadowRoot.prototype, 'innerHTML');
                if (srDesc && typeof srDesc.set === 'function') {
                    Object.defineProperty(ShadowRoot.prototype, 'innerHTML', {
                        get: srDesc.get,
                        set(val) {
                            let next = val;
                            if (typeof next === 'string') {
                                next = normalizeStyleBlocksInHtml(next);
                                if (needsPopoverPolyfill && /\bpopover\b/i.test(next) && !next.includes('data-tt-popover-open')) {
                                    next = `<style>${POPOVER_DEFAULT_CSS}</style>` + next;
                                }
                            }
                            return srDesc.set.call(this, next);
                        },
                        configurable: true,
                        enumerable: srDesc.enumerable,
                    });
                }
            }
        } catch { /* ignore */ }

        try {
            if (typeof Node !== 'undefined' && Node.prototype) {
                const tcDesc = Object.getOwnPropertyDescriptor(Node.prototype, 'textContent');
                if (tcDesc && typeof tcDesc.set === 'function') {
                    Object.defineProperty(Node.prototype, 'textContent', {
                        get: tcDesc.get,
                        set(val) {
                            if (this && this.nodeType === 1 && this.tagName === 'STYLE' && typeof val === 'string') {
                                val = normalizeCssForSafari15(val);
                            }
                            return tcDesc.set.call(this, val);
                        },
                        configurable: true,
                        enumerable: tcDesc.enumerable,
                    });
                }
            }
        } catch { /* ignore */ }

        try {
            if (typeof Element !== 'undefined' && Element.prototype) {
                const ihDesc = Object.getOwnPropertyDescriptor(Element.prototype, 'innerHTML');
                if (ihDesc && typeof ihDesc.set === 'function') {
                    Object.defineProperty(Element.prototype, 'innerHTML', {
                        get: ihDesc.get,
                        set(val) {
                            if (this && this.nodeType === 1 && this.tagName === 'STYLE' && typeof val === 'string') {
                                val = normalizeCssForSafari15(val);
                            }
                            return ihDesc.set.call(this, val);
                        },
                        configurable: true,
                        enumerable: ihDesc.enumerable,
                    });
                }
            }
        } catch { /* ignore */ }
    }

    // 6. HTMLIFrameElement.prototype.srcdoc & setAttribute('srcdoc', ...) hook
    function safeJsonStr(s) {
        return JSON.stringify(String(s || ''))
            .replace(/<\//g, '<\\/')
            .replace(/\u2028/g, '\\u2028')
            .replace(/\u2029/g, '\\u2029');
    }

    const SRCDOC_BASE_URL_EXPR = "(window.location.href==='about:srcdoc'?(window.parent&&window.parent.location&&window.parent.location.href!=='about:srcdoc'?window.parent.location.href:'tauri://localhost/'):window.location.href)";

    function transformSrcdocHtml(html) {
        if (typeof html !== 'string' || !html) return html;
        if (html.includes('__TT_IOS15_SRCDOC_BOOT__')) return html;

        let out = html;
        if (needsCssPatch) {
            out = normalizeStyleBlocksInHtml(out);
        }

        if ((needsLookbehindPatch || needsStoragePatch) && /<script\b/i.test(out)) {
            out = out.replace(/<script\b([^>]*)>([\s\S]*?)<\/script>/gi, (full, attrs, body) => {
                const typeMatch = attrs.match(/\btype\s*=\s*(?:"([^"]*)"|'([^']*)'|([^\s>]+))/i);
                const rawType = (typeMatch ? (typeMatch[1] ?? typeMatch[2] ?? typeMatch[3] ?? '') : '').trim().toLowerCase();
                const isModule = rawType === 'module';
                const isClassicJs = !rawType
                    || rawType === 'text/javascript'
                    || rawType === 'application/javascript'
                    || rawType === 'text/ecmascript'
                    || rawType === 'application/ecmascript';
                if (!isModule && !isClassicJs) return full;

                const srcMatch = attrs.match(/\bsrc\s*=\s*(?:"([^"]*)"|'([^']*)'|([^\s>]+))/i);
                const srcVal = srcMatch ? (srcMatch[1] ?? srcMatch[2] ?? srcMatch[3] ?? '').trim() : '';

                if (isModule) {
                    if (srcVal) {
                        return `<script>window.__TT_RUN_REMOTE_MODULE__&&window.__TT_RUN_REMOTE_MODULE__(${safeJsonStr(srcVal)},${SRCDOC_BASE_URL_EXPR});<\/script>`;
                    }
                    return `<script>window.__TT_RUN_USER_MODULE__&&window.__TT_RUN_USER_MODULE__(${safeJsonStr(body)},${SRCDOC_BASE_URL_EXPR});<\/script>`;
                }
                if (srcVal) return full;
                const needsClassicRewrite = (needsLookbehindPatch && (body.indexOf('(?<=') !== -1 || body.indexOf('(?<!') !== -1 || mightHaveRegexVFlag(body)))
                    || (needsStoragePatch && /\b(localStorage|sessionStorage|indexedDB)\b/.test(body))
                    || /\bimport\s*\(/.test(body);
                if (needsClassicRewrite) {
                    return `<script>window.__TT_RUN_USER_CLASSIC__&&window.__TT_RUN_USER_CLASSIC__(${safeJsonStr(body)},${SRCDOC_BASE_URL_EXPR});<\/script>`;
                }
                return full;
            });
        }

        const loaderSrc = window.__TT_IOS15_LOADER_SRC__
            || (hasDistinctParent && origParent.__TT_IOS15_LOADER_SRC__)
            || '';
        const loaderUrl = window.__TT_IOS15_LOADER_URL__
            || (hasDistinctParent && origParent.__TT_IOS15_LOADER_URL__)
            || '';

        const bootTag = '<script>window.__TT_IOS15_SRCDOC_BOOT__=true;<\/script>';
        const loaderTag = loaderSrc
            ? ('<script>\n' + String(loaderSrc).replace(/<\/script/gi, '<\\/script') + '\n<\/script>')
            : (loaderUrl ? `<script src="${loaderUrl}"><\/script>` : '');
        const injectSnippet = bootTag + loaderTag;

        if (/<head\b[^>]*>/i.test(out)) {
            out = out.replace(/<head\b[^>]*>/i, (m) => m + injectSnippet);
        } else if (/<html\b[^>]*>/i.test(out)) {
            out = out.replace(/<html\b[^>]*>/i, (m) => m + injectSnippet);
        } else if (/<!doctype\b[^>]*>/i.test(out)) {
            out = out.replace(/<!doctype\b[^>]*>/i, (m) => m + injectSnippet);
        } else {
            out = injectSnippet + out;
        }
        return out;
    }

    globalObj.__TT_TRANSFORM_SRCDOC_HTML__ = transformSrcdocHtml;

    if (needsLookbehindPatch || needsStoragePatch || needsCssPatch || needsPopoverPolyfill || needsDecompressionPolyfill) {
        try {
            if (typeof HTMLIFrameElement !== 'undefined' && HTMLIFrameElement.prototype) {
                const srcdocDesc = Object.getOwnPropertyDescriptor(HTMLIFrameElement.prototype, 'srcdoc');
                if (srcdocDesc && typeof srcdocDesc.set === 'function') {
                    Object.defineProperty(HTMLIFrameElement.prototype, 'srcdoc', {
                        get: srcdocDesc.get,
                        set(val) {
                            return srcdocDesc.set.call(this, transformSrcdocHtml(val));
                        },
                        configurable: true,
                        enumerable: srcdocDesc.enumerable,
                    });
                }
            }
        } catch { /* ignore */ }

        try {
            if (typeof Element !== 'undefined' && Element.prototype && typeof Element.prototype.setAttribute === 'function') {
                const origSetAttribute = Element.prototype.setAttribute;
                Element.prototype.setAttribute = function setAttribute(name, value) {
                    if (typeof HTMLIFrameElement !== 'undefined'
                        && this instanceof HTMLIFrameElement
                        && String(name).toLowerCase() === 'srcdoc') {
                        return origSetAttribute.call(this, name, transformSrcdocHtml(value));
                    }
                    return origSetAttribute.call(this, name, value);
                };
            }
        } catch { /* ignore */ }
    }

    // 7. Remote module / classic script loader (safe when window === window.parent!)
    const origOwnFetch = typeof window.fetch === 'function' ? window.fetch.bind(window) : null;
    const rawFetchFn = (input, init) => {
        if (hasDistinctParent && typeof origParent.fetch === 'function') {
            return origParent.fetch(input, init);
        }
        return origOwnFetch ? origOwnFetch(input, init) : window.fetch(input, init);
    };

    const MAX_CONCURRENT_FETCHES = 6;
    const fetchState = (sharedHost && (sharedHost.__TT_FETCH_QUEUE__ || (sharedHost.__TT_FETCH_QUEUE__ = { active: 0, queue: [] })))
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
            if (sharedHost && sharedHost.__TT_DIAG_LOG__ && typeof sharedHost.__TT_DIAG_LOG__.push === 'function') {
                sharedHost.__TT_DIAG_LOG__.push('INFO', msg);
            }
        } catch { /* ignore */ }
    }

    const textCache = (sharedHost && (sharedHost.__TT_REMOTE_SCRIPT_CACHE__ || (sharedHost.__TT_REMOTE_SCRIPT_CACHE__ = new Map())))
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

    const moduleUrlCache = new Map();
    const createdBlobUrls = [];

    function makeModuleBlobUrl(source) {
        const url = URL.createObjectURL(new Blob([source], { type: 'application/javascript' }));
        createdBlobUrls.push(url);
        return url;
    }

    if (hasDistinctParent && typeof window.addEventListener === 'function') {
        window.addEventListener('pagehide', () => {
            moduleUrlCache.clear();
            while (createdBlobUrls.length > 0) {
                const u = createdBlobUrls.pop();
                try { URL.revokeObjectURL(u); } catch { /* ignore */ }
            }
        }, { once: true });
    }

    function makeModuleDataUrl(source) {
        const bytes = new TextEncoder().encode(source);
        let bin = '';
        for (let i = 0; i < bytes.length; i += 0x8000) {
            bin += String.fromCharCode.apply(null, bytes.subarray(i, i + 0x8000));
        }
        return 'data:text/javascript;base64,' + btoa(bin);
    }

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
                if (sharedHost && !sharedHost.__TT_IOS15_MOD_PROBED__) {
                    sharedHost.__TT_IOS15_MOD_PROBED__ = true;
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

    async function compileRemoteModule(url, ancestors) {
        const chain = ancestors || new Set();
        if (chain.has(url)) {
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
            targetUrl = new URL(rawSpec, fromUrl || getEffectiveBaseUrl()).href;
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
                compileModuleSource(code, baseUrl || getEffectiveBaseUrl(), new Set()),
                whenDomParsed(),
            ]);
            await import(compiledUrl);
        } catch (err) {
            reportLoaderError('TT-IOS15-MODULE ' + getIframeTag(), err);
        }
    };

    window.__TT_RUN_REMOTE_MODULE__ = async function runRemoteModule(url, baseUrl) {
        try {
            const targetUrl = new URL(String(url || ''), baseUrl || getEffectiveBaseUrl()).href;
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
                baseUrl: baseUrl || getEffectiveBaseUrl(),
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

    // 8. Intercept dynamically appended remote <script src="https://..."> AND <style> text-node insertion.
    if (needsStoragePatch || needsLookbehindPatch || needsCssPatch) {
        const origAppendChild = Node.prototype.appendChild;
        const origInsertBefore = Node.prototype.insertBefore;
        const origAppend = Element.prototype.append;
        const origPrepend = Element.prototype.prepend;

        function maybeNormalizeStyleTextChild(parentNode, child) {
            if (needsCssPatch
                && parentNode && parentNode.nodeType === 1 && parentNode.tagName === 'STYLE'
                && child && child.nodeType === 3 && typeof child.nodeValue === 'string') {
                child.nodeValue = normalizeCssForSafari15(child.nodeValue);
            }
        }

        function interceptRemoteScript(node, insertFn) {
            if (!(needsStoragePatch || needsLookbehindPatch) || !node || node.tagName !== 'SCRIPT') {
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

        if (typeof origAppendChild === 'function') {
            Node.prototype.appendChild = function (child) {
                maybeNormalizeStyleTextChild(this, child);
                return interceptRemoteScript(child, (n) => origAppendChild.call(this, n));
            };
        }
        if (typeof origInsertBefore === 'function') {
            Node.prototype.insertBefore = function (newNode, refNode) {
                maybeNormalizeStyleTextChild(this, newNode);
                return interceptRemoteScript(newNode, (n) => origInsertBefore.call(this, n, refNode));
            };
        }
        if (typeof origAppend === 'function') {
            Element.prototype.append = function () {
                const parent = this;
                for (let i = 0; i < arguments.length; i++) {
                    const item = arguments[i];
                    maybeNormalizeStyleTextChild(parent, item);
                    if ((needsStoragePatch || needsLookbehindPatch)
                        && item && item.tagName === 'SCRIPT' && item.getAttribute && /^https?:\/\//i.test(item.getAttribute('src') || '')) {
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
                    maybeNormalizeStyleTextChild(parent, item);
                    if ((needsStoragePatch || needsLookbehindPatch)
                        && item && item.tagName === 'SCRIPT' && item.getAttribute && /^https?:\/\//i.test(item.getAttribute('src') || '')) {
                        interceptRemoteScript(item, (n) => origInsertBefore.call(parent, n, parent.firstChild));
                    } else {
                        origPrepend.call(parent, item);
                    }
                }
            };
        }
    }
})(typeof globalThis !== 'undefined' ? globalThis : window);
