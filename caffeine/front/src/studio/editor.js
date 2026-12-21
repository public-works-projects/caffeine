const keywords = new Set(("constant sort function predicate data def theorem rule trigger show " +
    "use with close induction forall exists implies if then else unless and or not true false").split(" "));

function span(kind, text) {
    const element = document.createElement("span");
    element.className = "token-" + kind;
    element.textContent = text;
    return element;
}

function tokens(source) {
    const output = document.createDocumentFragment();
    const scanner = /\/\/[^\r\n]*|[_\p{L}][_\p{L}\p{N}]*|\d+/gu;
    let previous = 0;
    for (const match of source.matchAll(scanner)) {
        const token = match[0];
        const start = match.index;
        output.append(source.slice(previous, start));
        if (token.startsWith("//")) output.append(span("comment", token));
        else if (keywords.has(token)) output.append(span("keyword", token));
        else if (/^\d/.test(token)) output.append(span("number", token));
        else output.append(token);
        previous = start + token.length;
    }
    output.append(source.slice(previous), "\n");
    return output;
}

// Rust reports UTF-8 offsets. The textarea selects UTF-16 code units.
export function sourceRanges(source, cases) {
    const offsets = cases.flatMap(goal => [goal.source_range?.start, goal.source_range?.end]);
    const positions = new Map();
    let bytes = 0, index = 0;
    for (const offset of [...new Set(offsets)].filter(Number.isSafeInteger).sort((a, b) => a - b)) {
        while (bytes < offset && index < source.length) {
            const cp = source.codePointAt(index);
            bytes += cp < 128 ? 1 : cp < 2048 ? 2 : cp < 65536 ? 3 : 4;
            index += cp < 65536 ? 1 : 2;
        }
        if (bytes === offset) positions.set(offset, index);
    }
    return cases.map((_, i) => {
        const start = positions.get(offsets[2 * i]);
        const end = positions.get(offsets[2 * i + 1]);
        return start !== undefined && end >= start ? {start, end} : undefined;
    });
}

export function installEditor(input, highlight, gutter, caret, marker) {
    let active = null;
    let onCursor = () => {};
    function geometry() {
        const style = getComputedStyle(input);
        return {line: parseFloat(style.lineHeight), padding: parseFloat(style.paddingTop)};
    }
    function moveMarker() {
        if (!active) return;
        const {line, padding} = geometry();
        marker.style.top = padding + line * active.first - input.scrollTop + "px";
        marker.style.height = line * (active.last - active.first + 1) + "px";
    }
    function scroll() {
        highlight.scrollTop = gutter.scrollTop = input.scrollTop;
        highlight.scrollLeft = input.scrollLeft;
        moveMarker();
    }
    function position() {
        const prefix = input.value.slice(0, input.selectionStart);
        const line = prefix.split("\n").length;
        const column = Array.from(prefix.slice(prefix.lastIndexOf("\n") + 1)).length + 1;
        caret.textContent = "Ln " + line + ", Col " + column;
    }
    function cursorMoved() {
        position();
        if (document.activeElement === input) onCursor(input.selectionStart);
    }
    function lineAt(offset) {
        return input.value.slice(0, offset).split("\n").length - 1;
    }
    function paint() {
        // Plain text remains visible for unusually large drafts.
        const huge = input.value.length > 120000;
        input.classList.toggle("plain", huge);
        highlight.hidden = huge;
        if (!huge) highlight.replaceChildren(tokens(input.value));
        const lines = input.value.split("\n").length;
        gutter.textContent = Array.from({length: lines}, (_, i) => i + 1).join("\n");
        scroll();
        position();
    }
    input.addEventListener("scroll", scroll);
    input.addEventListener("select", cursorMoved);
    input.addEventListener("keyup", cursorMoved);
    input.addEventListener("click", cursorMoved);
    window.addEventListener("resize", moveMarker);
    return {
        paint,
        onCursor(callback) { onCursor = callback; },
        mark(range, reveal = false, focus = false) {
            marker.hidden = !range;
            active = range ? {first: lineAt(range.start), last: lineAt(range.end)} : null;
            if (!range) return;
            if (focus) input.focus({preventScroll: true});
            if (focus || reveal) {
                input.setSelectionRange(range.start, range.start);
                position();
            }
            if (reveal) {
                const {line} = geometry();
                input.scrollTop = Math.max(0, (active.first - 2) * line);
                input.scrollLeft = 0;
            }
            scroll();
        },
        snapshot() {
            return {
                text: input.value,
                from: input.selectionStart,
                to: input.selectionEnd,
                top: input.scrollTop,
                left: input.scrollLeft,
            };
        },
        restore(state) {
            input.value = state.text;
            input.focus({preventScroll: true});
            input.setSelectionRange(state.from, state.to);
            input.scrollTop = state.top;
            input.scrollLeft = state.left;
            paint();
        },
    };
}
