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

export function installEditor(input, highlight, gutter, caret) {
    function scroll() {
        highlight.scrollTop = gutter.scrollTop = input.scrollTop;
        highlight.scrollLeft = input.scrollLeft;
    }
    function position() {
        const prefix = input.value.slice(0, input.selectionStart);
        const line = prefix.split("\n").length;
        const column = Array.from(prefix.slice(prefix.lastIndexOf("\n") + 1)).length + 1;
        caret.textContent = "Ln " + line + ", Col " + column;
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
    input.addEventListener("select", position);
    input.addEventListener("keyup", position);
    input.addEventListener("click", position);
    return {
        paint,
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
            input.focus();
            input.setSelectionRange(state.from, state.to);
            input.scrollTop = state.top;
            input.scrollLeft = state.left;
            paint();
        },
    };
}
