const limit = 8;

function push(stack, state) {
    stack.push(state);
    if (stack.length > limit) stack.shift();
}

export function documentHistory(input, snapshot, restore, changed) {
    const undo = [], redo = [];
    let pending, typing;
    let last = snapshot();

    function remember(prior, group) {
        if (!group) push(undo, prior);
        redo.length = 0;
    }

    function travel(from, to) {
        const target = from.pop();
        if (!target) return;
        push(to, snapshot());
        restore(target);
        last = snapshot();
        pending = typing = undefined;
        changed();
    }

    input.addEventListener("beforeinput", event => {
        if (event.inputType === "historyUndo" || event.inputType === "historyRedo") {
            event.preventDefault();
            if (event.inputType === "historyUndo") travel(undo, redo);
            else travel(redo, undo);
        } else {
            pending = snapshot();
        }
    });
    input.addEventListener("input", event => {
        const prior = pending ?? last;
        pending = undefined;
        const now = performance.now();
        const group = ["insertText", "deleteContentBackward", "insertCompositionText"].includes(event.inputType)
            && typing?.type === event.inputType
            && now - typing.time < 800
            && prior.from === typing.position && prior.to === prior.from;
        remember(prior, group);
        last = snapshot();
        typing = {type: event.inputType, time: now, position: last.from};
        changed(true);
    });
    // A programmatic edit may leave the browser with no native undo entry.
    input.addEventListener("keydown", event => {
        if (!(event.ctrlKey || event.metaKey) || event.altKey) return;
        const key = event.key.toLowerCase();
        if (key !== "z" && key !== "y") return;
        event.preventDefault();
        if (key === "y" || event.shiftKey) travel(redo, undo);
        else travel(undo, redo);
    });

    return {
        canUndo() { return undo.length !== 0; },
        undo() { travel(undo, redo); },
        replace(state) {
            remember(snapshot(), false);
            restore(state);
            last = snapshot();
            pending = typing = undefined;
        },
        reset() { last = snapshot(); },
    };
}
