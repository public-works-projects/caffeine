import {node} from "./elements.js";

function commonPrefix(before, after) {
    let i = 0;
    while (i < before.length && i < after.length && before[i] === after[i]) i++;
    return i;
}

function changes(before, after) {
    const width = after.length + 1;
    const scores = new Uint32Array((before.length + 1) * width);
    for (let i = before.length - 1; i >= 0; i--) {
        for (let j = after.length - 1; j >= 0; j--) {
            const below = (i + 1) * width + j;
            scores[i * width + j] = before[i] === after[j]
                ? scores[below + 1] + 1
                : Math.max(scores[below], scores[i * width + j + 1]);
        }
    }
    const rows = [];
    let i = 0, j = 0;
    while (i < before.length || j < after.length) {
        if (i < before.length && j < after.length && before[i] === after[j]) {
            rows.push(["same", before[i]]);
            i++;
            j++;
        } else if (i === before.length || (j < after.length
            && scores[i * width + j + 1] >= scores[(i + 1) * width + j])) {
            rows.push(["added", after[j++]]);
        } else {
            rows.push(["removed", before[i++]]);
        }
    }
    return rows;
}

function diff(before, after) {
    const start = commonPrefix(before, after);
    const remaining = Math.min(before.length, after.length) - start;
    let end = 0;
    while (end < remaining && before.at(-1 - end) === after.at(-1 - end)) end++;
    before = before.slice(Math.max(0, start - 2), before.length - Math.max(0, end - 2));
    after = after.slice(Math.max(0, start - 2), after.length - Math.max(0, end - 2));
    if ((before.length + 1) * (after.length + 1) > 250000) return null;
    const rows = changes(before, after);
    const visible = new Set();
    rows.forEach(([kind], i) => {
        if (kind !== "same") {
            for (let j = Math.max(0, i - 2); j <= i + 2; j++) visible.add(j);
        }
    });
    const output = node("pre", undefined, "code");
    const prefixes = {same: "  ", added: "+ ", removed: "− "};
    let previous = -1;
    rows.forEach(([kind, line], i) => {
        if (!visible.has(i)) return;
        if (previous + 1 !== i) output.append(node("span", "  …\n"));
        output.append(node("span", prefixes[kind] + line + "\n", "diff-" + kind));
        previous = i;
    });
    return output;
}

export function proposalContents(output, source, proposal) {
    output.replaceChildren();
    for (const goal of proposal.cases) {
        if (!goal.lines?.length) continue;
        output.append(node("h3", goal.theorem + " · " + goal.name));
        if (goal.dependencies?.length) {
            output.append(node("p", "Assumes proposed edits to " + goal.dependencies.join(", "), "dependency-note"));
        }
        output.append(node("pre", goal.lines.join("\n"), "code proposal-code"));
        if (goal.preview_effects?.length) {
            const effects = node("details");
            effects.append(node("summary", "What these lines add"), node("pre", goal.preview_effects.join("\n\n"), "code"));
            output.append(effects);
        }
    }
    const sourceDiff = diff(source.split("\n"), proposal.text.split("\n"));
    if (sourceDiff) {
        output.append(node("h3", "Changes in context"), sourceDiff);
    } else {
        const details = node("details");
        details.append(node("summary", "Show complete proposed source"), node("pre", proposal.text, "code"));
        output.append(details);
    }
}
