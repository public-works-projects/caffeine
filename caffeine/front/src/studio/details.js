import {button, node} from "./elements.js";

export function caseStatus(goal, previous, canReveal, search, pending) {
    const el = id => document.getElementById(id);
    el("case-status").hidden = !previous;
    el("case-badge").textContent = goal ? (goal.checked ? "Checked locally" : "Open in source") : pending;
    el("case-badge").dataset.state = goal ? (goal.checked ? "checked" : "open") : "pending";
    el("case-summary").textContent = previous ? previous.theorem + " · " + previous.name : "";
    el("reveal").disabled = !canReveal;
    el("solver-status").textContent = search || goal?.solver || (goal?.checked ? "Closed locally without a solver run"
        : goal ? "Z3 has not run for this case" : "No solver result for the current source");
    const dependencies = goal?.dependencies ?? [];
    el("dependencies").hidden = dependencies.length === 0;
    el("dependencies").textContent = dependencies.length
        ? "Preview assumes proposed edits to " + dependencies.join(", ") : "";
    const notes = goal?.notes ?? [];
    const panel = el("case-notes");
    panel.hidden = notes.length === 0;
    const key = JSON.stringify(notes);
    if (panel.dataset.notes !== key) {
        panel.dataset.notes = key;
        el("notes-list").replaceChildren(...notes.map(note => node("li", note)));
        panel.open = notes.length !== 0 && !goal?.solver;
    }
}

export function inspectPayload(goal, stage, index, view) {
    switch (stage) {
        case "input": return {text: goal.input || "", notice: goal.diagnostic};
        case "steps": return {text: goal.steps?.[index] || "", notice: "Definition unfolding " + (index + 1)};
        case "snapshots": {
            const snapshot = goal.snapshots?.[index];
            return {
                text: snapshot?.[view] || "",
                snapshot: !!snapshot,
                changes: snapshot?.changes,
                error: snapshot?.[view + "_error"] || snapshot?.error,
            };
        }
        case "query": return {text: goal.query || "", snapshot: true};
        default: return {};
    }
}

function list(items, format = "code") {
    const result = node("ul", undefined, "detail-list");
    for (const item of items) {
        const row = node("li");
        row.append(node(format === "code" ? "pre" : "p", item, format));
        result.append(row);
    }
    return result;
}

function detailBlock(title, items, format) {
    const result = node("section", undefined, "detail-block");
    result.append(node("h3", title), list(items, format));
    return result;
}

function codeContents(parent, payload, open) {
    if (payload.notice) parent.append(node("p", payload.notice, "notice" + (open ? " open" : "")));
    if (!payload.text) return;
    if (payload.snapshot && !payload.error) {
        const lines = payload.text.split("\n");
        const match = lines.findIndex(line => line.startsWith("theorem"));
        if (match > 0) {
            const declarations = node("details");
            declarations.append(node("summary", "Declarations"), node("pre", lines.slice(0, match).join("\n").trimEnd(), "code"));
            parent.append(declarations, node("pre", lines.slice(match).join("\n"), "code"));
            return;
        }
    }
    parent.append(node("pre", payload.text, "code"));
}

function effectCards(title, effects) {
    const section = node("section", undefined, "detail-block");
    section.append(node("h3", title));
    for (const [index, entry] of effects.entries()) {
        const [line, ...facts] = entry.split("\n");
        if (!facts.length) {
            section.append(node("pre", line, "code proof-line"));
            continue;
        }
        const details = node("details", undefined, "proof-effect");
        details.open = index === 0;
        details.append(node("summary", line, "code"), node("pre", facts.join("\n"), "code"));
        section.append(details);
    }
    return section;
}

function proofContents(content, goal) {
    if (goal.effects?.length) {
        content.append(effectCards("Effects of current use lines", goal.effects));
    } else if (!goal.lines?.length) {
        content.append(node("p", "This proof has no explicit use lines.", "empty"));
    }
    if (goal.lines?.length) {
        const meanings = new Map((goal.preview_effects ?? []).map(effect => [effect.split("\n", 1)[0], effect]));
        const proposed = goal.lines.map(line => meanings.get(line) ?? line);
        content.append(effectCards("Proposed source lines", proposed));
    }
    if (goal.aliases?.length) content.append(detailBlock("Binder and witness names in this run", goal.aliases));
    if (goal.omitted?.length) {
        const omitted = node("details", undefined, "omitted");
        omitted.append(node("summary", "Premises outside automatic ground checking"), list(goal.omitted));
        omitted.open = !goal.effects?.length && !goal.lines?.length;
        content.append(omitted);
    }
}

function warningsFor(goal) {
    const details = node("details", undefined, "solver-warnings");
    const count = goal.warnings.length;
    details.append(node("summary", count + (count === 1 ? " query limitation" : " query limitations")));
    details.append(list(goal.warnings, "notice-text"));
    return details;
}

function rawQuery(text, observed, copy) {
    const raw = node("details", undefined, "raw-query");
    raw.append(node("summary", observed ? "Raw SMT-LIB sent to Z3" : "Prepared SMT-LIB"));
    raw.append(button("Copy SMT-LIB", () => copy(text)), node("pre", text, "code"));
    return raw;
}

export function stageContents(goal, stage, payload, copy) {
    const content = node("div", undefined, "stage-content");
    if (["query", "snapshots", "events"].includes(stage) && goal.warnings?.length) content.append(warningsFor(goal));
    if (stage === "proof") {
        proofContents(content, goal);
    } else if (stage === "events") {
        if (goal.aliases?.length) content.append(detailBlock("Binder and witness names in this run", goal.aliases));
        if (goal.observations?.length) content.append(detailBlock("Solver observations", goal.observations));
        else content.append(node("p", emptyMessage(goal, stage), "empty"));
    } else {
        if (payload.error) content.append(node("p", payload.error, "notice open"));
        else if (payload.text || payload.notice) codeContents(content, payload, stage === "input" && !goal.checked);
        else content.append(node("p", emptyMessage(goal, stage), "empty"));
        if (payload.changes?.length) {
            const report = node("details", undefined, "snapshot-changes");
            report.append(node("summary", "Observed changes (" + payload.changes.length + ")"), list(payload.changes));
            content.prepend(report);
        }
        if (stage === "query") {
            if (goal.aliases?.length) content.append(detailBlock("Binder and witness names in this run", goal.aliases));
            if (goal.smt) content.append(rawQuery(goal.smt, !!goal.solver, copy));
        }
    }
    return content;
}

function emptyMessage(goal, stage) {
    if (stage === "steps") return "There are no definition unfoldings for this case.";
    if (stage === "input") return "No goal was reported.";
    if (stage === "query") return "No Caffeine query is available for this case.";
    if (goal.solver) return "The solver recorded nothing for this view.";
    if (goal.checked) return "This case closed locally without a solver run.";
    return "Z3 has not run for this case. Use Suggest use lines to search open cases.";
}
