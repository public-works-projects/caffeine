const stages = [["input", "Input"], ["steps", "Unfoldings"], ["snapshots", "Snapshots"],
    ["events", "Events"], ["smt", "SMT-LIB"]];
const solverStages = new Set(["snapshots", "events", "smt"]);
const eventLabels = {der: "Preprocessing · equality elimination", skolem: "Introduced witness"};

export function node(tag, text, cls) {
    const element = document.createElement(tag);
    if (text !== undefined) element.textContent = text;
    if (cls) element.className = cls;
    return element;
}

function button(text, action, disabled = false) {
    const result = node("button", text);
    result.type = "button";
    result.disabled = disabled;
    result.addEventListener("click", action);
    return result;
}

function labelCase(value) {
    return value.theorem + " · " + value.name;
}

function caseKey(value) {
    return labelCase(value);
}

function inspectPayload(goal, stage, index, view) {
    switch (stage) {
        case "input": return {text: goal.input || "", notice: goal.diagnostic};
        case "steps": return {text: goal.steps?.[index] || "", notice: "Definition unfolding " + (index + 1)};
        case "snapshots": {
            const snapshot = goal.snapshots?.[index];
            return {text: snapshot?.[view] || "", snapshot: !!snapshot, notice: snapshot?.name};
        }
        case "events": return {text: (goal.events || []).join("\n")};
        default: return {text: goal.smt || ""};
    }
}

function splitDeclarations(text) {
    const lines = text.split("\n");
    let end = 0;
    let count = 0;
    for (const line of lines) {
        if (/^(sort|constant|function|predicate|data|def)\s/.test(line)) count++;
        else if (line.trim()) break;
        end++;
    }
    return [count, lines.slice(0, end).join("\n").trimEnd(), lines.slice(end).join("\n")];
}

function codeContents(parent, payload, open) {
    if (payload.notice && payload.text) {
        parent.append(node("p", payload.notice, "notice" + (open ? " open" : "")));
    }
    if (!payload.text) return;
    if (payload.snapshot) {
        const [count, declarations, remainder] = splitDeclarations(payload.text);
        if (count) {
            const details = node("details");
            details.append(node("summary", count + (count === 1 ? " declaration" : " declarations")));
            details.append(node("pre", declarations, "code"));
            parent.append(details, node("pre", remainder, "code"));
            return;
        }
    }
    parent.append(node("pre", payload.text, "code"));
}

function eventContents(parent, events) {
    const list = node("ol", undefined, "event-list");
    for (const event of events) {
        const kind = event.split(/\s/, 1)[0];
        const row = node("li");
        if (Object.hasOwn(eventLabels, kind)) row.append(node("span", eventLabels[kind], "event-label"));
        row.append(node("pre", event, "code"));
        list.append(row);
    }
    parent.append(list);
}

function stageContents(goal, stage, payload) {
    const content = node("div", undefined, "stage-content");
    if (solverStages.has(stage) && goal.warnings?.length) {
        const details = node("details", undefined, "solver-warnings");
        const count = goal.warnings.length;
        details.append(node("summary", count + (count === 1 ? " Z3 query warning" : " Z3 query warnings")));
        const notes = node("ul");
        for (const warning of goal.warnings) notes.append(node("li", warning));
        details.append(notes);
        content.append(details);
    }
    if (!payload.text) {
        const reason = stage === "steps" ? "No definition unfoldings for this obligation."
            : stage === "input" ? (goal.diagnostic || "No input was reported.")
                : "No observation at this stage. Request a suggestion for an open obligation.";
        content.append(node("p", reason, "empty"));
    } else if (stage === "events") {
        eventContents(content, goal.events);
    } else {
        codeContents(content, payload, stage === "input" && !goal.checked);
    }
    return content;
}

function selector(items, value, label, onChange) {
    const select = node("select");
    select.setAttribute("aria-label", label);
    items.forEach((text, i) => {
        const option = node("option", text);
        option.value = i;
        select.append(option);
    });
    select.value = value;
    select.addEventListener("change", () => onChange(Number(select.value)));
    return select;
}

export class Inspection {
    constructor(tabs, panel, cases, copy) {
        this.tabs = tabs;
        this.panel = panel;
        this.cases = cases;
        this.copy = copy;
        this.active = "input";
        this.view = "ordered";
        this.index = 0;
        this.goals = [];
        this.preferred = "";
        this.buttons = stages.map(([stage, label], i) => this.tab(stage, label, i));
        cases.addEventListener("change", () => {
            this.preferred = caseKey(this.current());
            this.index = 0;
            this.render();
        });
    }

    tab(stage, label, index) {
        const result = button(label, () => this.activate(stage));
        result.id = "tab-" + stage;
        result.setAttribute("role", "tab");
        result.setAttribute("aria-controls", this.panel.id);
        result.addEventListener("keydown", event => {
            const direction = event.key === "ArrowRight" ? 1 : event.key === "ArrowLeft" ? -1 : 0;
            const next = direction ? (index + direction + stages.length) % stages.length
                : event.key === "Home" ? 0 : event.key === "End" ? stages.length - 1 : -1;
            if (next < 0) return;
            event.preventDefault();
            this.activate(stages[next][0]);
            this.buttons[next].focus();
        });
        this.tabs.append(result);
        return result;
    }

    activate(stage) {
        this.active = stage;
        this.index = 0;
        this.render();
    }

    load(goals = [], reset = false) {
        if (reset) {
            this.active = "input";
            this.index = 0;
            this.preferred = "";
        }
        this.goals = goals;
        this.cases.replaceChildren();
        for (const [index, goal] of goals.entries()) {
            const option = node("option", labelCase(goal) + (goal.checked ? " ✓" : " · Open"));
            option.value = index;
            this.cases.append(option);
        }
        this.cases.disabled = goals.length === 0;
        const preferredIndex = goals.findIndex(goal => caseKey(goal) === this.preferred);
        this.cases.value = Math.max(0, preferredIndex);
        this.render();
    }

    current() {
        return this.goals[Number(this.cases.value)];
    }

    itemControls(goal, region) {
        const items = this.active === "steps" ? (goal.steps || []).map((_, i) => "Step " + (i + 1))
            : this.active === "snapshots" ? (goal.snapshots || []).map(s => s.name) : [];
        this.index = Math.max(0, Math.min(this.index, items.length - 1));
        if (!items.length) return;
        const update = index => {
            this.index = index;
            this.render();
            this.panel.querySelector("select").focus();
        };
        region.append(
            button("‹", () => update(this.index - 1), this.index === 0),
            selector(items, this.index, "Select stage snapshot or step", update),
            button("›", () => update(this.index + 1), this.index === items.length - 1),
        );
        region.firstElementChild.setAttribute("aria-label", "Previous step");
        region.lastElementChild.setAttribute("aria-label", "Next step");
    }

    render() {
        for (const [index, [stage]] of stages.entries()) {
            const selected = this.active === stage;
            this.buttons[index].setAttribute("aria-selected", selected);
            this.buttons[index].tabIndex = selected ? 0 : -1;
        }
        this.panel.setAttribute("aria-labelledby", "tab-" + this.active);
        const goal = this.current();
        if (!goal) {
            const content = node("div", undefined, "stage-content");
            content.append(node("p", "An obligation appears here when Caffeine reads a theorem.", "empty"));
            this.panel.replaceChildren(content);
            return;
        }
        const toolbar = node("div", undefined, "stage-toolbar");
        const controls = node("div", undefined, "actions");
        this.itemControls(goal, controls);
        const payload = inspectPayload(goal, this.active, this.index, this.view);
        if (payload.snapshot) {
            const display = selector(["Ordered", "Compact"], this.view === "ordered" ? 0 : 1, "Snapshot format", index => {
                this.view = index === 0 ? "ordered" : "compact";
                this.render();
                this.panel.querySelector('[aria-label="Snapshot format"]').focus();
            });
            controls.append(display);
        }
        if (payload.text) {
            const caption = payload.snapshot ? "Copy full snapshot" : "Copy";
            toolbar.append(controls, button(caption, () => this.copy(payload.text)));
        } else {
            toolbar.append(controls);
        }
        const content = stageContents(goal, this.active, payload);
        this.panel.replaceChildren(...(toolbar.textContent ? [toolbar, content] : [content]));
    }
}
