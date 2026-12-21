import {inspectPayload, stageContents} from "./details.js";
import {button, node, selector} from "./elements.js";

const stages = [
    ["input", "Goal"], ["proof", "Proof"], ["steps", "Unfoldings"], ["query", "Query"],
    ["snapshots", "Snapshots"], ["events", "Events"],
];

export function caseKey(goal) {
    return goal ? JSON.stringify([goal.theorem, goal.name]) : "";
}

export class Inspection {
    constructor(tabs, panel, cases, copy, onSelect) {
        this.tabs = tabs;
        this.panel = panel;
        this.cases = cases;
        this.copy = copy;
        this.active = "input";
        this.view = "ordered";
        this.items = new Map();
        this.goals = [];
        this.preferred = "";
        this.buttons = stages.map(([stage, label], i) => this.tab(stage, label, i));
        cases.addEventListener("change", () => {
            this.preferred = caseKey(this.current());
            this.panel.scrollTop = 0;
            this.render();
            onSelect();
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
        this.panel.scrollTop = 0;
        this.render();
    }

    select(key) {
        const index = this.goals.findIndex(goal => caseKey(goal) === key);
        if (index < 0 || caseKey(this.current()) === key) return;
        this.preferred = key;
        this.cases.value = index;
        this.panel.scrollTop = 0;
        this.render();
    }

    load(goals = [], reset = false) {
        if (reset) {
            this.active = "input";
            this.items.clear();
            this.preferred = "";
        }
        this.goals = goals;
        this.cases.replaceChildren();
        for (const [index, goal] of goals.entries()) {
            const title = goal.theorem + " · " + goal.name;
            const option = node("option", title + (goal.checked ? " · Checked" : " · Open"));
            option.value = index;
            this.cases.append(option);
        }
        this.cases.disabled = goals.length === 0;
        const preferredIndex = goals.findIndex(goal => caseKey(goal) === this.preferred);
        this.cases.value = Math.max(0, preferredIndex);
        if (!this.preferred) this.preferred = caseKey(this.current());
        this.render();
    }

    current() {
        return this.goals[Number(this.cases.value)];
    }

    itemControls(goal, region) {
        const items = this.active === "steps" ? (goal.steps || []).map((_, i) => "Step " + (i + 1))
            : this.active === "snapshots" ? (goal.snapshots || []).map(s => s.name) : [];
        if (!items.length) return 0;
        const key = this.active + caseKey(goal);
        const index = Math.min(this.items.get(key) ?? 0, items.length - 1);
        const update = selected => {
            this.items.set(key, selected);
            this.panel.scrollTop = 0;
            this.render();
            this.panel.querySelector("select").focus();
        };
        region.append(
            button("‹", () => update(index - 1), index === 0),
            selector(items, index, "Select stage snapshot or step", update),
            button("›", () => update(index + 1), index === items.length - 1),
        );
        region.firstElementChild.setAttribute("aria-label", "Previous step");
        region.lastElementChild.setAttribute("aria-label", "Next step");
        return index;
    }

    selectFormat(controls) {
        const label = "Snapshot format";
        const display = selector(["Ordered", "Compact"], this.view === "ordered" ? 0 : 1, label, index => {
            this.view = index === 0 ? "ordered" : "compact";
            this.render();
            this.panel.querySelector('[aria-label="Snapshot format"]').focus();
        });
        controls.append(display);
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
            content.append(node("p", "Case details appear after Caffeine checks the current source.", "empty"));
            this.panel.replaceChildren(content);
            return;
        }
        const toolbar = node("div", undefined, "stage-toolbar");
        const controls = node("div", undefined, "actions");
        const index = this.itemControls(goal, controls);
        const payload = inspectPayload(goal, this.active, index, this.view);
        if (this.active === "snapshots" && payload.snapshot) this.selectFormat(controls);
        toolbar.append(controls);
        if (payload.text && !payload.error) {
            const caption = payload.snapshot ? "Copy as Caffeine" : "Copy";
            toolbar.append(button(caption, () => this.copy(payload.text)));
        }
        const content = stageContents(goal, this.active, payload, this.copy);
        this.panel.replaceChildren(...(toolbar.textContent ? [toolbar, content] : [content]));
    }
}
