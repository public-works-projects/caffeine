import {installEditor} from "./editor.js";
import {Inspection, node} from "./views.js";

const el = id => document.getElementById(id);
const source = el("source");
const suggestionButton = el("suggest");
const previewButton = el("preview");
const proposalDialog = el("proposal-dialog");
const copyDialog = el("copy-dialog");
const action = el("action-message");
const editor = installEditor(source, el("highlight"), el("gutter"), el("caret"));
const inspection = new Inspection(el("tabs"), el("stage-panel"), el("cases"), copy);
const undo = [];
const sizeLimit = 1024 * 1024;
const token = location.hash.slice(1);
let filename = "twice.caf";
let examples = {};
let revision = 0;
let timer;
let checkRequest;
let payload;
let proposal;
let checkedAt;
let error = "";
let suggesting = false;
let editedAfterSuggestion = false;

async function request(path, body, signal) {
    if (!/^[\da-f]{48}$/.test(token)) {
        throw new Error("Open the complete studio URL printed by Caffeine.");
    }
    const response = await fetch("/api/" + path, {
        method: "POST",
        headers: {"Content-Type": "application/json", "X-Caffeine-Token": token},
        body: JSON.stringify(body),
        signal,
    });
    const data = await response.json();
    if (data.error) throw new Error(data.error);
    if (!response.ok) throw new Error("Studio request failed.");
    return data;
}

function controls() {
    const complete = checkedAt === revision;
    const state = !complete ? "Checking" : error ? "Input error" : payload?.checked ? "Checked" : "Open";
    const badge = el("proof-badge");
    badge.textContent = state;
    badge.dataset.state = error ? "error" : state.toLowerCase();
    el("proof-summary").textContent = complete
        ? (error || payload?.summary || "Independent replay") : "Independent check in progress";
    el("solver-status").textContent = suggesting
        ? (editedAfterSuggestion ? "Finishing a request for an earlier edit" : "Searching this revision…")
        : inspection.current()?.solver || "Awaiting a suggestion request";
    suggestionButton.disabled = !complete || suggesting || !!error || !payload || payload.checked;
    previewButton.hidden = !proposal;
    el("undo").disabled = undo.length === 0;
    el("filename").textContent = filename;
}

function changed(reset = false, delay = 240) {
    revision++;
    checkedAt = undefined;
    payload = undefined;
    proposal = undefined;
    error = "";
    if (suggesting) editedAfterSuggestion = true;
    if (proposalDialog.open) proposalDialog.close();
    action.textContent = "";
    inspection.load([], reset);
    clearTimeout(timer);
    checkRequest?.abort();
    editor.paint();
    controls();
    const current = revision;
    timer = setTimeout(() => runCheck(current), delay);
}

async function runCheck(current) {
    const controller = new AbortController();
    checkRequest = controller;
    const text = source.value;
    try {
        if (new TextEncoder().encode(text).length > sizeLimit) throw new Error("Source exceeds 1 MiB.");
        const result = await request("session", {source: text, suggest: false}, controller.signal);
        if (revision !== current) return;
        inspection.load(result.cases);
        payload = result;
    } catch (failure) {
        if (controller.signal.aborted || revision !== current) return;
        inspection.load([]);
        error = failure.message;
    } finally {
        if (revision === current && !controller.signal.aborted) {
            checkedAt = current;
            controls();
        }
    }
}

async function suggest() {
    const current = revision;
    suggesting = true;
    editedAfterSuggestion = false;
    proposal = undefined;
    action.textContent = "";
    const proofCases = payload.cases || [];
    inspection.load(proofCases);
    controls();
    try {
        const result = await request("session", {source: source.value, suggest: true});
        if (revision !== current) return;
        // The accepted source's independent check owns the proof verdict.
        const cases = (result.cases || []).map(goal => {
            const original = proofCases.find(p => p.theorem === goal.theorem && p.name === goal.name);
            return {...goal, checked: original?.checked ?? false};
        });
        inspection.load(cases);
        if (typeof result.proposal === "string" && result.proposal !== source.value) {
            proposal = {text: result.proposal, revision: current, cases};
            action.textContent = "Suggestion ready";
        } else {
            action.textContent = "No source edit was suggested";
        }
    } catch (failure) {
        if (revision === current) {
            inspection.load(proofCases);
            action.textContent = failure.message;
        }
    } finally {
        suggesting = false;
        editedAfterSuggestion = false;
        controls();
    }
}

function replaceDocument(text, name, reset) {
    const prior = editor.snapshot();
    undo.push({...prior, filename});
    if (undo.length > 8) undo.shift();
    filename = name;
    editor.restore(reset ? {text, from: 0, to: 0, top: 0, left: 0} : {...prior, text});
    changed(reset, 0);
}

function undoEdit() {
    const previous = undo.pop();
    if (!previous) return;
    filename = previous.filename;
    editor.restore(previous);
    changed(false, 0);
    action.textContent = "Reverted the editor edit";
}

function proposalDiff(oldText, newText) {
    const before = oldText.split("\n");
    const after = newText.split("\n");
    let start = 0;
    while (start < Math.min(before.length, after.length) && before[start] === after[start]) start++;
    let shared = 0;
    while (shared < Math.min(before.length, after.length) - start &&
           before[before.length - shared - 1] === after[after.length - shared - 1]) shared++;
    const output = node("pre", undefined, "code");
    for (const line of before.slice(start, before.length - shared)) {
        output.append(node("span", "− " + line + "\n", "diff-removed"));
    }
    for (const line of after.slice(start, after.length - shared)) {
        output.append(node("span", "+ " + line + "\n", "diff-added"));
    }
    return output;
}

function preview() {
    if (!proposal || proposal.revision !== revision) return;
    const output = el("proposal-lines");
    output.replaceChildren();
    for (const goal of proposal.cases) {
        if (!goal.lines?.length) continue;
        output.append(node("h3", goal.theorem + " · " + goal.name));
        output.append(node("pre", goal.lines.join("\n"), "code proposal-code"));
    }
    const details = node("details");
    details.append(node("summary", "Show source changes"), proposalDiff(source.value, proposal.text));
    details.open = !output.childElementCount;
    output.append(details);
    proposalDialog.showModal();
    el("accept").focus();
}

function accept() {
    if (!proposal || proposal.revision !== revision) return;
    proposalDialog.close();
    replaceDocument(proposal.text, filename, false);
    action.textContent = "Applied the suggested edit";
}

async function copy(text) {
    try {
        await navigator.clipboard.writeText(text);
        action.textContent = "Copied complete text";
    } catch {
        el("copy-text").value = text;
        copyDialog.showModal();
        el("copy-text").focus();
        el("copy-text").select();
    }
}

async function openFile() {
    const file = el("file").files?.[0];
    el("file").value = "";
    if (!file) return;
    const current = revision;
    try {
        if (file.size > sizeLimit) throw new Error("Source exceeds 1 MiB.");
        const text = await file.text();
        if (revision !== current) return;
        replaceDocument(text, file.name, true);
        action.textContent = "Opened " + file.name;
    } catch (failure) {
        action.textContent = failure.message;
    }
}

function save() {
    const blob = new Blob([source.value], {type: "text/plain;charset=utf-8"});
    const url = URL.createObjectURL(blob);
    const link = node("a");
    link.href = url;
    link.download = filename.endsWith(".caf") ? filename : filename + ".caf";
    link.click();
    setTimeout(() => URL.revokeObjectURL(url), 1000);
    action.textContent = "Prepared " + link.download;
}

async function start() {
    try {
        const init = await request("start", {});
        examples = init.examples;
        source.disabled = false;
        source.value = init.source;
        source.setSelectionRange(0, 0);
        filename = init.source === examples.twice ? "twice.caf" : "untitled.caf";
        changed(true, 0);
    } catch (failure) {
        error = failure.message;
        checkedAt = revision;
        controls();
    }
}

source.addEventListener("input", () => {
    undo.length = 0;
    changed();
});
source.addEventListener("keydown", event => {
    if ((event.ctrlKey || event.metaKey) && !event.shiftKey && event.key.toLowerCase() === "z" && undo.length) {
        event.preventDefault();
        undoEdit();
    }
    if ((event.ctrlKey || event.metaKey) && !event.shiftKey && event.key === "Enter") {
        event.preventDefault();
        if (!suggestionButton.disabled) suggest();
    }
});
el("home").addEventListener("click", event => {
    event.preventDefault();
    source.focus();
});
el("example").addEventListener("change", event => {
    const name = event.target.value;
    event.target.value = "";
    if (name && Object.hasOwn(examples, name)) {
        replaceDocument(examples[name], name + ".caf", true);
        action.textContent = "Opened example";
    }
});
el("cases").addEventListener("change", controls);
el("open").addEventListener("click", () => el("file").click());
el("file").addEventListener("change", openFile);
el("save").addEventListener("click", save);
el("undo").addEventListener("click", undoEdit);
suggestionButton.addEventListener("click", suggest);
previewButton.addEventListener("click", preview);
el("accept").addEventListener("click", accept);
el("dismiss").addEventListener("click", () => proposalDialog.close());
el("close-copy").addEventListener("click", () => copyDialog.close());
start();
