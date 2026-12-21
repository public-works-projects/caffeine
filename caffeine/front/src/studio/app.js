import {installEditor, sourceRanges} from "./editor.js";
import {documentHistory} from "./history.js";
import {proposalContents} from "./proposal.js";
import {Inspection, caseKey} from "./views.js";
import {node} from "./elements.js";
import {caseStatus} from "./details.js";

const el = id => document.getElementById(id);
const source = el("source");
const suggestionButton = el("suggest");
const previewButton = el("preview");
const proposalDialog = el("proposal-dialog");
const copyDialog = el("copy-dialog");
const action = el("action-message");
const editor = installEditor(source, el("highlight"), el("gutter"), el("caret"), el("source-range"));
const inspection = new Inspection(el("tabs"), el("stage-panel"), el("cases"), copy, selectCase);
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
let ranges = [];
let lastCase;
let revealOnCheck = false;
const history = documentHistory(source, () => ({...editor.snapshot(), filename}), state => {
    filename = state.filename;
    editor.restore(state);
}, typing => changed(false, typing ? 240 : 0));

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
    badge.textContent = "File · " + state;
    badge.dataset.state = error ? "error" : state.toLowerCase();
    const cases = payload?.cases ?? [];
    const passed = cases.filter(goal => goal.checked).length;
    el("proof-summary").textContent = complete
        ? (error || (cases.length ? passed + " of " + cases.length + " listed cases checked" : payload?.summary))
        : "Independent check in progress";
    caseControls();
    suggestionButton.disabled = !complete || suggesting || !!error || !payload || payload.checked;
    previewButton.hidden = !proposal;
    el("undo").disabled = !history.canUndo();
    el("filename").textContent = filename;
}

function caseControls() {
    const goal = inspection.current();
    lastCase = goal ?? lastCase;
    const search = suggesting
        ? (editedAfterSuggestion ? "Finishing a request for an earlier edit" : "Searching this revision…") : "";
    const pending = checkedAt === revision && error ? "Unavailable" : "Checking";
    caseStatus(goal, lastCase, !!activeRange(), search, pending);
}

function activeRange() {
    if (!inspection.current()) return undefined;
    return ranges[Number(el("cases").value)];
}

function selectCase() {
    editor.mark(activeRange(), true);
    caseControls();
}

function loadCases(cases, reset = false) {
    ranges = sourceRanges(source.value, cases);
    inspection.load(cases, reset);
    editor.mark(activeRange(), revealOnCheck && cases.length !== 0);
    if (cases.length) revealOnCheck = false;
}

function followSource(offset) {
    if (!el("follow").checked) return;
    const index = ranges.findIndex(range => range && range.start <= offset && offset <= range.end);
    if (index < 0) return;
    const key = caseKey(inspection.goals[index]);
    if (key === caseKey(inspection.current())) return;
    inspection.select(key);
    editor.mark(activeRange());
    caseControls();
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
    if (reset) {
        lastCase = undefined;
        revealOnCheck = false;
    }
    loadCases([], reset);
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
        const revealing = revealOnCheck;
        if (!result.cases.length) lastCase = undefined;
        loadCases(result.cases);
        payload = result;
        if (!revealing && document.activeElement === source) followSource(source.selectionStart);
    } catch (failure) {
        if (controller.signal.aborted || revision !== current) return;
        lastCase = undefined;
        loadCases([]);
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
    loadCases(proofCases);
    controls();
    try {
        const result = await request("session", {source: source.value, suggest: true});
        if (revision !== current) return;
        // The accepted source's independent check owns the proof verdict.
        const cases = (result.cases || []).map(goal => {
            const original = proofCases.find(p => caseKey(p) === caseKey(goal));
            return {...goal, checked: original?.checked ?? false};
        });
        loadCases(cases);
        if (typeof result.proposal === "string" && result.proposal !== source.value) {
            proposal = {text: result.proposal, revision: current, cases};
            action.textContent = "Suggestion ready";
        } else {
            action.textContent = "No source edit was suggested";
        }
    } catch (failure) {
        if (revision === current) {
            loadCases(proofCases);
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
    const next = reset ? {text, from: 0, to: 0, top: 0, left: 0} : {...prior, text};
    history.replace({...next, filename: name});
    changed(reset, 0);
}

function preview() {
    if (!proposal || proposal.revision !== revision) return;
    proposalContents(el("proposal-lines"), source.value, proposal);
    proposalDialog.showModal();
}

function accept() {
    if (!proposal || proposal.revision !== revision) return;
    proposalDialog.close();
    revealOnCheck = true;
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
        history.reset();
        changed(true, 0);
    } catch (failure) {
        error = failure.message;
        checkedAt = revision;
        controls();
    }
}

editor.onCursor(followSource);
source.addEventListener("keydown", event => {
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
el("reveal").addEventListener("click", () => editor.mark(activeRange(), true, true));
el("follow").addEventListener("change", () => followSource(source.selectionStart));
el("open").addEventListener("click", () => el("file").click());
el("file").addEventListener("change", openFile);
el("save").addEventListener("click", save);
el("undo").addEventListener("click", () => history.undo());
suggestionButton.addEventListener("click", suggest);
previewButton.addEventListener("click", preview);
el("accept").addEventListener("click", accept);
el("dismiss").addEventListener("click", () => proposalDialog.close());
el("close-copy").addEventListener("click", () => copyDialog.close());
start();
