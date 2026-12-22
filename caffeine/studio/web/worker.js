// The Caffeine worker: loads the Emscripten module and answers
// { id, kind: "check" | "tokens", source } with { id, reply: "<json>" } or
// { id, failure: "<why>" }.
import createChecker from "./checker.js";

const entries = { check: "_caffeine_check", tokens: "_caffeine_tokens" };
let loading = null;

function load() {
  loading ??= createChecker().then((module) => {
    postMessage({ ready: true });
    return module;
  });
  return loading;
}

function ask(module, entry, source) {
  const bytes = new TextEncoder().encode(source);
  const input = module._caffeine_alloc(bytes.length);
  // Read HEAPU8 after allocating: memory growth replaces the view.
  module.HEAPU8.set(bytes, input);
  const output = module[entry](input, bytes.length);
  const reply = module.UTF8ToString(output);
  module._caffeine_release(output);
  return reply;
}

onmessage = async ({ data: { id, kind, source } }) => {
  const entry = entries[kind];
  if (!entry) {
    postMessage({ id, failure: `unknown request kind: ${kind}` });
    return;
  }
  try {
    postMessage({ id, reply: ask(await load(), entry, source) });
  } catch (error) {
    // The module aborts on a Rust panic; start a fresh one for the next request.
    loading = null;
    postMessage({ id, failure: String(error?.message ?? error) });
  }
};

load().catch((error) => console.error("checker failed to load", error));
