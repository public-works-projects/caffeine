// A Caffeine worker. Its name picks the Emscripten module it hosts:
// "checker" answers check, tokens, termination and scope, "solver" answers
// suggest. Either takes { id, kind, source } and posts { id, reply: "<json>" } or
// { id, failure: "<why>" }. A request about one place in the source also has
// its byte offset.
let loading = null;

// Imported here rather than at the top, so onmessage is set before any wait.
async function start() {
  const { default: createModule } = await import(`./${self.name}.js`);
  const module = await createModule();
  postMessage({ ready: true });
  return module;
}

function load() {
  loading ??= start();
  return loading;
}

function ask(module, entry, source, offset) {
  const bytes = new TextEncoder().encode(source);
  const input = module._caffeine_alloc(bytes.length);
  // Read HEAPU8 after allocating: memory growth replaces the view.
  module.HEAPU8.set(bytes, input);
  // An entry that takes no offset ignores it.
  const output = module[entry](input, bytes.length, offset ?? 0);
  const reply = module.UTF8ToString(output);
  module._caffeine_release(output);
  return reply;
}

onmessage = async ({ data: { id, kind, source, offset } }) => {
  try {
    const module = await load();
    const entry = `_caffeine_${kind}`;
    if (typeof module[entry] !== "function") {
      postMessage({ id, failure: `unknown request kind: ${kind}` });
      return;
    }
    postMessage({ id, reply: ask(module, entry, source, offset) });
  } catch (error) {
    // The module aborted. A checker starts afresh for the next request; the
    // page throws a failed solver away with its worker.
    loading = null;
    postMessage({ id, failure: String(error?.message ?? error) });
  }
};

load().catch((error) => console.error(`${self.name} failed to load`, error));
