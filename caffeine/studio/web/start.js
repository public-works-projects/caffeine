const status = document.querySelector("#status");

// ?selftest: send the example and a broken copy straight to the real worker
// and log both replies, without going through the interface.
async function selftest(source) {
  const worker = new Worker("./worker.js", { type: "module", name: "checker" });
  const ask = (id, text) => new Promise((resolve) => {
    const listen = ({ data }) => {
      if (data.id !== id) return;
      worker.removeEventListener("message", listen);
      resolve(data.reply ?? `failure: ${data.failure}`);
    };
    worker.addEventListener("message", listen);
    worker.postMessage({ id, kind: "check", source: text });
  });
  const broken = source.replace(/^.*use step\(f\(a\)\).*\n/m, "");
  console.log("selftest good:", await ask(1, source));
  console.log("selftest broken:", await ask(2, broken));
  worker.terminate();
}

if (!navigator.gpu) {
  status.textContent = "The studio requires a browser with WebGPU on HTTPS or localhost.";
} else {
  try {
    const { default: init, run, example_source } = await import("./app.js");
    await init();
    if (new URLSearchParams(location.search).has("selftest")) {
      await selftest(example_source());
    }
    // A test may leave a text here for the studio to open on.
    run(sessionStorage.getItem("caffeine-studio.test-source") ?? undefined);
    status.remove();
  } catch (error) {
    console.error(error);
    status.textContent = "The studio could not start. See the browser console for details.";
  }
}
