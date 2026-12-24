const status = document.querySelector("#status");

if (!navigator.gpu) {
  status.textContent = "The studio requires a browser with WebGPU on HTTPS or localhost.";
} else {
  try {
    const { default: init, run } = await import("./app.js");
    await init();
    // A test may leave a text here for the studio to open on.
    run(sessionStorage.getItem("caffeine-studio.test-source") ?? undefined);
    status.remove();
  } catch (error) {
    console.error(error);
    status.textContent = "The studio could not start. See the browser console for details.";
  }
}
