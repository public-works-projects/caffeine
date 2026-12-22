// Emscripten link settings for the checker module. Z3 will join this link later.
const EXPORTS: &str = "_main,_caffeine_alloc,_caffeine_check,_caffeine_tokens,_caffeine_release";

fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    if std::env::var("CARGO_CFG_TARGET_OS").as_deref() != Ok("emscripten") {
        return;
    }
    let exports = format!("-sEXPORTED_FUNCTIONS={EXPORTS}");
    for arg in [
        "-fwasm-exceptions",
        "-sMODULARIZE",
        "-sEXPORT_ES6",
        "-sENVIRONMENT=worker",
        "-sALLOW_MEMORY_GROWTH",
        "-sSTACK_SIZE=8MB",
        exports.as_str(),
        "-sEXPORTED_RUNTIME_METHODS=HEAPU8,UTF8ToString",
    ] {
        println!("cargo:rustc-link-arg={arg}");
    }
}
