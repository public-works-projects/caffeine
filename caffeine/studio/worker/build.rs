// Module and export settings for the two Emscripten modules. The shared link
// settings (exceptions, memory, stack) come from ../build-emscripten.sh.
const SHARED: &str = "_main,_caffeine_alloc,_caffeine_release";
const MODULES: &[(&str, &str)] = &[
    (
        "checker",
        "_caffeine_check,_caffeine_tokens,_caffeine_termination,_caffeine_scope,\
         _caffeine_steps,_caffeine_steps_tokens",
    ),
    (
        "solver",
        "_caffeine_suggest,_caffeine_suggest_steps,_caffeine_specialization",
    ),
];

fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    if std::env::var("CARGO_CFG_TARGET_OS").as_deref() != Ok("emscripten") {
        return;
    }
    for arg in [
        "-sMODULARIZE",
        "-sEXPORT_ES6",
        "-sENVIRONMENT=worker",
        "-sEXPORTED_RUNTIME_METHODS=HEAPU8,UTF8ToString",
    ] {
        println!("cargo:rustc-link-arg-bins={arg}");
    }
    for (module, entries) in MODULES {
        println!("cargo:rustc-link-arg-bin={module}=-sEXPORTED_FUNCTIONS={SHARED},{entries}");
    }
}
