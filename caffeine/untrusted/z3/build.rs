use std::{env, path::PathBuf, process::Command};

fn run(cmd: &mut Command) {
    let status = cmd
        .status()
        .unwrap_or_else(|err| panic!("failed to launch {cmd:?}: {err}"));
    assert!(status.success(), "{cmd:?} failed with {status}");
}

fn track_inputs() {
    for name in [
        "CAFFEINE_Z3_CONFIG",
        "CAFFEINE_Z3_WASM_BUILD",
        "CXXFLAGS_wasm32_unknown_emscripten",
        "CXX_wasm32_unknown_emscripten",
        "EM_CACHE",
        "CAFFEINE_Z3_JOBS",
        "CC",
        "CXX",
        "CXXFLAGS",
        "CFLAGS",
        "NIX_CFLAGS_COMPILE",
        "LDFLAGS",
        "PATH",
    ] {
        println!("cargo:rerun-if-env-changed={name}");
    }
    for path in [
        "src/lib.rs",
        "native",
        "../../../CMakeLists.txt",
        "../../../cmake",
        "../../../src",
        "../../../scripts",
    ] {
        println!("cargo:rerun-if-changed={path}");
    }
}

fn main() {
    let root = PathBuf::from(env::var_os("CARGO_MANIFEST_DIR").unwrap());
    let out = PathBuf::from(env::var_os("OUT_DIR").unwrap());
    let wasm = env::var("CARGO_CFG_TARGET_OS").unwrap() == "emscripten";
    let mut build = out.join("z3");
    // Generate only. Both targets compile CXX and the shims with z3_common.
    let _ = cxx_build::bridge("src/lib.rs");
    let mut configure = if wasm {
        if let Some(path) = env::var_os("CAFFEINE_Z3_WASM_BUILD") {
            build = PathBuf::from(path);
            assert!(
                build.is_absolute(),
                "CAFFEINE_Z3_WASM_BUILD must be absolute"
            );
        }
        wasm_config(&root)
    } else {
        let mut cmake = Command::new("cmake");
        cmake
            .arg("--fresh")
            .arg("-S")
            .arg(root.join("native"))
            .arg("-DCMAKE_CXX_FLAGS_RELEASE=-O0 -DNDEBUG");
        cmake
    };
    let profile = env::var("CAFFEINE_Z3_CONFIG").unwrap_or_else(|_| "Release".into());
    assert!(matches!(profile.as_str(), "Release" | "Debug"));
    run(configure
        .arg("-B")
        .arg(&build)
        .args(["-G", "Ninja"])
        .arg(format!("-DBRIDGE={}", out.join("cxxbridge").display()))
        .arg(format!("-DCMAKE_BUILD_TYPE={profile}"))
        .args([
            "-DZ3_INCLUDE_GIT_HASH=OFF",
            "-DZ3_INCLUDE_GIT_DESCRIBE=OFF",
            "-DZ3_BUILD_EXECUTABLE=OFF",
            "-DZ3_BUILD_TEST_EXECUTABLES=OFF",
        ]));
    let jobs = env::var("CAFFEINE_Z3_JOBS").unwrap_or_else(|_| "8".into());
    run(Command::new("cmake").arg("--build").arg(&build).args([
        "--target",
        "caffeine_native",
        "--parallel",
        &jobs,
    ]));
    println!("cargo:rustc-link-search=native={}", build.display());
    println!("cargo:rustc-link-lib=static:+whole-archive=caffeine_native");
    if wasm {
        println!("cargo:rustc-link-lib=static=z3");
    }
    track_inputs();
}

fn wasm_config(root: &std::path::Path) -> Command {
    let flags = env::var("CXXFLAGS_wasm32_unknown_emscripten").unwrap_or_default();
    assert!(
        flags.split_whitespace().any(|f| f == "-fwasm-exceptions")
            && !flags.split_whitespace().any(|f| matches!(
                f,
                "-pthread" | "-fexceptions" | "-fno-exceptions" | "-fno-wasm-exceptions"
            )),
        "use caffeine/build-emscripten.sh for single-threaded Wasm exception handling"
    );
    let mut configure = Command::new("emcmake");
    configure
        .args(["cmake", "-S"])
        .arg(root.join("../../.."))
        .arg(format!(
            "-DCMAKE_PROJECT_Z3_INCLUDE={}",
            root.join("native/wasm.cmake").display()
        ))
        .arg(format!("-DCMAKE_CXX_FLAGS={flags} -sSUPPORT_LONGJMP=wasm"))
        .args([
            "-DZ3_SINGLE_THREADED=ON",
            "-DZ3_POLLING_TIMER=ON",
            "-DBUILD_SHARED_LIBS=OFF",
            "-DZ3_BUILD_LIBZ3_SHARED=OFF",
        ]);
    configure
}
