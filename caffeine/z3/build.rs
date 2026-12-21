use std::{env, path::PathBuf, process::Command};

fn run(cmd: &mut Command) {
    let status = cmd
        .status()
        .unwrap_or_else(|err| panic!("failed to launch {cmd:?}: {err}"));
    assert!(status.success(), "{cmd:?} failed with {status}");
}

fn main() {
    let root = PathBuf::from(env::var_os("CARGO_MANIFEST_DIR").unwrap());
    let out = PathBuf::from(env::var_os("OUT_DIR").unwrap());
    let build_dir = out.join("z3");
    let bridge_dir = out.join("cxxbridge");
    // Generate C++ only. The native build must agree with Z3's internal options.
    let _ = cxx_build::bridge("src/lib.rs");
    let profile = env::var("CAFFEINE_Z3_CONFIG").unwrap_or_else(|_| "Release".into());
    assert!(matches!(profile.as_str(), "Release" | "Debug"));
    run(Command::new("cmake")
        // Refresh compiler and flag selection when Cargo reruns this script.
        // Ninja retains object files and recompiles changed commands.
        .arg("--fresh")
        .arg("-S")
        .arg(root.join("native"))
        .arg("-B")
        .arg(&build_dir)
        .args(["-G", "Ninja"])
        .arg(format!("-DBRIDGE={}", bridge_dir.display()))
        .arg(format!("-DCMAKE_BUILD_TYPE={profile}"))
        .args([
            "-DCMAKE_CXX_FLAGS_RELEASE=-O0 -DNDEBUG",
            "-DZ3_INCLUDE_GIT_HASH=OFF",
            "-DZ3_INCLUDE_GIT_DESCRIBE=OFF",
            "-DZ3_BUILD_EXECUTABLE=OFF",
            "-DZ3_BUILD_TEST_EXECUTABLES=OFF",
        ]));
    let jobs = env::var("CAFFEINE_Z3_JOBS").unwrap_or_else(|_| "8".into());
    run(Command::new("cmake").arg("--build").arg(&build_dir).args([
        "--target",
        "caffeine_native",
        "--parallel",
        &jobs,
    ]));
    println!("cargo:rustc-link-search=native={}", build_dir.display());
    println!("cargo:rustc-link-lib=static:+whole-archive=caffeine_native");
    track_inputs();
}

fn track_inputs() {
    for name in [
        "CAFFEINE_Z3_CONFIG",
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
        "../../CMakeLists.txt",
        "../../cmake",
        "../../src",
        "../../scripts",
    ] {
        println!("cargo:rerun-if-changed={path}");
    }
}
