#!/usr/bin/env bash
# Run from either Cargo workspace, passing the host package and target.
# Example from caffeine/ with Rust's Emscripten target, emsdk, CMake and Ninja:
#   bash build-emscripten.sh -p caffeine-worker --example replay
#   node target/wasm32-unknown-emscripten/release/examples/replay.js
set -euo pipefail

export CXX_wasm32_unknown_emscripten=em++
export CXXFLAGS_wasm32_unknown_emscripten="${CXXFLAGS_wasm32_unknown_emscripten:+$CXXFLAGS_wasm32_unknown_emscripten }-fwasm-exceptions"
export CARGO_PROFILE_RELEASE_PANIC=abort
flags=(
    -Clink-arg=-fwasm-exceptions
    -Clink-arg=-sSUPPORT_LONGJMP=wasm
    -Clink-arg=-sDEFAULT_TO_CXX
    -Clink-arg=-sALLOW_MEMORY_GROWTH
    -Clink-arg=-sSTACK_SIZE=20971520
    -Clink-arg=-sINITIAL_MEMORY=67108864
)
export CARGO_TARGET_WASM32_UNKNOWN_EMSCRIPTEN_RUSTFLAGS="${flags[*]}"
exec cargo build --locked --release --target wasm32-unknown-emscripten "$@"
