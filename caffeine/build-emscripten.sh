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
# Cargo takes only the highest-priority flag source. Keep caller additions
# while putting the host's required link settings in the same source.
if [[ -v CARGO_ENCODED_RUSTFLAGS ]]; then
    for flag in "${flags[@]}"; do
        CARGO_ENCODED_RUSTFLAGS+="${CARGO_ENCODED_RUSTFLAGS:+$'\x1f'}$flag"
    done
elif [[ -v RUSTFLAGS ]]; then
    export RUSTFLAGS="$RUSTFLAGS ${flags[*]}"
else
    export CARGO_TARGET_WASM32_UNKNOWN_EMSCRIPTEN_RUSTFLAGS="${CARGO_TARGET_WASM32_UNKNOWN_EMSCRIPTEN_RUSTFLAGS:-} ${flags[*]}"
fi
exec cargo build --locked --release --target wasm32-unknown-emscripten "$@"
