#!/usr/bin/env bash
# Build the interface and both worker modules and assemble the static site.
# Run inside the dev shell:
#   nix develop path:. -c ./build.sh
# The first run compiles Z3 for Emscripten into $build/z3-wasm, which takes
# minutes; later runs reuse that tree.
set -euo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
build="${CAFFEINE_STUDIO_BUILD:-/var/tmp/caffeine-studio-build}"
site="$build/site"
export CARGO_TARGET_DIR="$build/target"
export EM_CACHE="$build/emcache"
export TMPDIR="$build/tmp"
# One Ninja tree for Z3, kept outside Cargo's output so a clean build reuses
# it. Half the cores, so the machine stays usable while it compiles.
export CAFFEINE_Z3_WASM_BUILD="${CAFFEINE_Z3_WASM_BUILD:-$build/z3-wasm}"
cores="$(nproc)"
export CAFFEINE_Z3_JOBS="${CAFFEINE_Z3_JOBS:-$((cores / 2 + 1))}"
mkdir -p "$TMPDIR"

# emcc needs a writable cache; start from the one nixpkgs prebuilt.
if [ ! -d "$EM_CACHE" ]; then
  cp -r "${EMSCRIPTEN_SEED_CACHE:?run inside the studio dev shell}" "$EM_CACHE"
  chmod -R u+w "$EM_CACHE"
fi

cd "$here"
cargo build --locked --release -p caffeine-studio-ui --target wasm32-unknown-unknown
# The language workspace's wrapper supplies the link settings Z3 needs.
bash ../build-emscripten.sh -p caffeine-studio-worker

rm -rf "$site"
mkdir -p "$site"
cp web/* fonts/*.txt ui/themes/*.txt "$site/"
cp ui/assets/icons/CREDITS "$site/icon-credits.txt"
wasm-bindgen --target web --no-typescript --out-dir "$site" --out-name app \
  "$CARGO_TARGET_DIR/wasm32-unknown-unknown/release/caffeine_studio_ui.wasm"
modules="$CARGO_TARGET_DIR/wasm32-unknown-emscripten/release"
cp "$modules"/checker.{js,wasm} "$modules"/solver.{js,wasm} "$site/"
ls -l "$site"
