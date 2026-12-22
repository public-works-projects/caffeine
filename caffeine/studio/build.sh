#!/usr/bin/env bash
# Build both modules and assemble the static site. Run inside the dev shell:
#   nix develop path:. -c ./build.sh
set -euo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
build="${CAFFEINE_STUDIO_BUILD:-/var/tmp/caffeine-studio-build}"
site="$build/site"
export CARGO_TARGET_DIR="$build/target"
export EM_CACHE="$build/emcache"
export TMPDIR="$build/tmp"
mkdir -p "$TMPDIR"

# emcc needs a writable cache; start from the one nixpkgs prebuilt.
if [ ! -d "$EM_CACHE" ]; then
  cp -r "${EMSCRIPTEN_SEED_CACHE:?run inside the studio dev shell}" "$EM_CACHE"
  chmod -R u+w "$EM_CACHE"
fi

cd "$here"
cargo build --locked --release -p caffeine-studio-ui --target wasm32-unknown-unknown
cargo build --locked --release -p caffeine-studio-worker --target wasm32-unknown-emscripten

rm -rf "$site"
mkdir -p "$site"
cp web/* fonts/*.txt ui/themes/*.txt "$site/"
wasm-bindgen --target web --no-typescript --out-dir "$site" --out-name app \
  "$CARGO_TARGET_DIR/wasm32-unknown-unknown/release/caffeine_studio_ui.wasm"
cp "$CARGO_TARGET_DIR/wasm32-unknown-emscripten/release/checker.js" \
  "$CARGO_TARGET_DIR/wasm32-unknown-emscripten/release/checker.wasm" "$site/"
ls -l "$site"
