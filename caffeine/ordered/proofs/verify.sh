#!/usr/bin/env bash
# Prove the shipping source of this crate: translate it afresh with Charon and
# Aeneas, check every proof here against the translation with Lean, and
# compare the assumptions of each statement with the expected ones.
# AENEAS_BIN: folder with charon and aeneas, nightly-2026.12.22-6aaefc2.
# LEAN_PATH: the libraries of the matching Aeneas backend. Lean 4.36.0, the
# Rust nightly of flake.nix, cargo and coreutils must be on PATH.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
: "${LEAN_PATH:?}" "${AENEAS_BIN:?}"
"$AENEAS_BIN/aeneas" -version | grep -Fx 'aeneas nightly-2026.12.22-6aaefc2'
lean --version | grep -F 'version 4.36.0,'
source "$here/parts.sh"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cd "$work"
cp -r "$here/../src" .
sed -i "s/caffeine_$old/$name/" src/lib.rs
printf '[package]\nname = "%s"\nversion = "0.1.0"\nedition = "2024"\n' "$name" >Cargo.toml
targets=(x86_64-unknown-linux-gnu wasm32-unknown-unknown wasm32-unknown-emscripten)
for target in "${targets[@]}"; do
    export CARGO_TARGET_DIR="$work/$target/build" CARGO_NET_OFFLINE=true
    mkdir -p "$target"
    "$AENEAS_BIN/charon" cargo --preset=aeneas --sysroot=default --targets "$target" \
        --dest-file "$work/$target/${model,,}.llbc" -- --offline
    "$AENEAS_BIN/aeneas" -backend lean -loops-to-rec -split-files -no-progress-bar \
        -dest "$work/$target/$model" "$work/$target/${model,,}.llbc"
    # A third file would be a primitive without a model.
    test "$(find "$target/$model" -type f -name '*.lean' -printf '%f\n' | LC_ALL=C sort | tr '\n' ' ')" = "Funs.lean Types.lean "
    diff -r "${targets[0]}/$model" "$target/$model"
done
cp -r "${targets[0]}/$model" "$here"/*.lean .
[[ ! -d $here/Arithmetic ]] || cp -r "$here/Arithmetic" .
export LEAN_PATH="$PWD:$LEAN_PATH"
for module in "$model/Types" "$model/Funs" "${modules[@]}"; do
    echo "Checking $module"
    lean -DwarningAsError=true -o "$module.olean" "$module.lean"
done
printf 'import %s\n' "${last[@]}" >Audit.lean
for one in "${contracts[@]}"; do
    echo "#print axioms Trial.$one" >>Audit.lean
    uses="propext, Classical.choice, Quot.sound"
    [[ " ${plain[*]-} " != *" $one "* ]] || uses="propext, Quot.sound"
    echo "'Trial.$one' depends on axioms: [$uses]" >>expected
done
lean -DwarningAsError=true Audit.lean >actual
diff -u expected actual
echo "Proved: ${#contracts[@]} statements about $old"
