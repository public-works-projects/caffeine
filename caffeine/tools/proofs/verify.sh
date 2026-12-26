#!/usr/bin/env bash
# Prove the shipping source of a crate: translate it afresh with Charon and
# Aeneas, check every proof of the crate against the translation with Lean, and
# compare the assumptions of each statement with the expected ones.
#   nix develop ./tools/proofs -c bash tools/proofs/verify.sh trusted/limbs
# The crate keeps its proofs in `proofs`, and names its statements in
# `proofs/parts.sh`. Every file there is checked, after the files it imports.
# AENEAS_BIN: folder with charon and aeneas, nightly-2026.12.22-6aaefc2.
# LEAN_PATH: the libraries of the matching Aeneas backend. Lean 4.36.0, the
# Rust nightly of flake.nix, cargo and coreutils must be on PATH.
set -euo pipefail
crate=$(cd "${1:?Name the folder of a crate}" && pwd)
: "${LEAN_PATH:?}" "${AENEAS_BIN:?}"
"$AENEAS_BIN/aeneas" -version | grep -Fx 'aeneas nightly-2026.12.22-6aaefc2'
lean --version | grep -F 'version 4.36.0,'
source "$crate/proofs/parts.sh"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cd "$work"
cp -r "$crate/src" .
sed -i "s/caffeine_$old/$name/" src/lib.rs
printf '[package]\nname = "%s"\nversion = "0.1.0"\nedition = "2024"\n' "$name" >Cargo.toml
native=x86_64-unknown-linux-gnu
export CARGO_NET_OFFLINE=true
for target in "$native" wasm32-unknown-unknown wasm32-unknown-emscripten; do
    export CARGO_TARGET_DIR="$work/$target/build"
    mkdir -p "$target"
    "$AENEAS_BIN/charon" cargo --preset=aeneas --sysroot=default --targets "$target" \
        --dest-file "$work/$target/${model,,}.llbc" -- --offline
    "$AENEAS_BIN/aeneas" -backend lean -loops-to-rec -split-files -no-progress-bar \
        -dest "$work/$target/$model" "$work/$target/${model,,}.llbc"
    # A third file would be a primitive without a model.
    test "$(find "$target/$model" -type f -name '*.lean' -printf '%f\n' | LC_ALL=C sort | tr '\n' ' ')" = "Funs.lean Types.lean "
    # The proofs are about the native translation, so Wasm must have the same.
    [[ $target == "$native" ]] || diff -r "$native/$model" "$target/$model"
done
modules=$(cd "$crate/proofs" && find . -name '*.lean' -printf '%P\n' | while read -r file; do
    echo "${file%.lean} ${file%.lean}"
    sed -n 's/^import //p' "$file" | tr . / | while read -r other; do
        [[ ! -f $other.lean ]] || echo "$other ${file%.lean}"
    done
done | tsort)
cp -r "$native/$model" "$crate/proofs/." .
export LEAN_PATH="$PWD:$LEAN_PATH"
for module in "$model/Types" "$model/Funs" $modules; do
    echo "Checking $module"
    lean -DwarningAsError=true -o "$module.olean" "$module.lean"
done
printf 'import %s\n' ${modules//\//.} >Audit.lean
for one in "${contracts[@]}"; do
    echo "#print axioms Trial.$one" >>Audit.lean
    uses="propext, Classical.choice, Quot.sound"
    [[ " ${plain[*]-} " != *" $one "* ]] || uses="propext, Quot.sound"
    echo "'Trial.$one' depends on axioms: [$uses]" >>expected
done
lean -DwarningAsError=true Audit.lean >actual
diff -u expected actual
echo "Proved: ${#contracts[@]} statements about $old"
