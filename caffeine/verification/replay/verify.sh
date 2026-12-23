#!/usr/bin/env bash
# From caffeine: nix develop --no-write-lock-file ./verification/replay -c ./verification/replay/verify.sh
# Proves the row operations called by replay. Map resolution and surrounding state transitions
# are checked by the Rust tests and are outside the extracted Lean contracts.
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
workspace=$(cd "$here/../.." && pwd)
: "${AENEAS_BIN:?Set AENEAS_BIN to the pinned release directory with charon and aeneas}"
: "${LEAN_PATH:?Set LEAN_PATH to the build libraries of the matching Aeneas Lean backend}"
kit=$(cd "$AENEAS_BIN" && pwd)
lean_exe=${LEAN_EXE:-lean}
rustc --version | grep -F 'rustc 1.102.0-nightly (739adecd4 '
"$kit/charon" version | grep -Fx '0.1.343 (bea3fcc27f625ee05ffe2a1acd1d761e8d2f32b9)'
"$kit/aeneas" -version | grep -Fx 'aeneas nightly-2026.12.22-6aaefc2'
"$lean_exe" --version | grep -F 'version 4.36.0,'

work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
mkdir "$work/source"
cp -r "$workspace"/{Cargo.toml,Cargo.lock,kernel,limbs,ordered,rational,front,evidence,discovery,z3,worker} \
    "$work/source/"
cd "$work/source/kernel"
# Select the production functions without editing their bodies or enabling nightly features in the kernel.
sed -i '/^#!\[forbid(unsafe_code)\]/a #![feature(register_tool)]\n#![register_tool(caffeine_verify)]' src/lib.rs
rows=src/replay/close/arithmetic/checked_row.rs
sed -i -E '/^pub\(super\) fn (depends_on_goal|retire|lookup)</i #[caffeine_verify::row]' "$rows"
test "$(grep -Fc '#[caffeine_verify::row]' "$rows")" -eq 3

export CARGO_PROFILE_DEV_DEBUG=0 CARGO_INCREMENTAL=0 CARGO_NET_OFFLINE=true
targets=(x86_64-unknown-linux-gnu wasm32-unknown-unknown wasm32-unknown-emscripten)
for target in "${targets[@]}"; do
    translation="$work/$target"
    mkdir -p "$translation"
    export CARGO_TARGET_DIR="$translation/build"
    "$kit/charon" cargo --preset=aeneas --sysroot=default --targets "$target" \
        --start-from-attribute=caffeine_verify::row --dest-file "$translation/kernel.llbc" -- \
        --locked --offline
    "$kit/aeneas" -backend lean -loops-to-rec -split-files -warnings-as-errors -no-progress-bar \
        -dest "$translation/Kernel" "$translation/kernel.llbc"
    files=$(find "$translation/Kernel" -type f -printf '%P\n' | LC_ALL=C sort)
    if [[ $files != $'Funs.lean\nTypes.lean' ]]; then
        echo "Unexpected extracted Lean files for $target" >&2
        exit 1
    fi
done

cd "$work/${targets[0]}"
for target in "${targets[@]:1}"; do
    for module in Types Funs; do
        cmp "Kernel/$module.lean" "$work/$target/Kernel/$module.lean"
    done
done
cp "$here/Rows.lean" .
export LEAN_PATH="$PWD:$LEAN_PATH"
for module in Kernel/Types Kernel/Funs; do
    "$lean_exe" -DwarningAsError=true -o "$module.olean" "$module.lean"
done
"$lean_exe" -DwarningAsError=true Rows.lean | tee actual.audit
cat > expected.audit <<'EXPECTED'
'Caffeine.ReplayRows.classification' depends on axioms: [propext, Quot.sound]
'Caffeine.ReplayRows.retire_exact' depends on axioms: [propext, Quot.sound]
'Caffeine.ReplayRows.retire_then_classify' depends on axioms: [propext, Classical.choice, Quot.sound]
'Caffeine.ReplayRows.lookup_exact' depends on axioms: [propext, Quot.sound]
'Caffeine.ReplayRows.retire_then_lookup' depends on axioms: [propext, Classical.choice, Quot.sound]
EXPECTED
diff -u expected.audit actual.audit
echo 'Verified 5 replay row contracts on native and both Wasm extraction targets'
