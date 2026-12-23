#!/usr/bin/env bash
# From caffeine: nix develop --no-write-lock-file ./verification/replay -c ./verification/replay/verify.sh
# Check extracted row, ground, descent, binding and match operations.
# Rust tests exercise their callers. These contracts do not extend to
# recursive term traversal, admission, proof licensing or search loops.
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
cp -r "$workspace"/{Cargo.toml,Cargo.lock,kernel,steps,limbs,ordered,rational,front,evidence,discovery,z3,worker} \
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
        --start-from-attribute=caffeine_verify::row \
        --start-from 'caffeine_kernel::core::ground::search::inspect' \
        --start-from 'caffeine_kernel::groups::measure::numeric::prepend' \
        --start-from 'caffeine_kernel::core::ground::search::assign_unit' \
        --start-from 'caffeine_kernel::core::EXPRESSION_DEPTH' \
        --start-from 'caffeine_kernel::core::binding::indices::shift_index' \
        --start-from 'caffeine_kernel::core::binding::indices::open_index' \
        --start-from 'caffeine_kernel::replay::close::guards::matching::coverage::claim' \
        --start-from 'caffeine_kernel::replay::close::guards::matching::coverage::first_missing' \
        --dest-file "$translation/kernel.llbc" -- \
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
proofs=(Rows GroundInspect GroundSound GroundPropagation Descent Binding MatchCoverage)
for module in "${proofs[@]}"; do
    cp "$here/$module.lean" .
done
export LEAN_PATH="$PWD:$LEAN_PATH"
for module in Kernel/Types Kernel/Funs; do
    "$lean_exe" -DwarningAsError=true -o "$module.olean" "$module.lean"
done
for module in "${proofs[@]}"; do
    "$lean_exe" -DwarningAsError=true -o "$module.olean" "$module.lean"
done | tee actual.audit
cat > expected.audit <<'EXPECTED'
'Caffeine.ReplayRows.classification' depends on axioms: [propext, Quot.sound]
'Caffeine.ReplayRows.retire_exact' depends on axioms: [propext, Quot.sound]
'Caffeine.ReplayRows.retire_then_classify' depends on axioms: [propext, Classical.choice, Quot.sound]
'Caffeine.ReplayRows.lookup_exact' depends on axioms: [propext, Quot.sound]
'Caffeine.ReplayRows.retire_then_lookup' depends on axioms: [propext, Classical.choice, Quot.sound]
'Caffeine.GroundReplay.inspect_refines' depends on axioms: [propext, Classical.choice, Quot.sound]
'Caffeine.GroundReplay.classify_sound' depends on axioms: [propext, Quot.sound]
'Caffeine.GroundReplay.inspect_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Caffeine.GroundReplay.write_preserves_extensions' depends on axioms: [propext, Classical.choice]
'Caffeine.GroundReplay.assign_inspected_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Caffeine.DescendingRecipe.recipe_exact' depends on axioms: [propext, Quot.sound]
'Caffeine.DescendingRecipe.edge_wf' does not depend on any axioms
'Caffeine.DescendingRecipe.emitted_descends' depends on axioms: [propext, Classical.choice, Quot.sound]
'Caffeine.DescendingRecipe.missing_floor_equal_score' does not depend on any axioms
'Caffeine.ReplayBinding.shift_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Caffeine.ReplayBinding.shift_at_expression_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Caffeine.ReplayBinding.open_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Caffeine.ReplayBinding.shift_preserves_binding' depends on axioms: [propext, Classical.choice, Quot.sound]
'Caffeine.ReplayBinding.open_preserves_binding' depends on axioms: [propext, Classical.choice, Quot.sound]
'Caffeine.MatchCoverage.claim_refines' depends on axioms: [propext, Classical.choice, Quot.sound]
'Caffeine.MatchCoverage.first_missing_refines' depends on axioms: [propext, Classical.choice, Quot.sound]
'Caffeine.MatchCoverage.claim_extends' depends on axioms: [propext, Classical.choice, Quot.sound]
'Caffeine.MatchCoverage.complete_slots' depends on axioms: [propext, Classical.choice, Quot.sound]
EXPECTED
diff -u expected.audit actual.audit
echo 'Verified 5 row, 5 ground, 4 descent, 5 binding and 4 match contracts on native and both Wasm extraction targets'

cd "$work/source/kernel"
cp "$workspace/kernel/src/lib.rs" src/lib.rs
cp "$workspace/kernel/$rows" "$rows"
export CARGO_TARGET_DIR="$work/rust-tests"
cargo test --locked --offline -p caffeine-kernel

# A return of Unit on (p or q) with both variables unset would add an
# unjustified assignment. Exercise the actual production branch in the copy.
search=src/core/ground/search.rs
test "$(grep -Fc 'Some(_) => return Clause::NoAction,' "$search")" -eq 1
sed -i 's/Some(_) => return Clause::NoAction,/Some(_) => (),/' "$search"
control=two_unset_literals_and_budget_exhaustion_are_not_conflicts
if cargo test --locked --offline -p caffeine-kernel "$control" > "$work/mutation.log" 2>&1; then
    echo 'Expected the weakened search to fail the two-unset-literals control' >&2
    exit 1
fi
grep -F 'assertion failed: matches!(inspect(&problem.clauses[0], &assignment), Clause::NoAction)' \
    "$work/mutation.log"
echo 'Ground propagation mutation rejected at the expected assertion'
