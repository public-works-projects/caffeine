#!/usr/bin/env bash
set -euo pipefail

# Run from the workspace after bash build-discovery.sh.
caffeine_bin=$(realpath "${CARGO_TARGET_DIR:-target}/discovery/caffeine")
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
examples="$scratch/examples"
mkdir -- "$examples"
cp -- examples/*.open.caf "$examples/"

fail() {
    printf 'discovery test failed: %s\n' "$*" >&2
    exit 1
}

show_output() {
    cat -- "$scratch/stdout" "$scratch/stderr" >&2
}

expect_text() {
    local path=$1 expected=$2
    if ! grep -F -- "$expected" "$path" >/dev/null; then
        cat -- "$path" >&2
        fail "$path lacks '$expected'"
    fi
}

expect_success() {
    if ! "$@" >"$scratch/stdout" 2>"$scratch/stderr"; then
        show_output
        fail "$*"
    fi
}

expect_rejection() {
    local status
    if "$@" >"$scratch/stdout" 2>"$scratch/stderr"; then
        show_output
        fail "unexpected success for $*"
    else
        status=$?
    fi
    if [[ $status -ne 1 ]]; then
        show_output
        fail "expected a diagnostic exit from $*, got $status"
    fi
    if [[ -s "$scratch/stdout" ]]; then
        show_output
        fail "rejected request wrote to stdout"
    fi
}

mkdir -- "$scratch/standalone"
cp -- "$caffeine_bin" "$scratch/standalone/caffeine"
standalone="$scratch/standalone/caffeine"

replay() {
    local theorem=$1
    shift
    cp -- "$scratch/stdout" "$scratch/proof.caf"
    expect_success env -i PATH='' "$standalone" check --independent "$scratch/proof.caf" "$@"
    expect_text "$scratch/stdout" "checked $theorem "
}

expect_rejection env -i PATH='' "$standalone" check --independent "$examples/twice.open.caf"
expect_text "$scratch/stderr" 'open goal'
expect_success "$caffeine_bin" prove "$examples/adjunction.open.caf"
replay alphaMonotone
expect_text "$scratch/stdout" 'checked unit '
expect_text "$scratch/stdout" 'axioms (transitive): reflM, toLeft, toRight, transL'

for example in twice evalAgree; do
    expect_success "$caffeine_bin" prove "$examples/$example.open.caf"
    if [[ $example == twice ]]; then
        cmp -- "$scratch/stdout" "examples/$example.caf"
    else
        test "$(grep -c '^[[:space:]]*use ' "$scratch/stdout")" -eq 14
    fi
    replay "$example"
done
expect_text "$scratch/stdout" 'axioms (transitive): none'

for variable in auto e; do
    expect_success "$caffeine_bin" prove "$examples/automatic.open.caf" --induct "$variable"
    replay evalAgree
done

sed -e 's/\<step\>/liftΩ/g' -e 's/\<twice\>/applyTwice/g' -e 's/\<f\>/mapΩ/g' \
    "$examples/twice.open.caf" >"$scratch/renamed.caf"
expect_success "$caffeine_bin" prove "$scratch/renamed.caf"
replay applyTwice
expect_text "$scratch/stdout" 'axioms (transitive): liftΩ'

# An omitted pattern may still be inferred by Z3.
sed '/trigger /d' "$examples/twice.open.caf" >"$scratch/inferred.caf"
expect_success "$caffeine_bin" prove "$scratch/inferred.caf"
replay twice
sed '/h: P(a)/d' "$examples/twice.open.caf" >"$scratch/no-seed.caf"
expect_rejection "$caffeine_bin" prove "$scratch/no-seed.caf"
expect_text "$scratch/stderr" 'open goal'

# An unsatisfiable query with no observed instantiations does not grant a proof.
cat >"$scratch/unsupported.caf" <<'CASE'
theorem product() {
    show 1 * 2 = 2
    close
}
CASE
expect_success "$caffeine_bin" inspect "$scratch/unsupported.caf" --stage search
expect_text "$scratch/stdout" 'Z3 thinks the goal follows'
expect_rejection "$caffeine_bin" prove "$scratch/unsupported.caf"
expect_text "$scratch/stderr" 'insufficient for independent replay'

# Checked files and ground-only proofs still work in a directory without a worker.
expect_success env -i PATH='' "$standalone" prove examples/evalAgree.caf
cmp "$scratch/stdout" examples/evalAgree.caf
expect_rejection env -i PATH='' "$standalone" prove "$examples/twice.open.caf"
expect_text "$scratch/stderr" 'worker'
printf '#!%s\nprintf "unsat\\n"\n' "$BASH" >"$scratch/standalone/caffeine-worker"
chmod +x "$scratch/standalone/caffeine-worker"
expect_rejection env -i PATH='' "$standalone" prove "$examples/twice.open.caf"
expect_text "$scratch/stderr" 'worker'
for file in "$examples"/*.caf; do
    cmp -- "examples/${file##*/}" "$file"
done
bash tests/inspection.sh "$caffeine_bin" "$scratch"
printf 'Caffeine discovery integration checks passed\n'
