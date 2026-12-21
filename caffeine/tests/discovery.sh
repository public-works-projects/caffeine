#!/usr/bin/env bash
set -euo pipefail

# Run from the workspace after bash build-discovery.sh.
caffeine_bin=$(realpath "${CARGO_TARGET_DIR:-target}/discovery/caffeine")
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
examples="$scratch/examples"
mkdir -- "$examples"
cp -- examples/discovery/{adjunction,agreement,twice}.caf "$examples/"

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

expect_rejection env -i PATH='' "$standalone" check --independent "$examples/twice.caf"
expect_text "$scratch/stderr" 'auto'

expect_success "$caffeine_bin" prove "$examples/adjunction.caf"
replay alphaMonotone
expect_text "$scratch/stdout" 'checked unit '
expect_text "$scratch/stdout" 'axioms (transitive): reflM, toLeft, toRight, transL'

expect_success "$caffeine_bin" prove "$examples/agreement.caf"
replay evalAgree
expect_text "$scratch/stdout" 'axioms (transitive): none'

# Build the induction skeleton from a single source hole.
sed '/^[[:space:]]*proof {/,$d' "$examples/agreement.caf" >"$scratch/induct.caf"
printf '    auto\n}\n' >>"$scratch/induct.caf"
expect_success "$caffeine_bin" prove "$scratch/induct.caf" evalAgree --induct e
replay evalAgree

expect_success "$caffeine_bin" prove "$examples/twice.caf"
replay twice

# Explicit lemma selection and the trigger survive front-end parsing and lower
# to the same proof problem after names containing Unicode pass through Z3.
sed -e 's/search { trigger/search { use step trigger/' \
    -e 's/\<step\>/liftΩ/g' -e 's/\<twice\>/applyTwice/g' -e 's/\<f\>/mapΩ/g' \
    "$examples/twice.caf" >"$scratch/renamed.caf"
expect_success "$caffeine_bin" prove "$scratch/renamed.caf"
replay applyTwice
expect_text "$scratch/stdout" 'axioms (transitive): liftΩ'

expect_success "$caffeine_bin" inspect "$examples/twice.caf" twice --stage core
expect_text "$scratch/stdout" 'P(f(f(a)))'
expect_success "$caffeine_bin" inspect "$examples/twice.caf" twice --stage query
expect_text "$scratch/stdout" 'trigger'
expect_text "$scratch/stdout" 'P(f(f(a)))'
expect_success "$caffeine_bin" inspect "$examples/twice.caf" twice --stage preprocessing
expect_text "$scratch/stdout" 'snapshot (reduced'
expect_text "$scratch/stdout" ' or '
expect_text "$scratch/stdout" '@qid(step)'
expect_success "$caffeine_bin" inspect "$examples/twice.caf" twice --stage search
expect_text "$scratch/stdout" 'unsat'
expect_text "$scratch/stdout" 'requested step(a)'
expect_text "$scratch/stdout" 'requested step(f(a))'
expect_success "$caffeine_bin" inspect "$examples/twice.caf" twice --stage reconstruction
expect_text "$scratch/stdout" 'step('
expect_success "$caffeine_bin" inspect "$examples/twice.caf" twice --stage proof
replay twice

# Search failure and reconstruction failure each leave the source incomplete.
sed 's/ requires h: P(a)//' "$examples/twice.caf" >"$scratch/no-seed.caf"
expect_rejection "$caffeine_bin" prove "$scratch/no-seed.caf"
expect_text "$scratch/stderr" 'Obligation remains open'
sed 's/search { trigger/search { use missingLemma trigger/' "$examples/twice.caf" >"$scratch/missing-lemma.caf"
expect_rejection "$caffeine_bin" prove "$scratch/missing-lemma.caf"
expect_text "$scratch/stderr" 'missingLemma'

sed -e '/^theorem/i axiom irrelevant(x: A) { x = x }' \
    -e 's/search { trigger step(x) on P(x) }/search { use irrelevant }/' \
    "$examples/twice.caf" >"$scratch/wrong-lemma.caf"
expect_rejection "$caffeine_bin" prove "$scratch/wrong-lemma.caf"

cat >"$scratch/unsupported.caf" <<'CASE'
sort A
predicate P(A)
axiom falsePremise() { false }

theorem fromFalse(a: A) {
    show P(a)
    auto
}
CASE
expect_success "$caffeine_bin" inspect "$scratch/unsupported.caf" fromFalse --stage search
expect_text "$scratch/stdout" 'unsat'
expect_rejection "$caffeine_bin" prove "$scratch/unsupported.caf"
expect_text "$scratch/stderr" 'reconstruction gap'

expect_rejection env -i PATH='' "$standalone" prove "$examples/twice.caf"
expect_text "$scratch/stderr" 'worker'

# An apparent verdict on process stdout cannot substitute for a response on
# the dedicated worker channel.
printf '#!%s\nprintf "unsat\\n"\n' "$BASH" >"$scratch/standalone/caffeine-worker"
chmod +x "$scratch/standalone/caffeine-worker"
expect_rejection env -i PATH='' "$standalone" prove "$examples/twice.caf"
expect_text "$scratch/stderr" 'worker'

for example in adjunction agreement twice; do
    cmp -- "examples/discovery/$example.caf" "$examples/$example.caf"
done

bash tests/inspection.sh "$caffeine_bin" "$scratch"
printf 'Caffeine discovery integration checks passed\n'
