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
# Solve an intermediate statement, reset permissions, then solve the
# remaining goal with a fresh search. Recheck both without a worker.
sed '/^    close$/i\    close P(f(a))\n    .\n    allow step' "$examples/twice.open.caf" >"$scratch/segments.caf"
expect_success env -i PATH='' "$standalone" check --independent examples/segments.caf
expect_success "$caffeine_bin" prove "$scratch/segments.caf"
expect_text "$scratch/stdout" 'use step(a)'
expect_text "$scratch/stdout" 'use step(f(a))'
replay twice
sed '/^    \.$/{n;d;}' "$scratch/segments.caf" >"$scratch/no-offer.caf"
expect_rejection "$caffeine_bin" prove "$scratch/no-offer.caf"
# A whole numeric claim must precede the recursive use. With both
# components available, recovery should need only the claim itself.
expect_success env -i PATH='' "$standalone" check --independent examples/count_up.caf
sed '/^        close 0 <= limit/d' examples/count_up.caf >"$scratch/no-decrease.caf"
expect_rejection env -i PATH='' "$standalone" check --independent "$scratch/no-decrease.caf"
expect_text "$scratch/stderr" 'whole decrease'
expect_success "$caffeine_bin" prove "$scratch/no-decrease.caf"
expect_text "$scratch/stdout" 'use countUp(i + 1, limit)'
replay countUp
# Restore the numeric call, its proof and one separately offered step.
sed -e '/^        arith smaller:/d' -e '/^        use countUp(/d' \
    -e 's/use step(i, limit)/allow step/' "$scratch/no-decrease.caf" >"$scratch/no-call.caf"
expect_success "$caffeine_bin" prove "$scratch/no-call.caf"
expect_text "$scratch/stdout" 'by norm'
expect_text "$scratch/stdout" 'close 0 <= limit - i and limit - (i + 1) < limit - i'
expect_text "$scratch/stdout" 'use countUp(i + 1, limit)'
expect_text "$scratch/stdout" 'use step(i, limit)'
replay countUp
# A disjunction supports two different recursive calls, one per arm.
sed '/^    if f(n) < n {$/,/^    }$/d' examples/choice.caf >"$scratch/no-split.caf"
expect_success "$caffeine_bin" prove "$scratch/no-split.caf"
cmp "$scratch/stdout" examples/choice.caf
replay go
sed '/^    use choice(n)$/d' "$scratch/no-split.caf" >"$scratch/no-choice.caf"
expect_rejection "$caffeine_bin" prove "$scratch/no-choice.caf"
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

# A single close covers all three proofs. The worker must still insert
# each line inside its own constructor arm and leave the shared close alone.
sed '/^            close$/d; $i\    close' "$examples/evalAgree.open.caf" >"$scratch/shared.caf"
expect_success "$caffeine_bin" prove "$scratch/shared.caf"
test "$(grep -c '^[[:space:]]*close$' "$scratch/stdout")" -eq 1
test "$(grep -c '^[[:space:]]*use ' "$scratch/stdout")" -eq 14
replay evalAgree
sed '/^            close$/d; $i\    close' examples/swap.caf >"$scratch/shared-match.caf"
expect_success env -i PATH='' "$standalone" check --independent "$scratch/shared-match.caf"
expect_text "$scratch/stdout" 'checked countdown '

# The negative case is real even with no else block in the submitted file.
cat >"$scratch/conditional.caf" <<'CASE'
sort A
predicate P(A)
predicate Q(A)
spec positive(x: A) { P(x) implies Q(x) }
postulate positive
spec negative(x: A) { not P(x) implies Q(x) }
postulate negative
spec byCases(x: A) { Q(x) }
proof byCases {
    allow negative
    if P(x) {
        use positive(x)
        close
    }
    close
}
CASE
expect_rejection env -i PATH='' "$standalone" check --independent "$scratch/conditional.caf"
expect_text "$scratch/stderr" 'case else: open goal'
expect_success "$caffeine_bin" prove "$scratch/conditional.caf"
expect_text "$scratch/stdout" 'else {'
expect_text "$scratch/stdout" 'use negative(x)'
replay byCases

# Neither later arm has enough information without the earlier failures.
cat >"$scratch/ordered.caf" <<'CASE'
sort A
predicate P(A)
predicate Q(A)
predicate R(A)
spec first(x: A) { P(x) implies R(x) }
postulate first
spec second(x: A) { (not P(x) and Q(x)) implies R(x) }
postulate second
spec last(x: A) { (not P(x) and not Q(x)) implies R(x) }
postulate last
spec ordered(x: A) { R(x) }
proof ordered {
    cases {
        P(x) { allow first }
        Q(x) { allow second }
        _ { allow last }
    }
    close
}
CASE
expect_rejection env -i PATH='' "$standalone" check --independent "$scratch/ordered.caf"
expect_text "$scratch/stderr" 'case 1: open goal'
expect_success "$caffeine_bin" prove "$scratch/ordered.caf"
for rule in first second last; do
    expect_text "$scratch/stdout" "use $rule(x)"
done
replay ordered

# A comparison supplies a positive fact per outcome, even in reverse order.
cat >"$scratch/comparison.caf" <<'CASE'
predicate R(Int)
spec below(x: Int) { x < 0 implies R(x) }
postulate below
spec same(x: Int) { x = 0 implies R(x) }
postulate same
spec above(x: Int) { 0 < x implies R(x) }
postulate above
spec sign(x: Int) { R(x) }
proof sign {
    match compare(x, 0) {
        Greater {
            allow above
        }
        Equal {
            allow same
        }
        Less {
            allow below
        }
    }
    close
}
CASE
expect_rejection env -i PATH='' "$standalone" check --independent "$scratch/comparison.caf"
expect_text "$scratch/stderr" 'case Greater: open goal'
expect_success "$caffeine_bin" prove "$scratch/comparison.caf"
expect_text "$scratch/stdout" 'use above(x)'
expect_text "$scratch/stdout" 'use same('
expect_text "$scratch/stdout" 'use below(x)'
replay sign

expect_success "$caffeine_bin" inspect "$examples/automatic.open.caf" --induct auto --stage json
python3 -B - "$scratch/stdout" <<'CHECK_SCAFFOLD'
import json, sys
with open(sys.argv[1]) as stream:
    report = json.load(stream)
trace = report["trace"]
assert trace["steps"][0]["kind"] == "scaffold" and trace["base"]["kind"] == "scaffold"
source = trace["base"]["source"].encode()
assert b"induction e" in source
for edit in trace["edits"]:
    at = edit["inserted"]["start"]
    source = source[:at] + edit["text"].encode() + source[at:]
assert source.decode() == report["proposal"]
CHECK_SCAFFOLD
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

# Keep solver provenance separate from the independent proof check.
expect_success "$caffeine_bin" inspect "$examples/arithmetic.open.caf" --stage json
python3 -B - "$scratch/stdout" <<'PY'
import json
import sys

with open(sys.argv[1]) as stream:
    reply = json.load(stream)
case, = reply["cases"]
steps = reply["trace"]["steps"]
solver, = [s for s in steps if s["kind"] == "solver"]
assert solver["output"] == case["solver_result"] and solver["case"] == 0
count = solver["cost"]["work"]["rlimit_count"]
assert count > 0 and f"(:rlimit-count {count})" in case["statistics"]
assert any(s["kind"] == "proposal_replay" and s["outcome"] == "checked" for s in steps)
choice = reply["trace"]["edits"][0]["lines"][0]["choice"]
assert steps[choice]["kind"] == "arithmetic" and steps[choice]["outcome"] == "accepted"
origin = case["arithmetic_origin"]
assert not reply["checked"] and not case["checked"]
assert origin["kind"] == "solver"
index = origin["event"]
assert case["event_kinds"][index] == "arithmetic"
assert case["observations"][index].startswith("Linear conflict")
event = json.loads(case["events"][index].split(" ", 1)[1])
assert event["kind"] == "linear_conflict"
typed = next(e["data"] for e in case["typed_events"] if e["index"] == index)
assert [(r["coefficient"], case["origins"][r["assertion"]]) for r in typed["rows"]] == [
    ("1", "Negated goal"), ("1", "Premise hx"), ("2", "Premise hy"),
]
assert all(r["binding"] == "normalized" for r in typed["rows"])
assert all("assertion" not in r for r in event["rows"])
assert sorted(row["coefficient"] for row in event["rows"]) == ["1", "1", "2"]
assert case["lines"] == ["arith working1: false by lin 1 @goal, 1 hx, 2 hy"]
assert reply["proposal"] == open("examples/arithmetic.caf").read().split("\n\nspec parity")[0] + "\n"
PY
expect_success "$caffeine_bin" prove "$examples/arithmetic.open.caf"
replay weighted
sed 's/6\*z + 6/6*z + 7/' "$examples/arithmetic.open.caf" >"$scratch/stronger.caf"
expect_rejection "$caffeine_bin" prove "$scratch/stronger.caf"
expect_success env -i PATH='' "$standalone" check --independent examples/arithmetic.caf
expect_text "$scratch/stdout" 'checked cancel '

# An assertion rewritten to false still needs two rounds and a sum.
expect_success "$caffeine_bin" inspect examples/parity.open.caf --stage json
python3 - "$scratch/stdout" <<'PY'
import json, sys

reply = json.load(open(sys.argv[1]))
[case] = reply["cases"]
assert not reply["checked"] and case["solver_result"]["answer"] == "unsat"
origin = case["arithmetic_origin"]
assert origin["kind"] == "solver"
[step] = [e["data"] for e in case["typed_events"] if e["index"] == origin["event"]]
assert step["kind"] == "rewrite" and case["origins"][step["assertion"]] == "Premise odd"
assert step["terms"][1] == ["app", "false", 257, "Bool", []]
assert case["observations"][origin["event"]].startswith("Integer rewrite")
assert reply["proposal"].count("by round odd 2") == 2
assert "false by lin 1 working1, 1 working2" in reply["proposal"]
PY
expect_success "$caffeine_bin" prove examples/parity.open.caf
replay parity

# A classic integer cut gives support, never implicit multipliers.
expect_success "$caffeine_bin" inspect examples/integer_cut.open.caf --stage json
python3 - "$scratch/stdout" <<'PY'
import json, sys

reply = json.load(open(sys.argv[1]))
[case] = reply["cases"]
assert not reply["checked"] and case["solver_result"]["answer"] == "unsat"
origin = case["arithmetic_origin"]
assert origin["kind"] == "solver"
[cut] = [e["data"] for e in case["typed_events"] if e["index"] == origin["event"]]
assert cut["kind"] == "integer_cut"
assert len(cut["rows"]) == 2 and all("coefficient" not in row for row in cut["rows"])
assert " by round " in reply["proposal"] and "false by lin " in reply["proposal"]
PY
expect_success "$caffeine_bin" prove examples/integer_cut.open.caf
replay integer_cut

# An offered sort scheme stays schematic. Its ground specialization can
# guide discovery, but an erased proof remains open without a source use.
expect_success env -i PATH='' "$standalone" check --independent examples/polymorphic.caf
expect_text "$scratch/stdout" 'checked boolean '
sed '/use id\[Int\](n)/d' examples/polymorphic.caf >"$scratch/scheme.caf"
expect_rejection env -i PATH='' "$standalone" check --independent "$scratch/scheme.caf" integer
expect_success "$caffeine_bin" inspect "$scratch/scheme.caf" --stage json
python3 - "$scratch/stdout" <<'PY'
import json, sys

reply = json.load(open(sys.argv[1]))
assert reply["checked"] is False
case = next(c for c in reply["cases"] if c["theorem"] == "integer")
assert case["solver_result"]["answer"] == "unsat"
assert reply["proposal"] == open("examples/polymorphic.caf").read()
[use] = [item for step in reply["trace"]["steps"] if step["kind"] == "hint_candidates"
         for item in step["input"]["candidates"] if item["fact"] == "id"]
assert use["lines"] == ["use id[Int](n)"]
assert [case["event_kinds"][i] for i in use["event_indices"]] == ["specialize", "requested"]
PY
expect_success "$caffeine_bin" prove "$scratch/scheme.caf"
cmp "$scratch/stdout" examples/polymorphic.caf
cp "$scratch/stdout" "$scratch/reconstructed.caf"
expect_success env -i PATH='' "$standalone" check --independent "$scratch/reconstructed.caf"
expect_text "$scratch/stdout" 'checked boolean '

# R-SORT-02. Exercise the actual fork with a cycle through an applied list.
expect_success env -i PATH='' "$standalone" check --independent examples/rose.caf
expect_text "$scratch/stdout" 'checked forestIdentity '
cat >"$scratch/tree.caf" <<'CASE'
data List[A] = Nil | Cons(A, List[A])
data Tree = Node(List[Tree])
spec finite(t: Tree) { not (t = Node(Cons[Tree](t, Nil[Tree]))) }
proof finite { close }
spec leaf(t: Tree) { not (t = Node(Nil[Tree])) }
proof leaf { close }
CASE
expect_success "$caffeine_bin" inspect "$scratch/tree.caf" --stage json
python3 - "$scratch/stdout" <<'PY'
import json, sys

reply = json.load(open(sys.argv[1]))
finite, leaf = reply["cases"]
assert finite["checked"] and not leaf["checked"]
# Checked cases skip search. worker/tests/sorts.rs separately submits
# the checked cycle to the fork and reopens its captures.
assert finite["solver_result"] is None
assert leaf["solver_result"]["answer"] == "sat"
for case in (finite, leaf):
    assert case["smt"].count("(declare-datatypes") == 2
    assert "List[Tree]" in case["query"]
PY

# An unsatisfiable query with no observed instantiations does not grant a proof.
cat >"$scratch/unsupported.caf" <<'CASE'
spec product() {
    show forall n: Int. n + 1 > n
}
proof product {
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
