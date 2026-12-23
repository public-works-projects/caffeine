# Sourced by discovery.sh with the matched CLI and isolated checker.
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
hnf = cut["hnf"]
assert hnf["pre_floor"] == "2/3" and hnf["floor"] == "0"
assert sorted(p["row"] for p in hnf["premises"]) == [0, 1]
assert all(p["direction"] == "upper" and p["coefficient"] == "1/3" for p in hnf["premises"])
assert cut["conclusion"]["text"] == "((x + y) <= 0)"
raw = json.loads(case["events"][origin["event"]].split(" ", 1)[1])
assert raw["terms"] == cut["terms"]
assert [x[1] for x in raw["terms"][raw["conclusion"]["atom"]][4][0][4]] == ["y", "x"]
source = open("examples/integer_cut.open.caf","rb").read()
def reveal(row):
    span = case["origin_spans"][row["assertion"]]
    return source[span["start"]:span["end"]].decode()
assert [reveal(row) for row in cut["rows"]] == ["a: 2*x + y = 1","b: x + 2*y = 1"]
assert all(row["binding"] == "equality_side" for row in cut["rows"])
rewrite, _, conflict = [e["data"] for e in case["typed_events"]]
assert reveal(rewrite) == "c: 4*x + 2*y >= 2"
assert "4 * x" in rewrite["before_text"] and "2 * x" in rewrite["after_text"]
assert conflict["rows"][-1]["text"] == cut["conclusion"]["text"]
assert "assertion" not in conflict["rows"][-1]
assert len(cut["rows"]) == 2 and all("coefficient" not in row for row in cut["rows"])
assert " by round " in reply["proposal"] and "false by lin " in reply["proposal"]
PY
expect_success "$caffeine_bin" prove examples/integer_cut.open.caf
replay integer_cut

# The watched literal produces a real derived bound in a satisfiable query.
expect_success "$caffeine_bin" inspect examples/derived_bound.open.caf --stage json
python3 -B - "$scratch/stdout" <<'PY'
import json, sys

reply = json.load(open(sys.argv[1]))
[case] = reply["cases"]
assert not reply["checked"] and not reply["proposal"]
assert case["solver_result"]["answer"] == "sat"
[bound] = [e["data"] for e in case["typed_events"] if e["data"]["kind"] == "derived_bound"]
assert bound["conclusion"]["text"] == "((x + (-6 * z)) >= 6)"
assert [r["coefficient"] for r in bound["rows"]] == ["1", "2"]
assert [r["assertion"] for r in bound["rows"]] == [0, 1]
assert all(r["binding"] == "normalized" and r["text"] for r in bound["rows"])
PY

# The matched fork suggests working. Every proof checks without it.
expect_success "$caffeine_bin" prove "$examples/polynomial.open.caf"
cmp "$scratch/stdout" examples/polynomial.caf
replay volume
for name in squareGap twoSquares squareStep squared; do
    expect_text "$scratch/stdout" "checked $name "
done
sed 's/show x\*y\*z >= 1/show x*y*z >= 2/' "$examples/polynomial.open.caf" >"$scratch/volume.caf"
expect_rejection "$caffeine_bin" prove "$scratch/volume.caf"

expect_success env -i PATH='' "$standalone" check --independent examples/euclidean.caf
for name in recompose signedPair range; do
    expect_text "$scratch/stdout" "checked $name "
done
# A wrong remainder invalidates the quotient certificate too.
sed 's/quotient(-17, -5, 4, 3)/quotient(-17, -5, 4, 2)/' examples/euclidean.caf >"$scratch/wrong.caf"
expect_rejection env -i PATH='' "$standalone" check --independent "$scratch/wrong.caf"
expect_text "$scratch/stderr" 'quotient and remainder do not match'
expect_success env -i PATH='' "$standalone" check --independent examples/signed_divisor.caf
expect_text "$scratch/stdout" 'checked negativeBound '
sed 's/neg: d < 0/neg: d <= 0/' examples/signed_divisor.caf >"$scratch/weak.caf"
expect_rejection env -i PATH='' "$standalone" check --independent "$scratch/weak.caf"
expect_text "$scratch/stderr" 'strict sign guard'

expect_success "$caffeine_bin" prove "$examples/conventions.open.caf"
cmp "$scratch/stdout" examples/conventions.caf
replay floorRange
sed 's/by trunc quotient/by floor quotient/' examples/conventions.caf >"$scratch/wrong.caf"
expect_rejection env -i PATH='' "$standalone" check --independent "$scratch/wrong.caf"
expect_text "$scratch/stderr" 'quotient and remainder do not match'

for example in euclidean signed_divisor; do
    expect_success "$caffeine_bin" prove "$examples/$example.open.caf"
    cmp "$scratch/stdout" "examples/$example.caf"
    if [[ $example == euclidean ]]; then
        replay sumBound
    else
        replay negativeBound
    fi
done
sed 's/remEuclid(y, 3) <= 6/remEuclid(y, 3) <= 5/' examples/euclidean.open.caf >"$scratch/too_strong.caf"
expect_rejection "$caffeine_bin" prove "$scratch/too_strong.caf"

expect_success "$caffeine_bin" prove "$examples/real.open.caf"
cmp "$scratch/stdout" examples/real.caf
expect_success env -i PATH='' "$standalone" check --independent examples/real.caf
expect_text "$scratch/stdout" 'checked positive '
sed 's/x - y >/x - y >=/' examples/real.caf >"$scratch/weak-real.caf"
expect_rejection env -i PATH='' "$standalone" check --independent "$scratch/weak-real.caf"
expect_text "$scratch/stderr" 'does not establish the stated conclusion'

expect_success "$caffeine_bin" prove "$examples/mixed.open.caf"
cmp "$scratch/stdout" examples/mixed.caf
expect_success env -i PATH='' "$standalone" check --independent examples/mixed.caf
expect_text "$scratch/stdout" 'checked wholeUnits '
sed 's/n >= -1/n >= 0/g' examples/mixed.caf >"$scratch/over-tight.caf"
expect_rejection env -i PATH='' "$standalone" check --independent "$scratch/over-tight.caf"
expect_text "$scratch/stderr" 'mixed arithmetic rule does not establish'

expect_success env -i PATH='' "$standalone" check --independent examples/mixed_cut.caf
expect_text "$scratch/stdout" 'checked adjustment '
sed 's/right 1 @guard/right 2 @guard/' examples/mixed_cut.caf >"$scratch/bad-split.caf"
expect_rejection env -i PATH='' "$standalone" check --independent "$scratch/bad-split.caf"
expect_text "$scratch/stderr" 'right split arm'

for name in mixed_cut real_square; do
    expect_success "$caffeine_bin" prove "$examples/$name.open.caf"
    cmp "$scratch/stdout" "examples/$name.caf"
    expect_success env -i PATH='' "$standalone" check --independent "examples/$name.caf"
done
sed 's/divReal(1.0, 4.0) working2/divReal(1.0, 2.0) working2/' examples/real_square.caf >"$scratch/bad-square.caf"
expect_rejection env -i PATH='' "$standalone" check --independent "$scratch/bad-square.caf"
