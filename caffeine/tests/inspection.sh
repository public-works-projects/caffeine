#!/usr/bin/env bash
set -euo pipefail
cli=$1
scratch=$2
example=examples
"$cli" inspect "$example/automatic.open.caf" --stage search --rlimit 5000 >"$scratch/plain"
grep -Fq 'Z3 could not decide' "$scratch/plain"
grep -Fq 'agree(e, s, t)' "$scratch/plain"
grep -Fiq 'definition' "$scratch/plain"
if grep -Fq 'CF-00' "$scratch/plain"; then exit 1; fi

"$cli" inspect "$example/twice.open.caf" --stage all >"$scratch/all"
for stage in '[Parsed]' '[Asserted]' '[Returned]' 'trigger P(x)' '[Query]' \
    'Requested · step(a)' 'Already satisfied · step(f(f(a)))' 'use step(f(a))'; do
    grep -Fq "$stage" "$scratch/all"
done

"$cli" inspect "$example/evalAgree.open.caf" --stage json >"$scratch/observed"
for event in 'requested (eval_VarRef' 'requested (eval_Numeral' 'requested (eval_Binary' \
    'requested (agree_backward' 'requested (agree_forward' '"ordered":'; do
    grep -Fq "$event" "$scratch/observed"
done
"$cli" inspect "$example/adjunction.open.caf" --stage json >>"$scratch/observed"
if grep -Eq '"compact(_error)?":' "$scratch/observed"; then
    echo 'Unexpected compact snapshot field' >&2
    exit 1
fi
python3 -B - "$scratch/observed" <<'PY'
import json
import sys

with open(sys.argv[1]) as stream:
    for line in stream:
        reply = json.loads(line)
        for group in reply["groups"]:
            assert group["error"] is None, group
        for case in reply["cases"]:
            captures = case["snapshots"]
            assert [s["name"] for s in captures] == ["Parsed", "Asserted", "Returned"]
            for snapshot in captures:
                assert "error" not in snapshot and snapshot["ordered"], snapshot
PY
test "$(grep -Fo 'Z3 thinks the goal follows' "$scratch/observed" | wc -l)" -eq 5
"$cli" inspect "$example/twice.open.caf" --stage search --rlimit 1 >"$scratch/limited"
grep -Fq 'Z3 could not decide' "$scratch/limited"
if "$cli" prove "$example/twice.open.caf" --rlimit 1 >"$scratch/rejected" 2>"$scratch/reason"; then
    exit 1
fi
test ! -s "$scratch/rejected"
grep -Fq 'remains open' "$scratch/reason"

if grep -Eq '\(assert |\(declare-|requested \(|batch \(' "$scratch/all"; then
    echo 'Unexpected raw solver notation in the default inspection path' >&2
    exit 1
fi
"$cli" inspect "$example/twice.open.caf" --stage smt >"$scratch/smt"
grep -Fq ':pattern ((P x)) :qid step' "$scratch/smt"
python3 -B tests/copies.py "$cli"
