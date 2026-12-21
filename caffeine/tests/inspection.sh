#!/usr/bin/env bash
set -euo pipefail
cli=$1
scratch=$2
example=examples/discovery
"$cli" inspect "$example/automatic.caf" --stage search >"$scratch/plain"
grep -Fq 'Z3 sat (run 1)' "$scratch/plain"
grep -Fq 'abstract query only' "$scratch/plain"
"$cli" prove "$example/automatic.caf" --induct auto >"$scratch/inferred.caf"
env -i PATH='' "$scratch/standalone/caffeine" check --independent "$scratch/inferred.caf" >"$scratch/report"
grep -Fq 'checked evalAgree' "$scratch/report"
"$cli" inspect "$example/adjunction.caf" --stage all >"$scratch/all"
for stage in core query preprocessing search reconstruction proof; do
    grep -Fxq "[$stage]" "$scratch/all"
done
grep -Fq 'checked unit  [independent]' "$scratch/all"
grep -Fq 'checked alphaMonotone  [independent]' "$scratch/all"
"$cli" inspect "$example/twice.caf" --stage search --rlimit 1 >"$scratch/limited"
grep -Fq 'Z3 unknown' "$scratch/limited"
if "$cli" prove "$example/twice.caf" --rlimit 1 >"$scratch/rejected" 2>"$scratch/reason"; then
    exit 1
fi
test ! -s "$scratch/rejected"
grep -Fq 'Obligation remains open' "$scratch/reason"
