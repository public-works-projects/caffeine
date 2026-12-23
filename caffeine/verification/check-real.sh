#!/usr/bin/env bash
# Keep standard Rat dependencies local to R-ARITH-07 and R-ARITH-08. The Int audit
# separately requires at most propext.
set -euo pipefail
mkdir -p "$out/Arithmetic/RealRules"
for unit in Order Relations Linear; do
    lean -DwarningAsError=true -o "$out/Arithmetic/RealRules/$unit.olean" \
        "Arithmetic/RealRules/$unit.lean"
done

audit() {
    local unit="$1" count="$2" file="Arithmetic/$1.lean"
    local namespace="${3:-$unit}"
    local records="$out/$1.audit"
    # Lean may wrap the set of axioms onto a continuation line.
    lean -DwarningAsError=true -o "$out/Arithmetic/$unit.olean" "$file" |
        awk '/^ / {sub(/^ +/, ""); printf " %s", $0; next}
             {if (NR > 1) print ""; printf "%s", $0}
             END {if (NR) print ""}' > "$records"
    cat "$records"
    test "$(grep -c '^#print axioms ' "$file")" -eq "$count"
    test "$(wc -l < "$records")" -eq "$count"
    test "$(cut -d"'" -f2 "$records" | sort -u | wc -l)" -eq "$count"
    if grep -Ev "^'Caffeine\.Arithmetic\.$namespace\.[A-Za-z0-9_.]+' (does not depend on any axioms|depends on axioms: \[propext(, Classical\.choice, Quot\.sound|, Quot\.sound)?\])$" "$records"; then
        exit 1
    fi
}

audit Rational 26
audit RealRules 33
audit RealSparse 18
audit RealDivision 9
audit Mixed 24
audit MixedExtras 12 Mixed
audit Word 41
