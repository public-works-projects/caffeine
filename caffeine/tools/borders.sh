#!/usr/bin/env bash
# What is trusted uses only what is trusted, and nothing from outside. No
# shipped build has the propagator that tests can make refuse.
set -euo pipefail
cd "$(dirname "$0")/.."
for file in trusted/*/Cargo.toml; do
    if sed -n '/^\[.*dependencies/,/^$/p' "$file" | grep -v '^\[' | grep . |
        grep -vE '^caffeine-[a-z]+ = \{ path = "\.\./[a-z]+"(, features = \["deaf"\])? \}$'; then
        echo "$file: a trusted crate depends on this" >&2
        exit 1
    fi
done
for crate in view harness; do
    used=$(cargo tree --offline --locked -p "caffeine-$crate" -e normal,features)
    grep -q 'caffeine-propagator' <<<"$used"
    if grep '"deaf"' <<<"$used"; then
        echo "caffeine-$crate would ship the test hook" >&2
        exit 1
    fi
done
