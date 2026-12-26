#!/usr/bin/env bash
# What is trusted uses only what is trusted, and nothing from outside. No
# shipped build has the propagator that tests can make refuse.
set -euo pipefail
cd "$(dirname "$0")/.."
tree() { cargo tree --offline --locked --target all "$@"; }
for crate in trusted/*/; do
    used=$(tree --manifest-path "$crate/Cargo.toml" -e all --prefix none)
    if grep -vE "^caffeine-[a-z]+ (v[^ ]+ \($PWD/trusted/[a-z]+\)|feature \"(default|deaf)\")( \(\*\))?$" <<<"$used"; then
        echo "$crate: a trusted crate depends on this" >&2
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
