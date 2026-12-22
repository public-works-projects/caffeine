#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
# Both binaries must agree on the exact sources, lockfile and native configuration.
CAFFEINE_BUILD_ID=$(
  {
    git -C .. ls-files -z -- caffeine src scripts cmake CMakeLists.txt |
      (cd .. && xargs -0 sha256sum)
    rustc -vV
    cargo --version
    cmake --version
    "${CC:-cc}" --version
    printf "%s\n" "${CFLAGS:-}" "${NIX_CFLAGS_COMPILE:-}" "${LDFLAGS:-}"
    "${CXX:-c++}" --version
    printf '%s\n' "${CAFFEINE_Z3_CONFIG:-Release}" "${CXXFLAGS:-}" "${RUSTFLAGS:-}" "${CXX:-}" "${CC:-}"
  } | sha256sum | cut -d' ' -f1
)
export CAFFEINE_BUILD_ID
cargo build --locked -p caffeine-front -p caffeine-worker
target=${CARGO_TARGET_DIR:-target}
mkdir -p "$target/discovery"
cp "$target/debug/caffeine" "$target/debug/caffeine-worker" "$target/discovery/"
printf 'Caffeine discovery build %s\n' "$CAFFEINE_BUILD_ID"
if [[ ${1:-} == --test ]]; then
    cargo test --locked -p caffeine-worker --test sorts -- --ignored
fi
