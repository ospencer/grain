#!/usr/bin/env bash
# Usage: stdlib-tests.sh path/to/grain
# Runs compiler/test/stdlib through the given binary, as compiler/test/suites/stdlib.re does.
set -uo pipefail

grain="$(cd "$(dirname "$1")" && pwd)/$(basename "$1")"
tests="$(cd "$(dirname "$0")/../compiler/test" && pwd)"
work="$(mktemp -d)"
export XDG_CACHE_HOME="$work/cache"
export LOCALAPPDATA="$work/cache"

cp -R "$tests/test-data" "$work/test-data"

failures=0
cd "$tests"
for test in stdlib/*.test.gr stdlib/*/*.test.gr; do
  case "$test" in
    stdlib/fs.test.gr) continue ;;
    stdlib/wasi/process.test.gr) expected=5 ;;
    *) expected=0 ;;
  esac
  "$grain" --release --target-dir="$work/target" -I test-libs \
    --dir=/test/test-data="$work/test-data" "$test" > "$work/output" 2>&1
  status=$?
  if [ "$status" -ne "$expected" ]; then
    echo "FAIL $test (exit $status, expected $expected)"
    cat "$work/output"
    failures=$((failures + 1))
  else
    echo "ok   $test"
  fi
done

[ "$failures" -eq 0 ]
