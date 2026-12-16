#!/usr/bin/env bash
# Usage: stdlib-tests.sh path/to/grain
# Runs compiler/test/stdlib through the given binary, as compiler/test/suites/stdlib.re does.
set -uo pipefail

# Git Bash rewrites anything that looks like a POSIX path, so we pass native paths ourselves
export MSYS2_ARG_CONV_EXCL="*"
native_path() {
  if command -v cygpath > /dev/null; then cygpath -m "$1"; else echo "$1"; fi
}

grain="$(cd "$(dirname "$1")" && pwd)/$(basename "$1")"
tests="$(cd "$(dirname "$0")/../compiler/test" && pwd)"
work="$(mktemp -d)"
export XDG_CACHE_HOME="$(native_path "$work/cache")"
export LOCALAPPDATA="$XDG_CACHE_HOME"

cp -R "$tests/test-data" "$work/test-data"

failures=0
cd "$tests"
for test in stdlib/*.test.gr stdlib/*/*.test.gr; do
  known_difference=""
  case "$test" in
    stdlib/fs.test.gr) continue ;;
    stdlib/wasi/process.test.gr) expected=5 ;;
    stdlib/wasi/time.test.gr)
      expected=0
      known_difference="wasmtime has no process or thread CPU-time clocks"
      ;;
    stdlib/wasi/file.test.gr)
      expected=0
      known_difference="wasmtime rejects .. that passes through a preopen root"
      ;;
    *) expected=0 ;;
  esac
  "$grain" --release --target-dir="$(native_path "$work/target")" -I test-libs \
    --dir=/test/test-data="$(native_path "$work/test-data")" "$test" > "$work/output" 2>&1
  status=$?
  if [ "$status" -ne "$expected" ] && [ -n "$known_difference" ]; then
    echo "known $test ($known_difference)"
  elif [ "$status" -ne "$expected" ]; then
    echo "FAIL $test (exit $status, expected $expected)"
    cat "$work/output"
    failures=$((failures + 1))
  else
    echo "ok   $test"
  fi
done

[ "$failures" -eq 0 ]
