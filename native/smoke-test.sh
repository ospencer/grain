#!/usr/bin/env bash
# Usage: smoke-test.sh path/to/grain
set -euo pipefail

# Git Bash rewrites anything that looks like a POSIX path, so we pass native paths ourselves
export MSYS2_ARG_CONV_EXCL="*"
native_path() {
  if command -v cygpath > /dev/null; then cygpath -m "$1"; else echo "$1"; fi
}

grain="$(cd "$(dirname "$1")" && pwd)/$(basename "$1")"
work="$(mktemp -d)"
cd "$work"
export XDG_CACHE_HOME="$(native_path "$work/cache")"
export LOCALAPPDATA="$XDG_CACHE_HOME"

fail() {
  echo "FAIL: $*" >&2
  exit 1
}

expect_output() {
  local expected="$1"
  shift
  local actual
  actual="$("$@" | tr -d '\r')"
  [ "$actual" = "$expected" ] || fail "$* printed:
$actual
expected:
$expected"
}

"$grain" --version

cat > hello.gr <<'GRAIN'
module Hello

from "@std/list" include List
from "@std/map" include Map
from "@std/string" include String
from "@std/wasi/process" include Process

/**
 * Doubles a number.
 *
 * @param x: The number to double
 * @returns Twice the number
 */
provide let double = x => x * 2

let counts = Map.fromList([("one", 1), ("two", 2)])

print(List.map(double, [1, 2, 3]))
print(String.toAsciiUppercase("native"))
print(Map.get("two", counts))
match (Process.argv()) {
  Ok(args) => print(args[1]),
  Err(_) => print("no args"),
}
GRAIN

expected='[2, 4, 6]
NATIVE
Some(2)
first'

expect_output "$expected" "$grain" hello.gr -- first second
expect_output "$expected" "$grain" hello.gr -- first second

"$grain" compile --release hello.gr -o hello.wasm
[ -f hello.wasm ] || fail "compile did not write hello.wasm"
expect_output "$expected" "$grain" run hello.wasm -- first

"$grain" format hello.gr -o formatted.gr
cmp hello.gr formatted.gr || fail "format changed an already formatted file"

"$grain" doc hello.gr -o hello.md
grep -q "Doubles a number" hello.md || fail "doc output is missing the docblock"

printf 'module Broken\nlet x = \n' > broken.gr
if "$grain" compile broken.gr 2> broken.err; then
  fail "a syntax error compiled successfully"
fi
grep -q "Error" broken.err || fail "no error reported for a syntax error"

echo "smoke test passed"
