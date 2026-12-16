#!/usr/bin/env bash
# Usage: fetch-wasmtime.sh TARGET
# Downloads wasmtime's C API into compiler/grain/wasmtime, where the grain build links it.
# TARGET is one of x86_64-linux, aarch64-linux, x86_64-musl, aarch64-musl, x86_64-macos,
# aarch64-macos, x86_64-mingw.
set -euo pipefail

version=v51.0.1
target="$1"
destination="$(cd "$(dirname "$0")/.." && pwd)/compiler/grain/wasmtime"
name="wasmtime-$version-$target-c-api"
work="$(mktemp -d)"

case "$target" in
  *mingw*) archive="$name.zip" ;;
  *) archive="$name.tar.xz" ;;
esac

curl -sSfL -o "$work/$archive" \
  "https://github.com/bytecodealliance/wasmtime/releases/download/$version/$archive"
case "$archive" in
  *.zip) "$(cygpath "$SYSTEMROOT")/System32/tar.exe" -xf "$work/$archive" -C "$work" ;;
  *) tar -xJf "$work/$archive" -C "$work" ;;
esac

rm -rf "$destination"
mkdir -p "$destination/lib"
cp -R "$work/$name/include" "$destination/include"
cp "$work/$name/lib/libwasmtime.a" "$destination/lib/"
rm -rf "$work"
echo "wasmtime $version ($target) in $destination"
