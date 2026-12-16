#!/bin/sh
# Runs inside the image from Dockerfile.linux, with the repository at /src and output at /out.
set -eu

mkdir -p /tmp/build
tar -C /src \
  --exclude=compiler/_esy --exclude=compiler/_build --exclude=compiler/target \
  --exclude=compiler/node_modules --exclude=stdlib/target \
  -cf - compiler stdlib | tar -C /tmp/build -xf -

cd /tmp/build/compiler
GRAIN_STDLIB=/tmp/build/stdlib opam exec -- dune build --root . grain/main.exe

install -m 755 _build/default/grain/main.exe "/out/grain-linux-$(uname -m)"
strip "/out/grain-linux-$(uname -m)"
