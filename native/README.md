# Native distribution

`grain` is a single native executable: the compiler, formatter, doc generator,
LSP and CLI in one binary, with the standard library embedded in it. On first
use it unpacks the stdlib into the user cache directory
(`$XDG_CACHE_HOME/grain`, `~/Library/Caches/grain`, or `%LOCALAPPDATA%\grain`),
keyed by a digest of its contents. A `stdlib` directory next to the binary, or
`../lib/grain/stdlib`, takes precedence, as do `--stdlib` and `GRAIN_STDLIB`.

`grain run` and `grain <file>` execute WebAssembly with an embedded
[wasmtime](https://wasmtime.dev), linked from its prebuilt C API
(`native/fetch-wasmtime.sh <target>` puts it in `compiler/grain/wasmtime`,
or point `GRAIN_WASMTIME` at one). A build without it falls back to Node.js
22.13+ on `PATH`. Wasmtime's WASI differs from Node's in two ways the stdlib
tests notice: it has no process or thread CPU-time clocks, and it refuses a
path whose `..` passes through a preopened directory's root.

The binary is built from `compiler/grain`. Its dune rule embeds whatever
directory `GRAIN_STDLIB` points at during the build, which esy sets for you.

## Linux

Linux binaries are statically linked against musl, so they run on any
distribution:

```sh
native/build-linux.sh        # writes dist/grain-linux-<arch>
native/smoke-test.sh dist/grain-linux-x86_64
native/stdlib-tests.sh dist/grain-linux-x86_64
```

The build runs in the image from `Dockerfile.linux` (Alpine plus opam), with
podman or docker, and links wasmtime's musl C API. Alpine stays on 3.22: musl 1.2.6 rejects the OCaml 5 runtime's
signal stack on CPUs with AMX, which kills the binary at startup.

## macOS and Windows

These build with esy as usual (`npm run compiler build`) after
`native/fetch-wasmtime.sh`; the binary is
`grain/main.exe` in esy's target directory. macOS binaries link only against
system libraries, and the MinGW build links libstdc++ and libpthread statically.

## CI

`.github/workflows/native-dist.yml` builds all five targets, checks that no
non-system libraries are linked, runs the smoke test and the stdlib tests on
each binary, and publishes them to a `native-prototype` release in the same
`grain-<target>.tar.gz` / `.zip` layout the pkg-based release uses.
