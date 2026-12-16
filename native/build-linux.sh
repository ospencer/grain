#!/bin/sh
# Builds a statically linked grain binary for the host architecture into dist/.
set -eu

repo=$(cd "$(dirname "$0")/.." && pwd)
engine=${CONTAINER_ENGINE:-$(command -v podman || command -v docker)}

if [ -z "${GRAIN_IMAGE_PREBUILT:-}" ]; then
  "$engine" build -t grain-linux-static -f "$repo/native/Dockerfile.linux" "$repo/native"
fi

mkdir -p "$repo/dist"
case "$engine" in
  *podman) user_flags="--userns=keep-id --security-opt label=disable" ;;
  *) user_flags="" && chmod a+w "$repo/dist" ;;
esac

"$engine" run --rm $user_flags \
  -v "$repo:/src:ro" -v "$repo/dist:/out" \
  grain-linux-static sh /src/native/build-in-container.sh
