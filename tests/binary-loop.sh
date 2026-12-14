#!/usr/bin/env bash
# Run at repository root after building lcc, LCC.X86.Binary.Check and LCC.X86.Binary.Loop.
set -euo pipefail
lcc=${LCC:-.lake/build/bin/lcc}
runtime=${RUNTIME:-../runtime}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

lake env lean tests/BinaryLoop.lean
pairs=()
for src in tests/c/{01,02,03,04}_*.c tests/binary/negative.c; do
  path="$work/${src##*/}"
  "$lcc" -stdlib "$runtime" -E "$src" > "$path.i"
  "$lcc" -stdlib "$runtime" -c "$src" -o "$path.o"
  for model in -pie -no-pie; do
    image="$path$model"
    "$lcc" -stdlib "$runtime" "$model" "$path.o" -o "$image"
    status=0
    "$image" || status=$?
    printf '%d\n' "$status" > "$image.status"
    pairs+=("$src" "$path.i" "$path.o" "$image" "$image.status")
  done
done
lake env lean --run tests/BinaryLoopFiles.lean "${pairs[@]}"
