#!/usr/bin/env bash
# Run at the repository root after building lcc and LCC.X86.Binary.Elf.
set -euo pipefail
lcc=${LCC:-.lake/build/bin/lcc}
runtime=${RUNTIME:-../runtime}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
"$lcc" -stdlib "$runtime" -c tests/c/01_return42.c -o "$work/ret.o"
for model in -pie -no-pie; do
  "$lcc" -stdlib "$runtime" "$model" "$work/ret.o" -o "$work/ret"
  lake env lean --run tests/BinaryElf.lean "$work/ret.o" "$work/ret"
done
