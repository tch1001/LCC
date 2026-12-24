#!/usr/bin/env bash
# Run at repository root after building lcc, LCC.X86.Binary.Check,
# LCC.X86.Binary.Calls.Visit, LCC.X86.Binary.Calls.ImageExternal,
# LCC.X86.AsmexpandProof.Library and LCC.Cparser.ObjectConsole.
# Arguments select test numbers or C files, after -image those which only
# the validator of the linked image alone supports, after -run and -run-image
# those which need conditions on the run of the Asm, as stores through
# pointers to local variables and calls through function pointers do. After
# -print and -run-print come those which call functions of the C library. The
# default covers calls, recursion, switch, 64-bit arithmetic, global
# variables with addresses in their initializers, arrays and structures on
# the stack, pointers into them, tables of functions and the earlier single
# functions.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
lcc=${LCC:-.lake/build/bin/lcc}
runtime=${RUNTIME:-../runtime}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

if [ $# = 0 ]; then set -- 01 02 03 04 05 06 07 08 16 17 20 24 26 29 32 34 \
  tests/binary/pc32.c -image 13 23 25 28 33 35 -run 10 12 -run-image 09 31 \
  -print 14 -run-print 27 30; fi
lake env lean tests/BinaryCalls.lean
pairs=()
mode=pair
for number in "$@"; do
  case $number in -pair|-image|-run|-run-image|-print|-run-print) mode=${number#-}; continue ;; esac
  case $number in
    *.c) src=$number ;;
    *) src=$(ls tests/c/"$number"_*.c) ;;
  esac
  path="$work/${src##*/}"
  "$lcc" -stdlib "$runtime" -E "$src" > "$path.i"
  "$lcc" -stdlib "$runtime" -c "$src" -o "$path.o"
  for model in -pie -no-pie; do
    image="$path$model"
    "$lcc" -stdlib "$runtime" "$model" "$path.o" -o "$image"
    status=0
    "$image" > "$image.out" || status=$?
    printf '%d\n' "$status" > "$image.status"
    pairs+=("$mode" "$src" "$path.i" "$path.o" "$image" "$image.status" "$image.out")
  done
done
lake env lean --run tests/BinaryCallsFiles.lean "${pairs[@]}"
