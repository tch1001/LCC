#!/usr/bin/env bash
# Run at repository root after building lcc, LCC.X86.Binary.Check,
# LCC.X86.Binary.Calls.Visit, LCC.X86.Binary.Calls.ImageExternal,
# LCC.X86.AsmexpandProof.Library, LCC.Cparser.ObjectConsole and
# LCC.Cparser.ObjectString.
# Arguments select test numbers or C files, after -image those which only
# the validator of the linked image alone supports, after -run and -run-image
# those which need conditions on the run of the Asm, as stores through
# pointers to local variables and calls through function pointers do. After
# -print and -run-print come those which call functions of the C library,
# after -write those which call functions that write memory, as strcpy does,
# after -static those with a long run, which is not made here, after
# -refused those with wrong images, and after -unsafe those where an external
# function writes outside of the data. Options are read from the source. The default
# covers calls, recursion, switch, jump tables, 64-bit arithmetic, floating point, global
# variables with addresses in their initializers, arrays and structures on
# the stack, pointers into them, tables of functions, calls of printf and the
# earlier single functions, copies of structures, conversions of unsigned
# 64-bit integers by functions of the compiler's library, malloc and free,
# memcpy, strcpy, sprintf and other functions that write.
# The test is compiled, see tests/lean-native.sh.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
lcc=${LCC:-.lake/build/bin/lcc}
runtime=${RUNTIME:-../runtime}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

if [ $# = 0 ]; then set -- 01 02 03 04 05 06 07 08 11 16 17 20 21 24 26 29 32 34 \
  tests/binary/pc32.c -image 13 18 23 25 28 33 35 tests/binary/jump_table.c \
  tests/binary/jump_calls.c tests/binary/swap.c -run 10 12 -run-image 09 31 tests/binary/moves.c tests/binary/long_switch.c \
  tests/binary/padding.c \
  -print 14 15 48 52 56 59 64 69 73 74 83 84 tests/binary/heap.c \
  -run-print 27 30 36 53 55 58 68 70 71 77 78 79 81 \
  tests/binary/unsigned_long.c -write tests/binary/strings.c tests/binary/declared.c -static 37 38 40 41 42 43 47 60 \
  -refused tests/binary/jump_upper.c \
  -unsafe tests/binary/overflow.c; fi
lake env lean tests/BinaryCalls.lean
tests/lean-native.sh tests/BinaryCallsFiles.lean "$work/check"
pairs=()
mode=pair
for number in "$@"; do
  case $number in -pair|-image|-run|-run-image|-print|-run-print|-write|-static|-refused|-unsafe) mode=${number#-}; continue ;; esac
  case $number in
    *.c) src=$number ;;
    *) src=$(ls tests/c/"$number"_*.c) ;;
  esac
  path="$work/${src##*/}"
  read -r -a flags <<< "$(sed -n 's,^// FLAGS: *,,p' "$src")"
  "$lcc" -stdlib "$runtime" "${flags[@]}" -E "$src" > "$path.i"
  "$lcc" -stdlib "$runtime" "${flags[@]}" -c "$src" -o "$path.o"
  for model in -pie -no-pie; do
    image="$path$model"
    "$lcc" -stdlib "$runtime" "$model" "$path.o" -o "$image"
    status=0
    [ $mode = static ] || [ $mode = refused ] || [ $mode = unsafe ] || "$image" > "$image.out" || status=$?
    printf '%d\n' "$status" > "$image.status"
    pairs+=("$mode" "$src" "$path.i" "$path.o" "$image" "$image.status" "$image.out")
  done
done
"$work/check" "${pairs[@]}"
