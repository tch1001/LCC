#!/usr/bin/env bash
# Run at the repository root after building lcc and LCC.X86.Binary.Check.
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

sources=(tests/c/{01,02,03,04,07,08,13,26,29,32}_*.c tests/binary/negative.c tests/binary/caller.c tests/binary/near.c tests/binary/tail.c tests/binary/pc32.c)
for src in "${sources[@]}"; do
  path="$work/${src##*/}"
  "$lcc" -stdlib "$runtime" -E "$src" > "$path.i"
  "$lcc" -stdlib "$runtime" -c "$src" -o "$path.o"
  for model in -pie -no-pie; do
    "$lcc" -stdlib "$runtime" "$model" "$path.o" -o "$path$model"
  done
done
lake env lean --run tests/Binary.lean "$work" "${sources[@]}"

for case in 01:42 02:30 03:83 04:100 07:82 08:85 26:22 29:7 32:71; do
  for model in -pie -no-pie; do
    result=0
    "$work/${case%:*}"_*.c"$model" || result=$?
    if [[ "$result" != "${case#*:}" ]]; then
      echo "unexpected exit status for $case $model, got $result" >&2
      exit 1
    fi
  done
done

for model in -pie -no-pie; do
  result=0
  "$work/negative.c$model" || result=$?
  [[ "$result" == 235 ]] # -123456789 modulo 256
  result=0
  "$work/caller.c$model" || result=$?
  [[ "$result" == 43 ]]
  result=0
  "$work/near.c$model" || result=$?
  [[ "$result" == 35 ]]
  result=0
  "$work/tail.c$model" || result=$?
  [[ "$result" == 26 ]]
  result=0
  "$work/pc32.c$model" || result=$?
  [[ "$result" == 45 ]]
done

check_files() {
  local source=$1 mode=$2
  shift 2
  lake env lean --run tools/CheckBinary.lean "$@" "$work/$source.i" \
    "$work/$source.o" "$work/$source$mode"
}

check_files 01_return42.c -pie --require-execution
check_files caller.c -no-pie --require-execution
check_files 08_recursion.c -pie
status=0
check_files 08_recursion.c -pie --require-execution || status=$?
[[ "$status" == 1 ]]
status=0
lake env lean --run tools/CheckBinary.lean "$work/01_return42.c.i" \
  "$work/02_arith.c.o" "$work/02_arith.c-pie" || status=$?
[[ "$status" == 1 ]]
