#!/usr/bin/env bash
# Run at the repository root after building lcc and LCC.X86.Binary.Constant.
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

sources=(tests/c/{01,02,03,07,08,13}_*.c tests/binary/negative.c tests/binary/caller.c)
for src in "${sources[@]}"; do
  path="$work/${src##*/}"
  "$lcc" -stdlib "$runtime" -E "$src" > "$path.i"
  "$lcc" -stdlib "$runtime" -c "$src" -o "$path.o"
  for model in -pie -no-pie; do
    "$lcc" -stdlib "$runtime" "$model" "$path.o" -o "$path$model"
  done
done
lake env lean --run tests/Binary.lean "$work" "${sources[@]}"

for case in 01:42 02:30 03:83 07:82 08:85; do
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
done
