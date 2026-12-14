#!/usr/bin/env bash
# The ordinary driver inputs are unchanged and the test never invokes an ELF.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
work=$(mktemp -d .lake/loop-trace.XXXXXX)
trap 'rm -rf "$work"' EXIT
paths=(tests/c/{01_return42,02_arith,03_if_while,04_for_break_continue}.c)
lake env lean --run tests/LoopTrace.lean emit "$work" "${paths[@]}"
for i in "${!paths[@]}"; do
  gcc -c "$work/$i.s" -o "$work/$i.o"
  for mode in pie no-pie; do
    gcc "-$mode" "$work/$i.o" -o "$work/$i.$mode"
  done
done
lake env lean --run tests/LoopTrace.lean check "$work" "${paths[@]}"
