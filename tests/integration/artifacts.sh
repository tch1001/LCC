#!/usr/bin/env bash
# Check bytes before executing the test program. Host execution is a regression.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/../.."
work=$(mktemp -d .lake/artifacts.XXXXXX)
trap 'rm -rf "$work"' EXIT
lake env lean --run tests/integration/Artifacts.lean emit "$work/main.s"
gcc -c "$work/main.s" -o "$work/main.o"
for mode in pie no-pie; do
  gcc "-$mode" "$work/main.o" -o "$work/$mode"
done
lake env lean --run tests/integration/Artifacts.lean check "$work/main.o" "$work/pie" "$work/no-pie"
for mode in pie no-pie; do
  status=0
  "$work/$mode" || status=$?
  test "$status" -eq 42
done
printf 'Both linked programs returned 42\n'
