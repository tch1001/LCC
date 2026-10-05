#!/usr/bin/env bash
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
compiler="${LCC:-$root/.lake/build/bin/lcc}"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
mkdir "$work/success" "$work/failure"
cp "$root/tests/c/01_return42.c" "$work/success/trace.c"
cp "$root/tests/c/01_return42.c" "$work/failure/trace.c"

(
  cd "$work/success"
  "$compiler" -dall -S trace.c -o trace.s
  for suffix in parsed.c compcert.c light.c cm ltl mach s; do
    test -s "trace.$suffix"
  done
  for pass in {0..8}; do
    test -s "trace.rtl.$pass"
  done
  gcc trace.s -o trace
  status=0
  ./trace || status=$?
  test "$status" -eq 42
  "$compiler" -g -S trace.c -o trace-debug.s
  gcc -c trace-debug.s -o trace-debug.o
)

(
  cd "$work/failure"
  mkdir trace.cm
  printf '%s\n' stale > trace.s
  if "$compiler" -dclight -dcminor -S trace.c -o trace.s > failure.out 2>&1; then
    printf '%s\n' 'dump write failure was silently accepted' >&2
    exit 1
  fi
  test -s trace.light.c
  test ! -e trace.s
  grep -Fq "written: Clight='trace.light.c'" failure.out
  grep -Fq "unwritten: Cminor='trace.cm'" failure.out
)
printf '%s\n' 'pipeline smoke checks passed'
