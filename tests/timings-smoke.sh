#!/usr/bin/env bash
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
compiler="${LCC:-$root/.lake/build/bin/lcc}"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
unset COMPCERT_CONFIG LCC_PROFILE_PASSES
printf '%s\n' \
  'extern int printf(const char *, ...);' \
  'volatile int answer = 42;' \
  'int helper(int value) { return value + 1; }' \
  'int main(void) { printf("%d\n", helper(answer)); return answer; }' > "$work/probe.c"

"$compiler" -S "$work/probe.c" -o "$work/plain.s" > "$work/plain.out" 2> "$work/plain.err"
"$compiler" -timings -S "$work/probe.c" -o "$work/timed.s" > "$work/timed.out" 2> "$work/timed.err"
LCC_PROFILE_PASSES=1 "$compiler" -S "$work/probe.c" -o "$work/profiled.s" \
  > "$work/profiled.out" 2> "$work/profiled.err"
test ! -s "$work/plain.out"
test ! -s "$work/plain.err"
test ! -s "$work/timed.err"
test ! -s "$work/profiled.out"
grep -Fq 'Register allocation' "$work/timed.out"
grep -Fq 'Allocation oracle' "$work/timed.out"
grep -Fq 'Allocation validation' "$work/timed.out"
grep -Fq 'C frontend' "$work/timed.out"
grep -Fq 'Assembly emission' "$work/timed.out"
grep -Fq 'Total compilation time' "$work/timed.out"
grep -Eq '\[profile\] start Regalloc \$[0-9]+/splitting' "$work/profiled.err"
grep -Eq '\[profile\] end Regalloc \$[0-9]+/interference:' "$work/profiled.err"
grep -Fq '[profile] start Clight generation' "$work/profiled.err"
grep -Fq '[profile] end Asm generation:' "$work/profiled.err"
for mode in plain timed profiled; do
  sed '/^# Command line:/d' "$work/$mode.s" > "$work/$mode.normalized.s"
done
cmp "$work/plain.normalized.s" "$work/timed.normalized.s"
cmp "$work/plain.normalized.s" "$work/profiled.normalized.s"
printf '%s\n' 'timings smoke checks passed'
