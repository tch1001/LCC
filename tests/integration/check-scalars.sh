#!/usr/bin/env bash
# Compare the results proved for units of the scalar fragment with native
# runs of the same files compiled by LCC and by GCC. The proofs do not use
# them.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/../.."
work=$(mktemp -d .lake/checked-scalars.XXXXXX)
trap 'rm -rf "$work"' EXIT
lcc=${LCC:-.lake/build/bin/lcc}
runtime=${RUNTIME:-${COMPCERT_ROOT:-..}/runtime}
# The interpreter needs a deep stack for the machine runs of 32.
prove() { (ulimit -s unlimited; lake env lean --tstack=1000000 --run tests/integration/ScalarNative.lean "$@"); }
files=()
for n in 01_return42 02_arith 03_if_while 04_for_break_continue 05_switch 06_goto 07_args \
    16_longlong 17_unsigned 32_shift_promote 34_ternary_comma; do
  files+=("tests/c/$n.c")
done
cat > "$work/mutual.c" <<'C'
int odd(unsigned n);
int even(unsigned n) { return n ? odd(n - 1) : 1; }
int odd(unsigned n) { return n ? even(n - 1) : 0; }
int main(void) { return even(10) * 10 + odd(7); }
C
cat > "$work/collatz.c" <<'C'
unsigned long long next(unsigned long long n) { return n & 1 ? 3 * n + 1 : n >> 1; }
int main(void) {
  unsigned long long n = 97; unsigned char steps = 0; long long top = 0;
again:
  if ((long long)n > top) top = n;
  if (n != 1) { n = next(n); steps++; goto again; }
  return steps + (int)(top % 100);
}
C
cat > "$work/effects.c" <<'C'
short mix(signed char a, unsigned short b) { a += 100; b <<= 3; return (a ^ b) % 1000; }
int main(void) {
  int i = 0, j = 9; long long acc = 1;
  do { acc = acc * 31 + mix(i++, j--) - (acc < 5 ? 1u : 2LL); } while (i < j);
  switch (acc % 7) { case 0: case 3: acc += 5; break; case -4: acc--; default: acc += 9; }
  return (int)((acc ^ acc >> 17) & 0x7f);
}
C
files+=("$work"/{mutual,collatz,effects}.c)
native() {
  local out=$1 status=0
  "$out" || status=$?
  echo "$status"
}
prove 100000 "${files[@]}" > "$work/results"
if [[ ${FULL:-0} = 1 ]]; then prove 1000000 tests/c/08_recursion.c >> "$work/results"; fi
while read -r src expected; do
  name=${src##*/}
  "$lcc" -stdlib "$runtime" "$src" -o "$work/$name.lcc"
  gcc -O0 -w "$src" -o "$work/$name.gcc"
  a=$(native "$work/$name.lcc")
  b=$(native "$work/$name.gcc")
  echo "$name proved=$expected lcc=$a gcc=$b"
  test "$a" = "$expected"
  test "$b" = "$expected"
done < "$work/results"
cat > "$work/undefined.c" <<'C'
int main(void) { int x = 1; x = x++; return x; }
C
prove 100000 "$work/undefined.c" | grep -q 'rejected$'
echo "undefined.c rejected"
