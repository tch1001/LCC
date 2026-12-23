#!/usr/bin/env bash
# Compare the results proved for units of int functions with native runs of
# the same files compiled by LCC and by GCC. The proofs do not use them.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/../.."
work=$(mktemp -d .lake/checked-calls.XXXXXX)
trap 'rm -rf "$work"' EXIT
lcc=${LCC:-.lake/build/bin/lcc}
runtime=${RUNTIME:-${COMPCERT_ROOT:-..}/runtime}
files=()
for n in 01_return42 02_arith 03_if_while 04_for_break_continue 05_switch 07_args; do
  files+=("tests/c/$n.c")
done
cat > "$work/activations.c" <<'C'
int gcd(int a, int b) { int t = b; if (!b) return a; b = a % b; a = t; return gcd(a, b); }
int ack(int m, int n) { return m == 0 ? n + 1 : n == 0 ? ack(m - 1, 1) : ack(m - 1, ack(m, n - 1)); }
int fib(int n) { return n < 2 ? n : fib(n - 1) + fib(n - 2); }
int main(void) { return (gcd(1071, 462) + ack(2, 3) + fib(7)) % 200; }
C
files+=("$work/activations.c")
native() {
  local out=$1 status=0
  "$out" || status=$?
  echo "$status"
}
lake env lean --run tests/integration/CallNative.lean 100000 "${files[@]}" > "$work/results"
if [[ ${FULL:-0} = 1 ]]; then
  lake env lean --run tests/integration/CallNative.lean 1000000 tests/c/08_recursion.c \
    >> "$work/results"
fi
while read -r src expected; do
  name=${src##*/}
  "$lcc" -stdlib "$runtime" "$src" -o "$work/$name.lcc"
  gcc -O0 -w "$src" -o "$work/$name.gcc"
  a=$(native "$work/$name.lcc")
  b=$(native "$work/$name.gcc")
  echo "$name proved=$expected lcc=$a gcc=$b"
  test "$a" = "$expected" && test "$b" = "$expected"
done < "$work/results"
cat > "$work/undefined.c" <<'C'
int f(int x) { return 7 / x; }
int main(void) { return f(0); }
C
lake env lean --run tests/integration/CallNative.lean 100000 "$work/undefined.c" | grep -q 'rejected$'
echo "undefined.c rejected"
