#!/usr/bin/env bash
# Compare the results proved for units with objects in memory with native
# runs of the same files compiled by LCC and by GCC. The proofs do not use
# them.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/../.."
work=$(mktemp -d .lake/checked-objects.XXXXXX)
trap 'rm -rf "$work"' EXIT
lcc=${LCC:-.lake/build/bin/lcc}
runtime=${RUNTIME:-${COMPCERT_ROOT:-..}/runtime}
# The arguments are the bounds for the typed run and the machine runs.
prove() { (ulimit -s unlimited; lake env lean --tstack=1000000 --run tests/integration/ObjectNative.lean "$@"); }
native() {
  local status=0
  "$1" || status=$?
  echo "$status"
}
files=()
for n in 01_return42 02_arith 03_if_while 04_for_break_continue 05_switch 06_goto 07_args \
    09_arrays 10_pointers 12_struct_ptr 13_globals_init 16_longlong 17_unsigned 18_float \
    20_sizeof_casts 23_static_extern 24_const_typedef_enum 25_sieve 26_bubblesort \
    29_nested_struct_union 31_func_ptr_table 32_shift_promote 33_array2d 34_ternary_comma \
    35_logic_shortcircuit; do
  # Only 25 has a directive. The other files are unchanged.
  if grep -q '^ *#' "tests/c/$n.c"; then
    gcc -E -P "tests/c/$n.c" -o "$work/$n.c"
    files+=("$work/$n.c")
  else
    files+=("tests/c/$n.c")
  fi
done
cat > "$work/list.c" <<'C'
struct node { int key; struct node *next; };
static struct node pool[16];
static int used;
static struct node *cons(int key, struct node *next) {
  struct node *n = &pool[used++];
  n->key = key; n->next = next;
  return n;
}
static struct node *insert(struct node *l, int key) {
  if (!l || key <= l->key) return cons(key, l);
  l->next = insert(l->next, key);
  return l;
}
int main(void) {
  static const short data[] = {5, 3, 9, 1, 7, 3};
  struct node *l = 0;
  int r = 0;
  for (unsigned i = 0; i < sizeof data / sizeof *data; i++) l = insert(l, data[i]);
  for (; l; l = l->next) r = (r * 11 + l->key) % 251;
  return r;
}
C
cat > "$work/effects.c" <<'C'
int log_[8], top;
int note(int *slot, int v) { *slot += v; return v; }
double half(double x) { return x / 2; }
int main(void) {
  int a[4] = {1, 2, 3, 4}, i = 0, x = 0, y = 0;
  int (*f)(int *, int) = note;
  a[i++] += note(&x, 10) * (*f)(&y, 3);
  log_[top++] = a[0]; log_[top++] = (int)(half(a[1]) + half(a[2]));
  a[3] ^= (note(&x, 1), x) - y;
  return (log_[0] * 7 + log_[1] * 5 + a[3] + i) & 255;
}
C
files+=("$work"/{list,effects}.c)
prove 1000 100000 "${files[@]}" > "$work/results"
if [[ ${FULL:-0} = 1 ]]; then
  prove 1000 2000000 tests/c/08_recursion.c tests/c/28_queens.c >> "$work/results"
fi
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
cat > "$work/bounds.c" <<'C'
int main(void) { int a[2] = {1, 2}; int *p = a; return p[2]; }
C
cat > "$work/order.c" <<'C'
int g; int f(void) { return ++g; }
int main(void) { return f() - f(); }
C
prove 1000 100000 "$work"/{bounds,order}.c > "$work/rejected"
test "$(grep -c 'rejected value$' "$work/rejected")" = 2
echo "bounds.c and order.c rejected"
