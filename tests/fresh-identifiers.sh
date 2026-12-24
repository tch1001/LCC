#!/usr/bin/env bash
# Fresh identifiers of the C-to-C passes. OCaml CompCert has one global counter
# for the stamps of identifiers, which Elab, Unblock, PackedStructs and
# StructPassing share. LCC once restarted it for the temporaries of
# PackedStructs (in every function) and of StructPassing, so that a temporary
# could get the name and the stamp of a variable of the program, and the
# compiled program used the variable for the temporary.
#
# Each of the first four programs below has a variable with the name that a
# pass gives to its temporaries (`t`, `_res`, `_arg`), and enough temporaries
# for the stamps to meet under the old numbering. For each one the assembly of
# lcc must be byte-identical to that of ccomp, the dump of the transformed C
# (-dc) must be the same up to white space, and the linked program must return
# the expected value with both compilers.
#
# The dump shows the temporaries by name and number, so it also shows the order
# in which a pass makes them. OCaml evaluates the arguments of a constructor
# from right to left: PackedStructs transforms the second operand of an
# operator before the first one, and the last part of a statement first. The
# port once went from left to right, which gave the same code with other names
# (`t__1` for `t__2`). The program `order` has every kind of statement and
# expression with two or more temporaries.
#   usage: fresh-identifiers.sh        (LCC, CCOMP, RUNTIME, COMPCERT_CONFIG as for run.sh)
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
lcc="${LCC:-$root/.lake/build/bin/lcc}"
ccomp="${CCOMP:-$root/../ccomp}"
runtime="${RUNTIME:-$root/../runtime}"
export COMPCERT_CONFIG="${COMPCERT_CONFIG:-$root/../compcert.ini}"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
for tool in "$lcc" "$ccomp"; do
  test -x "$tool" || { printf 'not executable: %s\n' "$tool" >&2; exit 1; }
done

repeat() { local i; for ((i = 0; i < $1; i++)); do printf '%s' "${2//@/$i}"; done; }

# StructPassing: results of calls are objects named `_res`. Expected value 1.
{
  echo 'struct v { int x, y, z; }; int d0; int d1; struct v _res = { 1, 2, 3 };'
  echo 'struct v f(int i) { struct v r = { i, i, i }; return r; }'
  echo "int main(void) { struct v a; $(repeat 200 'a = f(@ + 10); ')return _res.x; }"
} > "$work/result.c"

# StructPassing: arguments are copied to objects named `_arg`. Expected value 7.
{
  echo 'struct w { long a, b, c, d, e; }; long _arg = 7; struct w g;'
  echo 'long h(struct w s) { return s.a + s.e; }'
  echo "int main(void) { long n = 0; $(repeat 200 'n += h(g); ')return (int)(_arg + n); }"
} > "$work/argument.c"

# PackedStructs: an assignment operator on a field with reversed bytes, used
# for its value, needs a temporary named `t`. Expected value 5, in a function
# that is not the first one of the unit.
{
  echo 'struct __attribute__((packed(1,1,1))) s { int a; }; struct s g; int t = 5;'
  echo "int e(void) { int r = 0; $(repeat 200 'r += (g.a += 1); ')return r & 1; }"
  echo "int f(void) { int r = 0; $(repeat 200 'r += (g.a += 1); ')return t; }"
  echo 'int main(void) { return e() + f(); }'
} > "$work/packed.c"

# Both passes in one unit, with a block-scope compound literal before them
# (Unblock names it with the same counter). Expected value 9.
{
  echo 'struct __attribute__((packed(1,1,1))) s { int a; }; struct s g; int t = 4;'
  echo 'struct v { int x, y, z; }; struct v _res = { 5, 2, 3 };'
  echo 'struct v f(int i) { struct v r = { i, i, i }; return r; }'
  echo "int k(void) { int r = 0; int *p = (int[]){ 1, 2 }; $(repeat 120 'r += (g.a += p[0]); ')return t; }"
  echo "int main(void) { struct v a; int n = k(); $(repeat 120 'a = f(@); ')return n + _res.x + a.x - 119; }"
} > "$work/both.c"

# PackedStructs: temporaries in every position of statements and expressions.
cat > "$work/order.c" <<'END'
struct __attribute__((packed(1,1,1))) s { int a; int b; short c; };
struct s g; struct s v[3];
int h(int x, int y) { return x - y; }
int e1(void) { return (g.a += 1) + (g.b += 2); }
int e2(void) { return h((g.a += 1), (g.b -= 2)); }
int e3(void) { return (g.a++) * (g.b--) + (++g.c); }
int e4(int n) { return n ? (g.a += 3) : (g.b += 4); }
int e5(void) { return ((g.a += 1), (g.b += 2)); }
int e6(void) { int x = (g.a |= 1); int y = (g.b ^= x); return x + y; }
int e7(int i) { return (v[i].a += 1) + (v[i + 1].b <<= 1); }
int s1(int n) { int r = 0; if ((g.a += 1) > n) r = (g.b += 2); else r = (g.c += 3); return r; }
int s2(int n) { int r = 0; while ((g.a += 1) < n) r += (g.b += 2); return r; }
int s3(int n) { int r = 0; do r += (g.b += 2); while ((g.a += 1) < n); return r; }
int s4(int n) { int r = 0; for (r = (g.a = 0); (g.a += 1) < n; r += (g.c += 1)) r += (g.b += 2); return r; }
int s5(void) { int r = 0; switch ((g.a += 1) & 3) { case 0: r = (g.b += 2); break; default: r = (g.c += 3); } return r; }
int s6(int n) { int r = 0; again: r += (g.a += 1); if (r < n) goto again; return (g.b += r); }
int main(void) {
  int r = e1() + e2() + e3() + e4(1) + e5() + e6() + e7(1);
  r += s1(3) + s2(9) + s3(12) + s4(5) + s5() + s6(40);
  return (r ^ g.a ^ g.b ^ g.c ^ v[1].a ^ v[2].b) & 127;
}
END

status=0
check() {
  local name=$1 want=$2; shift 2
  local out got tool before=$status
  status=0
  for tool in lcc ccomp; do
    out="$work/$name.$tool"
    mkdir -p "$out"
    cp "$work/$name.c" "$out/$name.c"
    ( cd "$out" && "${!tool}" "$@" -dc -S "$name.c" -o "$name.s" ) ||
      { echo "FAIL $name: $tool does not compile it" >&2; status=1; return; }
    ( cd "$out" && "${!tool}" "$@" -L"$runtime" "$name.c" -o "$name.exe" ) ||
      { echo "FAIL $name: $tool does not link it" >&2; status=1; return; }
    got=0; "$out/$name.exe" > /dev/null || got=$?
    if [ "$got" != "$want" ]; then
      echo "FAIL $name ($*): $tool gives $got, expected $want" >&2; status=1
    fi
    tr -d ' \n\t' < "$out/$name.compcert.c" > "$out/dump"
  done
  if ! cmp -s "$work/$name.lcc/$name.s" "$work/$name.ccomp/$name.s"; then
    echo "FAIL $name ($*): assembly differs from ccomp" >&2; status=1
  fi
  if ! cmp -s "$work/$name.lcc/dump" "$work/$name.ccomp/dump"; then
    echo "FAIL $name ($*): transformed C (-dc) differs from ccomp" >&2; status=1
  fi
  if [ "$status" = 0 ]; then
    echo "ok   $name ($*): value $want, assembly and -dc as ccomp"
    status=$before
  fi
}

check result 1 -fstruct-passing
check argument 7 -fstruct-passing
check packed 5 -fpacked-structs
check both 9 -fstruct-passing -fpacked-structs
check order 45 -fpacked-structs
[ "$status" = 0 ] && echo "fresh identifiers: 5 of 5 programs agree with ccomp"
exit "$status"
