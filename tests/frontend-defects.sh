#!/usr/bin/env bash
# Four defects which the C front end of LCC once had and CompCert 3.17 does
# not have. Each program is compiled by lcc and by ccomp with the same command;
# the results must be the same.
#
#   call     A call of a function without a declaration was replaced by the
#            name of the function, so that the call was not made.
#   operand  A named operand `%[name]` of an asm statement was not replaced.
#   bytes    `printf` in the interpreter printed and counted each byte from
#            128 on as two bytes.
#   octal    `printf` in the interpreter wrote the zero of `%#o` before digits
#            that the precision had already begun with a zero (`%#.3o` of 5
#            gave `0005`), and wrote nothing for `%#.0o` of 0.
#
#   usage: frontend-defects.sh        (LCC, CCOMP, RUNTIME, COMPCERT_CONFIG as for run.sh)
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

cat > "$work/call.c" <<'END'
int g = 3;
int main(void) { h(4); return g; }
int h(int x) { g = g + x; return 0; }
END

cat > "$work/operand.c" <<'END'
int main(void) {
  int v = 5, w = 0;
  __asm__("movl %[src], %[dst]" : [dst] "=r" (w) : [src] "r" (v));
  return w;
}
END

printf '%s\n' '#include <stdio.h>' \
  'int main(void) { int n = printf("caf\xc3\xa9 \xff\x80|\n"); printf("%d\n", n); return 0; }' \
  > "$work/bytes.c"

printf '%s\n' '#include <stdio.h>' \
  'int main(void) {' \
  '  printf("%#.3o|%#.0o|%#o|%#o|%#5.3o|%#-6.3o|%#05o|%#.1o|\n", 5, 0, 0, 5, 5, 5, 5, 0);' \
  '  printf("%#.3x|%#.0x|%#x|%#x|%#X|%#10.3x|%.0o|%.0x|\n", 5, 0, 0, 5, 255, 5, 0, 0);' \
  '  return 0; }' > "$work/octal.c"

failed=0
fail() { echo "FAIL $*" >&2; failed=1; }

# Compiled programs: the same assembly, and the expected value from both.
compiled() {
  local name=$1 want=$2; shift 2
  local tool out got bad=0
  for tool in lcc ccomp; do
    out="$work/$name.$tool"
    mkdir -p "$out"
    cp "$work/$name.c" "$out/$name.c"
    ( cd "$out" && "${!tool}" "$@" -S "$name.c" -o "$name.s" 2> /dev/null ) ||
      { fail "$name: $tool does not compile it"; return; }
    ( cd "$out" && "${!tool}" "$@" -L"$runtime" "$name.c" -o "$name.exe" 2> /dev/null ) ||
      { fail "$name: $tool does not link it"; return; }
    got=0; "$out/$name.exe" > /dev/null || got=$?
    [ "$got" = "$want" ] || { fail "$name: $tool gives $got, expected $want"; bad=1; }
  done
  cmp -s "$work/$name.lcc/$name.s" "$work/$name.ccomp/$name.s" ||
    { fail "$name: assembly differs from ccomp"; bad=1; }
  [ "$bad" = 0 ] && echo "ok   $name: value $want, assembly as ccomp"
  return 0
}

compiled call 7
compiled operand 5 -finline-asm

# The interpreter: the same bytes on standard output.
( cd "$work" && "$ccomp" -interp -quiet bytes.c > bytes.ccomp ) || fail "bytes: ccomp -interp fails"
( cd "$work" && "$lcc" -interp -quiet -interp-fuel 100000 -interp-string-limit 4096 bytes.c > bytes.lcc ) ||
  fail "bytes: lcc -interp fails"
printf 'caf\303\251 \377\200|\n10\n' > "$work/bytes.want"
if cmp -s "$work/bytes.ccomp" "$work/bytes.want" && cmp -s "$work/bytes.lcc" "$work/bytes.want"; then
  echo "ok   bytes: 10 bytes written and counted by both interpreters"
else
  fail "bytes: output of the interpreter differs (lcc: $(od -An -c "$work/bytes.lcc" | tr -s ' \n' ' '))"
fi

( cd "$work" && "$ccomp" -interp -quiet octal.c > octal.ccomp ) || fail "octal: ccomp -interp fails"
( cd "$work" && "$lcc" -interp -quiet -interp-fuel 100000 -interp-string-limit 4096 octal.c > octal.lcc ) ||
  fail "octal: lcc -interp fails"
printf '%s\n' '005|0|0|05|  005|005   |00005|0|' '0x005||0|0x5|0XFF|     0x005|||' > "$work/octal.want"
if cmp -s "$work/octal.ccomp" "$work/octal.want" && cmp -s "$work/octal.lcc" "$work/octal.want"; then
  echo "ok   octal: 16 conversions with # and a precision as both interpreters and the C library"
else
  fail "octal: output of the interpreter differs (lcc: $(tr '\n' ' ' < "$work/octal.lcc"))"
fi

[ "$failed" = 0 ] && echo "front-end defects: 4 of 4 programs agree with ccomp"
exit "$failed"
