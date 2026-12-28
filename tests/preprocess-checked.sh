#!/usr/bin/env bash
# Run from the project root after building LCC.Cparser.Preprocess.Validate.
set -euo pipefail

mkdir -p .lake
work="$(mktemp -d .lake/checked-pp.XXXXXXXX)"
trap 'rm -rf -- "$work"' EXIT
cmd=(lake env lean --run tools/check-preprocess.lean)
fixture=tests/preprocess/check.c
options=(-D__COMPCERT__ --quote constants.h tests/preprocess/constants.h)
expect_failure() {
  local status=0
  "${cmd[@]}" "$@" > "$work/out" 2> "$work/err" || status=$?
  test "$status" = 2
  test ! -s "$work/out"
  grep -q '^check-preprocess:' "$work/err"
}

printf '%s\n' 'static int answer = ( ( ( ( 40 ) + 1 ) ) + 1 ) ; int main ( void ) { return answer ; }' > "$work/expected"
"${cmd[@]}" "${options[@]}" "$fixture" > "$work/direct"
cmp "$work/direct" "$work/expected"
gcc -E -std=c11 -D__COMPCERT__ -nostdinc "$fixture" > "$work/candidate.i"
"${cmd[@]}" "${options[@]}" --candidate "$work/candidate.i" "$fixture" > "$work/checked"
cmp "$work/checked" "$work/direct"
sed 's/40/41/g' "$work/candidate.i" > "$work/wrong.i"
expect_failure "${options[@]}" --candidate "$work/wrong.i" "$fixture"
expect_failure "${options[@]}" -U__COMPCERT__ "$fixture"
expect_failure "${options[@]}" --fuel 1 "$fixture"
expect_failure "${options[@]}" -DN=01 "$fixture"
expect_failure -D__COMPCERT__ "$fixture"
printf '#include <test.h>\nINC(N)\n' > "$work/angle.c"
"${cmd[@]}" --angle test.h tests/preprocess/constants.h -DN=123 "$work/angle.c" > "$work/angle.i"
grep -Fxq '( ( 123 ) + 1 )' "$work/angle.i"
printf "TYPE x;\n" > "$work/alias.c"
"${cmd[@]}" -DTYPE=int "$work/alias.c" > "$work/alias.i"
grep -Fxq "int x ;" "$work/alias.i"
# GNU C: variable arguments with a name, against the output of gcc.
gcc -E -std=gnu11 -nostdinc tests/preprocess/named.c > "$work/named.i"
"${cmd[@]}" --candidate "$work/named.i" tests/preprocess/named.c > "$work/named.out"
grep -q 'p ( "%s" , "hello" ) ; if ( p ( "%s" , "hello" ) != 5 ) a ( ) ;' "$work/named.out"
sed 's/hello/hallo/' "$work/named.i" > "$work/named-wrong.i"
expect_failure --candidate "$work/named-wrong.i" tests/preprocess/named.c
echo 'checked direct and candidate modes, angle headers, macro options and fail-closed errors'
