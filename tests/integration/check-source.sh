#!/usr/bin/env bash
# The checker reads files and never runs the image. Verify two tool paths.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/../.."
work=$(mktemp -d .lake/source.XXXXXX)
trap 'rm -rf "$work"' EXIT
cmd=(lake env lean --run tools/CheckSource.lean)
headers=(--header '"constants.h"' "$work/constants.h")
printf '#define BASE 40\n' > "$work/constants.h"
cat > "$work/main.c" <<'C'
#include "constants.h"
int main(void) { int x = BASE; x = x + 2; return x; }
C
"${cmd[@]}" "${headers[@]}" interpret-all "$work/main.c" \
  | grep -Fx 'All 39 target Cminor interpreters returned 42.'
"${cmd[@]}" "${headers[@]}" emit "$work/main.c" > "$work/main.s"
"${cmd[@]}" "${headers[@]}" emit-passes "$work/main.c" > "$work/passes.s"
cmp "$work/main.s" "$work/passes.s"
for system in linux bsd macos; do
  "${cmd[@]}" "${headers[@]}" sysv "x86_64-$system" "$work/main.c" > "$work/$system.s"
done
clang --target=x86_64-apple-darwin -c "$work/macos.s" -o "$work/macos.o"
clang --target=x86_64-unknown-freebsd -c "$work/bsd.s" -o "$work/bsd.o"
gcc "$work/linux.s" -o "$work/sysv"
status=0
"$work/sysv" || status=$?
test "$status" -eq 42
echo 'Checked each C-to-C pass, assembled all three SysV listings and ran the Linux binary'
gcc -c "$work/main.s" -o "$work/main.o"
gcc "$work/main.o" -o "$work/image"
verify=(verify "$work/main.c" "$work/main.o" "$work/image")
"${cmd[@]}" "${headers[@]}" "${verify[@]}" | grep -Fx 'Checked source and linked main. Projected EAX = 42.'
# Repeat with the normal executable reading the certified canonical text.
# Its command-line comment records argv. The ELF check is independent of it.
export COMPCERT_CONFIG="${COMPCERT_CONFIG:-${COMPCERT_ROOT:-..}/compcert.ini}"
lcc="${LCC:-.lake/build/bin/lcc}"
runtime="${RUNTIME:-${COMPCERT_ROOT:-..}/runtime}"
lake env lean --run tools/check-preprocess.lean --quote constants.h "$work/constants.h" \
  "$work/main.c" > "$work/main.i"
"$lcc" -c "$work/main.i" -o "$work/driver.o"
"$lcc" -stdlib "$runtime" "$work/driver.o" -o "$work/driver"
"${cmd[@]}" "${headers[@]}" verify "$work/main.c" "$work/driver.o" "$work/driver" \
  | grep -Fx 'Checked source and linked main. Projected EAX = 42.'
reject() {
  local expected=$1 status=0
  shift
  "${cmd[@]}" "$@" > "$work/out" 2> "$work/err" || status=$?
  test "$status" = "$expected"
  test ! -s "$work/out"
  test -s "$work/err"
}
# Keep the ordinary preprocessor line markers. Verify the real transcript
# and reject spelling changes, even when they yield the same integer.
"$lcc" -stdlib "$runtime" -E "$work/main.c" > "$work/raw.i"
grep -q '^# ' "$work/raw.i"
"$lcc" -stdlib "$runtime" -c "$work/raw.i" -o "$work/raw.o"
"$lcc" -stdlib "$runtime" "$work/raw.o" -o "$work/raw"
candidate=(candidate "$work/main.c" "$work/raw.i" "$work/raw.o" "$work/raw")
"${cmd[@]}" "${headers[@]}" "${candidate[@]}" \
  | grep -Fx 'Checked source, transcript and linked main. Projected EAX = 42.'
sed -i 's/= 40;/= (39 + 1);/' "$work/raw.i"
grep -q '39 + 1' "$work/raw.i"
reject 1 "${headers[@]}" "${candidate[@]}"
reject 1 emit "$work/main.c"
reject 1 "${headers[@]}" sysv x86_64-cygwin "$work/main.c"
reject 2 "${headers[@]}" "${headers[@]}" emit "$work/main.c"
printf '#define BASE 41\n' > "$work/constants.h"
reject 1 "${headers[@]}" "${verify[@]}"
printf 'int main(void) { return 1/0; }\n' > "$work/main.c"
reject 1 interpret-all "$work/main.c"
reject 1 emit "$work/main.c"
printf 'int main(void) { return 2; } /* \300\200 */\n' > "$work/main.c"
reject 1 emit "$work/main.c"
echo 'Checked source command passed header, stale image and rejection tests'
