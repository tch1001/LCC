#!/usr/bin/env bash
# Only execute locally generated programs from the source fixtures here.
# CheckSource itself treats the transcripts, objects and images as data.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/../.."
work=$(mktemp -d .lake/checked-loops.XXXXXX)
trap 'rm -rf "$work"' EXIT
cmd=(lake env lean --run tools/CheckSource.lean)
lcc=${LCC:-.lake/build/bin/lcc}
runtime=${RUNTIME:-${COMPCERT_ROOT:-..}/runtime}
expect_reject() {
  local status=0
  "${cmd[@]}" "$@" > "$work/out" 2> "$work/err" || status=$?
  test "$status" = 1 && test ! -s "$work/out" && test -s "$work/err" || {
    echo "checker failed to reject: $*" >&2
    exit 1
  }
}
# An independent counted loop exercises a third body and iteration count.
printf 'int main(void) { int x=11; do x-=2; while(x>4); return x; }\n' > "$work/extra.c"
cat > "$work/scoped.c" <<'C'
int main(void) {
  int i = 0, total = 0;
  while (i < 5) {
    int x = i;
    { int i = x + 1; total += i; }
    i++;
  }
  return total;
}
C
for src in tests/c/{03_if_while,04_for_break_continue}.c "$work/extra.c" "$work/scoped.c"; do
  path="$work/${src##*/}"
  "${cmd[@]}" emit "$src" > "$path.s"
  gcc -c "$path.s" -o "$path.o"
  gcc -pie "$path.o" -o "$path.exe"
  gcc -O0 "$src" -o "$path.gcc"
  expected=0
  "$path.gcc" || expected=$?
  status=0
  "$path.exe" || status=$?
  test "$status" -eq "$expected"
  "${cmd[@]}" verify "$src" "$path.o" "$path.exe" \
    | grep -Fx "Checked source and linked main. Projected EAX = $expected."
  "$lcc" -stdlib "$runtime" -E "$src" > "$path.i"
  grep -q '^# ' "$path.i"
  "$lcc" -stdlib "$runtime" -c "$path.i" -o "$path.raw.o"
  "$lcc" -stdlib "$runtime" -no-pie "$path.raw.o" -o "$path.raw"
  status=0
  "$path.raw" || status=$?
  test "$status" -eq "$expected"
  "${cmd[@]}" candidate "$src" "$path.i" "$path.raw.o" "$path.raw" \
    | grep -Fx "Checked source, transcript and linked main. Projected EAX = $expected."
done
a="$work/03_if_while.c"
b="$work/04_for_break_continue.c"
src=tests/c/03_if_while.c
expect_reject candidate "$src" "$b.i" "$a.raw.o" "$a.raw"
expect_reject candidate "$src" "$a.i" "$b.raw.o" "$a.raw"
expect_reject candidate "$src" "$a.i" "$a.raw.o" "$b.raw"
expect_reject verify "$src" "$a.o" "$b.exe"
# The original narrower direct-by-pass mode must still reject these loops.
expect_reject emit-passes "$src"
printf 'int main(void) { while(1){} return 0; }\n' > "$work/bad.c"
expect_reject emit "$work/bad.c"
# This frame and its hoisted loop can return a stale value. Compiling
# the file produces test artifacts. Never run the undefined program.
cat > "$work/stale.c" <<'C'
int main(void) {
  int i=0;
  while(i<2) { int x; if (!i) x=7; else return x; i++; }
  return 0;
}
C
"$lcc" -stdlib "$runtime" -E "$work/stale.c" > "$work/stale.i"
"$lcc" -stdlib "$runtime" -c "$work/stale.i" -o "$work/stale.o"
"$lcc" -stdlib "$runtime" -pie "$work/stale.o" -o "$work/stale"
expect_reject candidate "$work/stale.c" "$work/stale.i" "$work/stale.o" "$work/stale"
echo 'Checked source loops passed emission, PIE, ET_EXEC, mismatched inputs and exhaustion tests'
