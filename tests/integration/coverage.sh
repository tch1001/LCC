#!/usr/bin/env bash
# Which theorem of lane c2c applies to each program of tests/c, from the static
# checks alone: one line per program, then the counts. No typed run is made,
# and a typed result is a premise of every theorem counted here.
#   static      compileStaticRaw: the expanded program, for all runs, with a bound on the stack
#   heap        compileStaticHeap only: the same with `malloc` and `free`
#   stack       compileCodeRaw: without the bound (the result, or the program runs out of stack)
#   heap-stack  compileCodeHeap only: the same with `malloc` and `free`
#   run         compileWideExpanded alone: the expansion is validated by a run of the machine
#   asm         compileWide only: the theorem ends before the expansion
#   refused X   the step X refuses the unit: driver, passes (typed), conversion (C2C)
# `stack+run`, `heap-stack+run`: compileWideExpanded accepts the unit as well.
# RESULTS=FILE adds what check-wide.sh printed for a typed run (`name value kind`,
# `name rejected value` if the typed semantics has no result, `name not run`),
# and counts the pairs.
# LEAN_JOB: a command that runs the Lean tools, e.g. a queue.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/../.."
work=$(mktemp -d .lake/coverage.XXXXXX)
trap 'rm -rf "$work"' EXIT
lcc=${LCC:-.lake/build/bin/lcc}
runtime=${RUNTIME:-${COMPCERT_ROOT:-..}/runtime}
budget=${BUDGET:-1000000}
files=()
for f in ${*:-tests/c/*.c}; do
  name=$(basename "$f")
  flags=$(sed -n 's|^// FLAGS: *||p' "$f" | head -1)
  # shellcheck disable=SC2086
  "$lcc" $flags -E -I"$runtime/include" "$f" -o "$work/$name"
  echo "$flags" > "$work/$name.flags"
  files+=("$work/$name")
done
${LEAN_JOB:-} tests/lean-native.sh tests/integration/CoverageNative.lean "$work/classify"
(ulimit -s unlimited; "$work/classify" "$budget" "${files[@]}") > "$work/classes"
if [ -n "${RESULTS:-}" ]; then
  awk 'NR == FNR { if ($2 == "rejected") typed[$1] = ($3 == "value" ? "no-typed-result" : "");
                   else if ($2 ~ /^[0-9]+$/) typed[$1] = "typed-result";
                   next }
       { t = ($1 in typed ? typed[$1] : "typed-run-not-made"); print (t == "" ? $0 : $0 " " t) }' \
    "$RESULTS" "$work/classes" > "$work/table"
else
  cp "$work/classes" "$work/table"
fi
cat "$work/table"
echo "--- counts"
awk '{ k = $2; for (i = 3; i <= NF; i++) k = k " " $i; n[k]++ } END { for (k in n) print n[k], k }' "$work/table" | sort -k2
echo "$(wc -l < "$work/table") programs"
