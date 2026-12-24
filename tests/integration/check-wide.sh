#!/usr/bin/env bash
# The programs of tests/c, unchanged, with their flags: the exit value and the
# text that the theorems give to them, against native runs of the same files
# compiled by LCC and by GCC. The proofs do not use the native runs.
# The refused programs must be exactly those in `outside`.
# LEAN_JOB: a command that runs the Lean tools, e.g. a queue.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/../.."
work=$(mktemp -d .lake/checked-wide.XXXXXX)
trap 'rm -rf "$work"' EXIT
lcc=${LCC:-.lake/build/bin/lcc}
runtime=${RUNTIME:-${COMPCERT_ROOT:-..}/runtime}
steps=${STEPS:-100000}
budget=${BUDGET:-1000000}
# No behaviour in CompCert C, or one with other events: varargs definitions 22 51
# 65 75 76, volatile globals 61 63 80, the first store to a bit-field of a new
# object 19 54, a float too large for int 57, arguments for a function without a
# prototype 64, an address as a number 72. The model of the library has no
# function that calls back (50) and no %p (62). Not covered: two calls in one
# expression that count in the same global 37 60 69, a switch without structure
# 58, packed structures 66, builtins that copy or select 68 82.
outside=${OUTSIDE-"19 22 37 50 51 54 57 58 60 61 62 63 64 65 66 68 69 72 75 76 80 82"}
# The evaluator needs too much time or memory for these: 38 takes nine minutes
# and 12 GB with STEPS=1000000, the others more than six minutes. They pass the
# static checks. To run one, give its name.
slow="38 39 41 44 45 46 47"
files=()
for f in ${*:-tests/c/*.c}; do
  name=$(basename "$f")
  if [ $# = 0 ] && [[ " $slow " = *" ${name:0:2} "* ]]; then
    echo "$name not run"
    continue
  fi
  flags=$(sed -n 's|^// FLAGS: *||p' "$f" | head -1)
  # shellcheck disable=SC2086
  "$lcc" $flags -E -I"$runtime/include" "$f" -o "$work/$name"
  echo "$flags" > "$work/$name.flags"
  files+=("$work/$name")
done
${LEAN_JOB:-} tests/lean-native.sh tests/integration/WideNative.lean "$work/prove"
mkdir "$work/out"
(ulimit -s unlimited; "$work/prove" "$steps" "$budget" "$work/out" "${files[@]}") | tee "$work/results"
native() {
  local status=0
  "$1" > "$2" || status=$?
  echo "$status"
}
while read -r name value kind; do
  [ "$value" != rejected ] || continue
  src=tests/c/$name
  [ -f "$src" ] || src=$work/$name
  read -r -a flags < "$work/$name.flags" || true
  "$lcc" "${flags[@]}" -stdlib "$runtime" "$src" -lm -o "$work/$name.lcc"
  refs=(lcc)
  gflags=()
  for w in "${flags[@]}"; do [[ $w = -f* ]] || gflags+=("$w"); done
  if gcc -O0 -w "${gflags[@]}" "$src" -lm -o "$work/$name.gcc" 2> /dev/null; then refs+=(gcc); fi
  for r in "${refs[@]}"; do
    status=$(native "$work/$name.$r" "$work/$name.$r.txt")
    test "$status" = "$value"
    cmp "$work/$name.$r.txt" "$work/out/$name.out"
  done
  echo "$name agrees with ${refs[*]} ($kind)"
done < "$work/results"
refused=$(awk '$2 == "rejected" { print substr($1, 1, 2) }' "$work/results" | tr '\n' ' ')
if [ $# = 0 ] && [ "${refused% }" != "$outside" ]; then
  echo "refused: $refused" >&2
  echo "expected: $outside" >&2
  exit 1
fi
