#!/usr/bin/env bash
# Raw C files of tests/c against the images that lcc links for them. The
# check proves result and output from the text and the bytes. The native runs
# come after it and are not used by it. Run after building lcc and
# LCC.Driver.Integration.ObjectImage. Arguments select test numbers.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/../.."
work=$(mktemp -d .lake/checked-images.XXXXXX)
trap 'rm -rf "$work"' EXIT
lcc=${LCC:-.lake/build/bin/lcc}
runtime=${RUNTIME:-${COMPCERT_ROOT:-..}/runtime}
if [ $# = 0 ]; then set -- 01 02 03 04 05 06 07 09 10 11 12 13 14 16 17 20 23 24 25 26 27 29 30 31 32 33 34 35; fi
pairs=()
for number in "$@"; do
  src=$(ls tests/c/"$number"_*.c)
  for model in -pie -no-pie; do
    # shellcheck disable=SC2046
    "$lcc" $(sed -n '1s|^// FLAGS: *||p' "$src") -stdlib "$runtime" "$model" "$src" -o "$work/$number$model"
    pairs+=("$src" "$work/$number$model")
  done
done
prove() {
  (ulimit -s unlimited; ${LEAN_JOB:-} lake env lean --tstack=1000000 --run tests/integration/ObjectImage.lean \
    "$runtime/include" "$@")
}
prove "${pairs[@]}" | tee "$work/results"
if grep -q refused "$work/results"; then exit 1; fi
grep '^tests/' "$work/results" > "$work/proved"
while read -r src image expected text; do
  status=0
  "$image" > "$work/out" || status=$?
  test "$status" = "$expected"
  test "$(printf '%b.' "${text:1:-1}")" = "$(cat "$work/out"; printf .)"
done < "$work/proved"
echo "$(wc -l < "$work/proved") images agree with their native runs"
prove -damage "${pairs[@]:0:4}"
