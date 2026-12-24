#!/usr/bin/env bash
# Raw C files against the images that lcc links for them, with the checks of
# TextCorpus.lean: from the text under the headers of the system to the bytes,
# for all runs or after one run. Every image must be accepted, and the native
# output and exit value must be those that the text has by the evaluator. The
# native runs come after the checks and are not used by them.
#   usage: check-text.sh [FILE.c ...]
# TEXT names a compiled TextCorpus. Without it the script compiles one.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/../.."
work=$(mktemp -d "${TMPDIR:-/tmp}/check-text.XXXXXX")
trap 'rm -rf "$work"' EXIT
lcc=${LCC:-.lake/build/bin/lcc}
runtime=${RUNTIME:-${COMPCERT_ROOT:-..}/runtime}
if [ $# = 0 ]; then
  # A global data program, recursion, output, and functions which write, with malloc and free.
  set -- tests/c/{01,08,09,13,20,28,36,71}_*.c tests/elab/strings.c tests/binary/{strings,heap,declared}.c
fi
text=${TEXT:-$work/text}
[ -n "${TEXT:-}" ] || tests/lean-native.sh tests/integration/TextCorpus.lean "$text" > "$work/log" 2>&1 ||
  { tail -5 "$work/log" >&2; exit 2; }
ulimit -s unlimited
export CCOMP_INCLUDE="$runtime/include" SYSTEM_HEADERS=1
count=0
for src in "$@"; do
  images=()
  for model in -pie -no-pie; do
    # shellcheck disable=SC2046
    "$lcc" $(sed -n '1s|^// FLAGS: *||p' "$src") -stdlib "$runtime" "$model" "$src" -o "$work/image$model"
    images+=("$work/image$model")
  done
  "$text" "${BUDGET:-1000000}" "$work" "$src" "${images[@]}" > "$work/results"
  for image in "${images[@]}"; do
    if ! grep -q "$image accepted\( after a run.*\)\?$" "$work/results"; then
      echo "$src: $(basename "$image") is not accepted" >&2
      sed "s|$work/||" "$work/results" >&2
      exit 1
    fi
    status=0
    "$image" > "$work/native" || status=$?
    echo "exit $status" >> "$work/native"
    cmp "$work/native" "$work/$(basename "$src").out"
    count=$((count + 1))
  done
  echo "$src: $(sed -n "s|.*$work/image-pie accepted|accepted|p" "$work/results" | tail -1)"
done
echo "$count images are accepted and agree with their native runs"

# The image of another text is refused.
sed 's/42/43/' tests/c/01_return42.c > "$work/other.c"
"$lcc" -stdlib "$runtime" tests/c/01_return42.c -o "$work/right"
"$lcc" -stdlib "$runtime" "$work/other.c" -o "$work/wrong"
"$text" 1000 - "$work/other.c" "$work/right" "$work/wrong" > "$work/results"
grep -q "$work/wrong accepted" "$work/results"
if grep -q "$work/right accepted" "$work/results"; then echo "accepted the image of another text" >&2; exit 1; fi
echo "the image of another text is refused"
