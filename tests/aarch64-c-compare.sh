#!/usr/bin/env bash
# Compares the assembly text of the whole Lean AArch64 pipeline, from C, with
# that of upstream CompCert, byte for byte after the two comment lines at the
# top. Both compilers get the same preprocessed file.
#
#   tests/aarch64-c-compare.sh (linux|apple) [FILE.c ...]    (default: tests/c)
#
# Needs the compilers of tests/aarch64-upstream/build.sh (UPSTREAM is their
# directory) and lake build aarch64-run. KEEP=<dir> keeps the outputs.
set -u
repo="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
abi="${1:?linux or apple}"; shift
case "$abi" in linux) system=linux ;; apple) system=macos ;; *) echo "unknown ABI $abi" >&2; exit 2 ;; esac
UP="${UPSTREAM:-$repo/.lake/upstream}"
CC="$UP/ccomp-$system"
RUN="${RUN:-$repo/.lake/build/bin/aarch64-run}"
[ -x "$CC/ccomp" ] || { echo "no $CC/ccomp" >&2; exit 2; }
[ -x "$RUN" ] || { echo "no $RUN; run lake build aarch64-run" >&2; exit 2; }
work="${KEEP:-$(mktemp -d)}"
[ -n "${KEEP:-}" ] && mkdir -p "$KEEP" || trap 'rm -rf "$work"' EXIT
export abi CC RUN work conf="$UP/conf/$system.ini"

one() {
  local n flags b
  n="$(basename "$1" .c)"; b="$work/$n"
  flags="$(sed -n '1s|^// FLAGS: *||p' "$1")"
  # shellcheck disable=SC2086
  if ! "$CC/ccomp" -conf "$conf" -stdlib "$CC/runtime" -I "$CC/runtime/include" $flags ${DEFS:-} -E "$1" > "$b.i" 2> "$b.log" ||
     ! "$CC/ccomp" -conf "$conf" -stdlib "$CC/runtime" ${flags//-D*/} -S "$b.i" -o "$b.up.s" 2>> "$b.log"
  then echo "rejected by upstream: $n"; return; fi
  # shellcheck disable=SC2086
  if ! "$RUN" "$abi" -S "$b.lean.s" ${flags//-D*/} "$b.i" 2> "$b.err"; then
    echo "FAIL $n: $(head -c 300 "$b.err" | tr '\n' ' ')"
  elif cmp -s <(tail -n +3 "$b.up.s") <(tail -n +3 "$b.lean.s"); then echo "same $n"
  else
    diff "$b.up.s" "$b.lean.s" > "$b.diff"
    echo "DIFF $n: $(grep -c '^[<>]' "$b.diff") lines"
  fi
}
export -f one

[ $# -gt 0 ] || set -- "$repo"/tests/c/*.c
printf '%s\0' "$@" | xargs -0 -P "${JOBS:-4}" -I{} bash -c 'one "$1"' _ {} | sort > "$work/results"
grep -v '^same' "$work/results"
echo "$abi: $(grep -c '^same' "$work/results") identical, $(grep -c '^DIFF' "$work/results") different," \
  "$(grep -c '^FAIL' "$work/results") failed, $(grep -c '^rejected' "$work/results") rejected by upstream"
[ "$(grep -vc '^same\|^rejected' "$work/results")" -eq 0 ]
