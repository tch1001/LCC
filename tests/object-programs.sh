#!/usr/bin/env bash
# Compare the typed semantics of objects (LCC/Cparser/ObjectTemp.lean) with the
# executables of CompCert: exit status and standard output. Also report whether
# the check of the transformation driver accepts the program.
# usage: object-programs.sh [FILE.c ...]     (default: tests/c/*.c)
# JOBS programs run at a time (default 4), each for at most LIMIT seconds (60).
# Exit status 1 if a program has a value that differs. A program without a value
# is no failure: the semantics gives none to undefined or unknown behaviour.
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
compcert="${COMPCERT_ROOT:-$root}"
export CCOMP="${CCOMP:-$compcert/ccomp}" RUNTIME="${RUNTIME:-$compcert/runtime}" LIMIT="${LIMIT:-60}"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
export work
[ $# -gt 0 ] || set -- "$root"/tests/c/*.c

JOBS="${JOBS:-4}" "$root/tests/lean-native.sh" "$root/tests/ObjectPrograms.lean" "$work/object-programs"

one() {
  local file="$1" name flags status result
  name="$(basename "$file" .c)"
  local base; base="$(mktemp -d "$work/XXXXXX")"
  flags="$(sed -n 's|^// *FLAGS: *||p' "$file" | head -1)"
  # shellcheck disable=SC2086
  if ! "$CCOMP" $flags -E "$file" > "$base/program.i" 2> /dev/null ||
     ! "$CCOMP" -L"$RUNTIME" $flags -o "$base/program" "$file" -lm > /dev/null 2>&1; then
    echo "$name - none no-reference"; return
  fi
  status=0
  timeout 10 "$base/program" > "$base/expected" 2> /dev/null < /dev/null || status=$?
  result="$(ulimit -v 16000000; timeout "$LIMIT" "$work/object-programs" "$base/program.i" "$base/output" 2> /dev/null)" ||
    result="$(cat "$base/output.check" 2> /dev/null || echo -) timeout"
  case "$result" in
    *' none') echo "$name $result no-value" ;;
    *' timeout') echo "$name $result stopped" ;;
    *) if [ "${result##* }" = "$status" ] && cmp -s "$base/output" "$base/expected"; then
         echo "$name $result same"
       else
         echo "$name $result DIFFERENT (expected $status)"
       fi ;;
  esac
  rm -rf "$base"
}
export -f one

printf '%s\0' "$@" | xargs -0 -P "${JOBS:-4}" -I{} bash -c 'one "$1"' _ {} | sort > "$work/results"
cat "$work/results"
echo "-- check: $(awk '{print $2}' "$work/results" | sort | uniq -c | awk '{printf "%s %s  ", $2, $1}')"
echo "-- value: $(awk '{print $4}' "$work/results" | sort | uniq -c | awk '{printf "%s %s  ", $2, $1}')"
! grep -q DIFFERENT "$work/results"
