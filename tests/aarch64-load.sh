#!/usr/bin/env bash
# Run programs in the machine model of LCC/AArch64/Machine: compile a dump of
# Linear code, encode and load it with the verified loader, execute the words
# in memory, and compare the exit status with a native build by clang, which is
# told whether the target's plain char is signed.
#
#   tests/aarch64-load.sh [linux|macos]
#
# Needs the dumps that tests/aarch64-compare.sh leaves behind. A run ends at
# the first call of a library function; such programs are only counted.
set -uo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
system=${1:-linux}
work=${WORK:-$repo/.lake/aarch64-compare/$system}
[ "$system" = linux ] && char=-funsigned-char || char=-fsigned-char
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
cd "$repo"
ulimit -s unlimited 2>/dev/null || ulimit -s "$(ulimit -Hs)"
${LEAN_JOB:-} lake env lean --tstack=4000000 --run tests/AArch64Compare.lean load "$system" "$work"/*.dump >"$tmp/report" || exit 1
declare -A n
bad=0
while IFS= read -r line; do
  name=${line%%:*}
  case $line in
    *"; returns "*)
      got=${line#*"; returns "}; got=$((${got%% *} & 255))
      file=tests/c/$name.c; [ -f "$file" ] || file=tests/aarch64-upstream/c/$name.c
      "${CC:-clang}" -w -O1 -fwrapv -fno-strict-aliasing $char -o "$tmp/x" "$file" -lm 2>"$tmp/log" || { echo "$name: no reference"; bad=1; continue; }
      "$tmp/x" >/dev/null; want=$?
      if [ "$got" = "$want" ]; then kind="same exit status"; else echo "$name: $got instead of $want"; kind="different"; bad=1; fi ;;
    *"; calls "*) kind="reaches a library function" ;;
    *"; still running"*) kind="stopped by the step limit" ;;
    *": loaded"*) echo "$line"; kind="stuck"; bad=1 ;;
    *) kind="not loaded" ;;
  esac
  n[$kind]=$((${n[$kind]:-0} + 1))
done <"$tmp/report"
for kind in "${!n[@]}"; do echo "$system: ${n[$kind]} $kind"; done
exit $bad
