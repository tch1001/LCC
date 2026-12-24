#!/usr/bin/env bash
# Run the words of the verified loader on another CPU model: load programs with
# `Machine.load`, write their first states to files, and execute these in
# Unicorn against a small library. Output and exit status must agree with
# clang, or with x86-64 CompCert where clang rejects the source.
#
#   COMPCERT_ROOT=... tests/aarch64-image.sh [linux|macos]
#
# Needs the dumps that tests/aarch64-compare.sh leaves behind.
set -uo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
system=${1:-linux}
work=${WORK:-$repo/.lake/aarch64-compare/$system}
cd "$repo"
ulimit -s unlimited 2>/dev/null || ulimit -s "$(ulimit -Hs)"
images=() programs=()
rm -f "$work"/*.mem "$work"/*.mem.bin
for dump in "$work"/*.dump; do images+=("$dump" "${dump%.dump}.mem"); done
${LEAN_JOB:-} lake env lean --tstack=4000000 --run tests/AArch64Compare.lean image "$system" "${images[@]}" || exit 1
for state in "$work"/*.mem; do
  name=$(basename "$state" .mem)
  file=tests/c/$name.c; [ -f "$file" ] || file=tests/aarch64-upstream/c/$name.c
  programs+=("$name=$file")
done
LIMIT=${LIMIT:-300} python3 tests/aarch64-image.py "$system" "$work" "${programs[@]}"
