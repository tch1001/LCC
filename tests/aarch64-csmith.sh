#!/usr/bin/env bash
# Compares lcc-aarch64 with upstream CompCert, as tests/aarch64-c-compare.sh
# does, on random programs of Csmith.
#
#   tests/aarch64-csmith.sh (linux|macos) FIRST LAST     (seeds)
#
# CSMITH is the prefix of its installation, CSMITH_OPTS are generator options.
# Programs that show a difference are kept in $KEEP, if set. With DUMPS=1 the
# intermediate programs are compared instead (tests/aarch64-dumps.sh).
set -u
repo="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
system="${1:?linux or macos}" first="${2:?first seed}" last="${3:?last seed}"
CSMITH="${CSMITH:-$HOME/.local/csmith/usr}"
[ -x "$CSMITH/bin/csmith" ] || { echo "no $CSMITH/bin/csmith" >&2; exit 2; }
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
mkdir "$work/csmith"
cd "$work" || exit 2
failed=0 total=0 compare=aarch64-c-compare.sh
[ -z "${DUMPS:-}" ] || compare=aarch64-dumps.sh
# In portions, since the outputs of 50 programs take about 100 MB.
for ((at = first; at <= last; at += 50)); do
  files=()
  for ((seed = at; seed <= last && seed < at + 50; seed++)); do
    # shellcheck disable=SC2086
    "$CSMITH/bin/csmith" --seed "$seed" ${CSMITH_OPTS:-} > "$work/csmith/$seed.c" || exit 2
    files+=("$work/csmith/$seed.c")
  done
  KEEP="$work/out" FLAGS="-w -fstruct-passing -fpacked-structs -I$CSMITH/include/csmith ${FLAGS:-}" \
    bash "$repo/tests/$compare" "$system" "${files[@]}" > "$work/log" || failed=1
  grep '^[A-Z]' "$work/log" | while read -r _ name _; do
    name="${name%:}"
    [ -z "${KEEP:-}" ] || { mkdir -p "$KEEP"; cp "$work/csmith/${name#csmith-}.c" "$KEEP/$system-${name#csmith-}.c"; }
  done
  grep '^[A-Z]' "$work/log"
  tail -n 1 "$work/log"
  total=$((total + ${#files[@]}))
  rm -rf "$work/out" "$work/csmith"/*
done
echo "$system: seeds $first to $last, $total programs, $([ "$failed" -eq 0 ] && echo "no difference" || echo "see above")"
exit "$failed"
