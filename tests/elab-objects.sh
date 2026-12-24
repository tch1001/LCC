#!/usr/bin/env bash
# The source semantics of units with objects in memory, against real files:
# 1. every preprocessed program of tests/c is accepted by the validator, but
#    for a fixed list with features outside the fragment;
# 2. random units have the exit value that gcc's code has, without and with
#    functions that return structures and compound literals.
# usage: elab-objects.sh [COUNT [SEED]]
# LCC only preprocesses. LEAN_JOB may name a wrapper for lake.
set -euo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
LCC="${LCC:-$root/.lake/build/bin/lcc}"
RUNTIME="${RUNTIME:-$root/../runtime}"
LEAN_JOB="${LEAN_JOB:-}"
count="${1:-200}"
seed="${2:-1}"

# bit-fields, definitions with variable arguments, volatile objects with
# static storage, copies and selections as builtin functions, calls without a
# prototype, alignment
outside="19 22 51 54 61 63 64 65 66 68 72 75 76 80 82"

[ -x "$LCC" ] || { echo "LCC unavailable: $LCC" >&2; exit 1; }
work="$(mktemp -d "${TMPDIR:-/tmp}/elab-objects.XXXXXX")"
mkdir "$work/c" "$work/exe"
cd "$root"

run() {
  (ulimit -s unlimited
    $LEAN_JOB lake env lean --tstack=1000000 --run tests/ElabObjectFiles.lean "$@")
}

for f in tests/c/*.c; do
  flags="$(sed -n 's|^// FLAGS: *||p' "$f" | head -1)"
  # shellcheck disable=SC2086
  "$LCC" $flags -E -I"$RUNTIME/include" "$f" -o "$work/c/$(basename "$f")"
done
run temps 0 "$work"/c/*.c > "$work/corpus.txt"
awk '$2 != "valid" { print $1, $2 }' "$work/corpus.txt" > "$work/refused.txt"
expected="$(tr ' ' '\n' <<< "$outside")"
actual="$(cut -c1-2 "$work/refused.txt")"
if [ "$expected" != "$actual" ]; then
  echo "unexpected list of refused programs:" >&2
  cat "$work/refused.txt" >&2
  exit 1
fi
echo "corpus: $(grep -c ' valid ' "$work/corpus.txt") accepted, $(wc -l < "$work/refused.txt") outside"

for mode in plain temps; do
  python3 tests/elab-random.py "$work/$mode" "$count" "$seed" "$mode"
  for f in "$work/$mode"/*.c; do
    name="$(basename "$f")"
    gcc -std=c11 -w -o "$work/exe/${name%.c}" "$f"
    value=0
    "$work/exe/${name%.c}" || value=$?
    echo "$name valid $value $value"
  done > "$work/gcc.txt"
  if [ "$mode" = temps ]; then option=(temps); else option=(); fi
  run "${option[@]}" 100 "$work/$mode"/*.c > "$work/$mode.txt"
  diff "$work/gcc.txt" "$work/$mode.txt"
  echo "$mode: $count random units agree with gcc"
done
