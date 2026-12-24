#!/usr/bin/env bash
# Does the checker of the raw-text theorems for x86-64 notice a changed image?
# For each C file and each of -pie and -no-pie: link the image with lcc, make
# changed copies of it (tests/audit-mutants.py), give all of them to the
# compiled tests/integration/TextCorpus.lean, and run every accepted copy
# next to the result that the evaluator gives the text. The native runs are
# inside bwrap without network and with a read-only file system.
#
#   usage: TEXT=<compiled TextCorpus> tests/audit-mutants.sh [FILE.c ...]
#
# RANDOM_COPIES (150) copies with one changed bit each, SEED (1), BUDGET
# (1000000) steps for the evaluation of the text, OUT keeps the work files.
# The script fails if an accepted copy that was changed inside a function or a
# variable of the program runs differently. Accepted copies that were changed
# elsewhere and run differently are listed: the theorem starts at `main` and
# assumes what the loader and the start-up code do (`Caller`).
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
lcc=${LCC:-.lake/build/bin/lcc}
runtime=${RUNTIME:-${COMPCERT_ROOT:-..}/runtime}
text=${TEXT:?TEXT must name the compiled tests/integration/TextCorpus.lean}
work=${OUT:-$(mktemp -d "${TMPDIR:-/tmp}/audit-mutants.XXXXXX")}
[ -n "${OUT:-}" ] || trap 'rm -rf "$work"' EXIT
mkdir -p "$work"
[ $# -gt 0 ] || set -- tests/c/13_globals_init.c tests/c/15_printf.c tests/c/05_switch.c tests/c/18_float.c
ulimit -s unlimited
export CCOMP_INCLUDE="$runtime/include" SYSTEM_HEADERS=1
bad=0
for src in "$@"; do
  name=$(basename "$src" .c)
  # shellcheck disable=SC2046
  flags=$(sed -n '1s|^// FLAGS: *||p' "$src")
  for model in -pie -no-pie; do
    dir=$work/$name$model
    rm -rf "$dir"; mkdir -p "$dir/copies"
    # shellcheck disable=SC2086
    "$lcc" $flags -stdlib "$runtime" "$model" "$src" -o "$dir/image"
    # shellcheck disable=SC2086
    "$lcc" $flags -c "$src" -o "$dir/program.o"
    "$text" "${BUDGET:-1000000}" "$dir" "$src" "$dir/image" > "$dir/original"
    if ! grep -q "^$name.c $dir/image accepted" "$dir/original"; then
      echo "$name $model: the image itself is not accepted"; continue
    fi
    python3 -I tests/audit-mutants.py make "$dir/image" "$dir/program.o" "$dir/copies" "${RANDOM_COPIES:-150}" "${SEED:-1}" > /dev/null
    cut -f1 "$dir/copies/list" | sed "s|^|$dir/copies/|" | xargs "$text" "${BUDGET:-1000000}" - "$src" > "$dir/checked"
    sed -n "s|^$name.c \($dir/copies/[^ :]*\) accepted.*|\1 accepted|p" "$dir/checked" | sort -u > "$dir/results"
    : > "$dir/native"
    while read -r copy _; do
      status=0
      timeout -k 1 5 bwrap --ro-bind / / --dev /dev --tmpfs /tmp --unshare-all --die-with-parent "$copy" \
        > "$dir/out" 2> /dev/null < /dev/null || status=$?
      echo "exit $status" >> "$dir/out"
      if cmp -s "$dir/out" "$dir/$name.c.out"; then echo "$copy same"; else echo "$copy other"; fi >> "$dir/native"
    done < "$dir/results"
    echo "### $name $model: $(wc -l < "$dir/copies/list") copies"
    python3 -I tests/audit-mutants.py table "$dir/copies" "$dir/results" "$dir/native" || bad=1
    rm -rf "$dir/copies"/*-[0-9]*
  done
done
exit $bad
