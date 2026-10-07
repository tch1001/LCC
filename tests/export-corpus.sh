#!/usr/bin/env bash
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
compiler="${CLIGHTGEN:-$root/.lake/build/bin/clightgen}"
export COMPCERT_CONFIG="${COMPCERT_CONFIG:-$root/../compcert.ini}"
work="$(mktemp -d "${TMPDIR:-/tmp}/lcc-export-corpus.XXXXXX")"
trap 'printf "Export corpus artifacts: %s\n" "$work"' EXIT

test -x "$compiler"
sha256sum "$compiler" > "$work/compiler.sha256"
find "$root/tests/c" -maxdepth 1 -type f -name '*.c' -print | sort > "$work/selected.txt"
count="$(wc -l < "$work/selected.txt")"
test "$count" -ge 84
printf 'source\tmode\tstatus\n' > "$work/results.tsv"
passed=0
failed=0

while IFS= read -r source; do
  stem="$(basename "$source" .c)"
  flags="$(sed -n 's|^// *FLAGS: *||p' "$source" | head -1)"
  extra=()
  if [ -n "$flags" ]; then read -r -a extra <<< "$flags"; fi
  sha256sum "$source" >> "$work/sources.sha256"
  for mode in clight csyntax; do
    output="$work/$stem-$mode"
    status=0
    timeout --kill-after=5s 90s "$compiler" "-$mode" -canonical-idents \
      "${extra[@]}" -o "$output.v" "$source" \
      > "$output.stdout" 2> "$output.stderr" || status=$?
    if [ "$status" -eq 0 ] && [ -s "$output.v" ] &&
        grep -Fq 'Definition prog :' "$output.v"; then
      passed=$((passed + 1))
      printf '%s\t%s\tPASS\n' "$stem" "$mode" >> "$work/results.tsv"
    else
      failed=$((failed + 1))
      printf '%s\t%s\tFAIL:%s\n' "$stem" "$mode" "$status" | tee -a "$work/results.tsv"
      cat "$output.stderr" >&2
    fi
  done
done < "$work/selected.txt"

sha256sum -c "$work/compiler.sha256"
sha256sum -c "$work/sources.sha256" > "$work/source-check.log"
find "$work" -type f ! -name artifacts.sha256 -print0 | sort -z |
  xargs -0 sha256sum -- > "$work/artifacts.sha256"
printf 'canonical export corpus: %s passed, %s failed, %s sources, %s modes\n' \
  "$passed" "$failed" "$count" 2
test "$failed" -eq 0
test "$passed" -eq "$((count * 2))"
