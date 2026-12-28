#!/usr/bin/env bash
# Coverage of tests/c by the typed semantics of objects: a table made from the
# lines of tests/object-programs.sh.
# usage: object-coverage.sh [RESULTS]
# RESULTS is a file with the lines of object-programs.sh; without it the script
# runs object-programs.sh on tests/c (JOBS, LIMIT as there).
#
# "accepted": the check of the transformation driver accepts the unit, so the
# theorem about the driver's output applies to it. "same": the typed run has the
# exit status and the output of CompCert's executable. The class of a refused
# program is read off its preprocessed text and its FLAGS line (a definition
# with `...`, a `volatile` object at file scope, `__packed__`, an option); it is
# a hint, not the reason of the check.
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
compcert="${COMPCERT_ROOT:-$root}"
CCOMP="${CCOMP:-$compcert/ccomp}"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

if [ $# -gt 0 ]; then
  grep -v '^--' "$1" > "$work/results"
else
  "$root/tests/object-programs.sh" | grep -v '^--' > "$work/results" || true
fi

class() {
  local file="$root/tests/c/$1.c" flags
  [ -f "$file" ] || { echo "unknown"; return; }
  flags="$(sed -n 's|^// *FLAGS: *||p' "$file" | head -1)"
  # shellcheck disable=SC2086
  "$CCOMP" $flags -E "$file" > "$work/text.i" 2> /dev/null || { echo "not preprocessed"; return; }
  # own text only: lines after the last line marker of a system header
  awk '/^# [0-9]+ "/ { own = ($3 !~ /^"\/usr\// && $3 !~ /include\//) ; next } own' "$work/text.i" > "$work/own.i"
  if tr '\n' ' ' < "$work/own.i" | grep -Eq '\.\.\. *\) *\{'; then echo "variadic definition"
  elif grep -q '__packed__' "$work/own.i"; then echo "packed structure"
  elif [[ "$flags" == *-funstructured-switch* ]]; then echo "option -funstructured-switch"
  elif grep -Eq '^(static +|extern +)?(const +)?volatile\b|^(static|extern) +[a-z_ ]*\bvolatile\b|^[a-z_ ]+ volatile +[a-z_]+ *(=|;|\[)' "$work/own.i"; then echo "volatile at file scope"
  else echo "other"
  fi
}

total="$(wc -l < "$work/results")"
count() { awk -v c="$1" -v v="$2" '$2 ~ c && $4 ~ v' "$work/results" | wc -l; }
echo "programs: $total"
echo "| Check of the driver | Programs | Same value as ccomp | No value | Stopped | Different |"
echo "|---|---|---|---|---|---|"
for c in accepted late refused rejected -; do
  n="$(awk -v c="$c" '$2 == c' "$work/results" | wc -l)"
  [ "$n" -gt 0 ] || continue
  echo "| $c | $n | $(count "^$c\$" '^same$') | $(count "^$c\$" '^no-value$') | $(count "^$c\$" '^stopped$') | $(count "^$c\$" '^DIFFERENT$') |"
done
echo
echo "| Not accepted | Class | Programs |"
echo "|---|---|---|"
awk '$2 != "accepted" {print $1, $2}' "$work/results" | while read -r name check; do
  echo "$check|$(class "$name")|$name"
done | sort | awk -F'|' '{ k = $1 "|" $2; n[k]++; names[k] = names[k] " " $3 }
  END { for (k in n) { split(k, a, "|"); printf "| %s | %s | %d:%s |\n", a[1], a[2], n[k], names[k] } }' | sort
