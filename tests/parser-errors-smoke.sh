#!/usr/bin/env bash
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
compiler="${LCC:-$root/.lake/build/bin/lcc}"
ccomp="${CCOMP:-$root/../ccomp}"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
unset COMPCERT_CONFIG

[ -x "$compiler" ] || { printf 'no lcc at %s\n' "$compiler" >&2; exit 1; }
[ -x "$ccomp" ] || { printf 'no ccomp at %s\n' "$ccomp" >&2; exit 1; }

check_failure() {
  local name="$1" expected="$2"
  local source="$work/$name.i"
  local tool output headline status

  for tool in "$ccomp" "$compiler"; do
    output="$work/$name-$(basename "$tool").out"
    status=0
    "$tool" -S "$source" -o "$work/$name.s" >"$output" 2>&1 || status=$?
    if [ "$status" -eq 0 ]; then
      printf 'unexpected parser success: %s on %s\n' "$tool" "$source" >&2
      exit 1
    fi
    headline="$(grep -m1 'syntax error' "$output")"
    headline="${headline#ccomp: error: }"
    if [ "$headline" != "$expected" ]; then
      printf 'unexpected parser report from %s\nexpected: %s\nactual:   %s\n' \
        "$tool" "$expected" "$headline" >&2
      cat "$output" >&2
      exit 1
    fi
  done
}

printf 'int f(void) {' > "$work/eof.i"
check_failure eof "$work/eof.i:1:14: syntax error after '{' and before ''."

printf '# 40 "mapped.c"\nint f(void) {' > "$work/line-marker.i"
check_failure line-marker \
  "mapped.c:40:14: syntax error after '{' and before ''."

printf '# 12 "mapped.c"\nint f(void) { "a" "b" return 0; }\n' > "$work/merged.i"
check_failure merged \
  "mapped.c:12:23: syntax error after '\"b\"' and before 'return'."

printf '%s\n' 'parser error checks passed'
