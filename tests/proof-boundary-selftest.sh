#!/usr/bin/env bash
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
work="$(mktemp -d "${TMPDIR:-/tmp}/lcc-proof-boundary-selftest.XXXXXX")"
trap 'printf "Proof boundary self-test artifacts: %s\n" "$work"' EXIT

for stage in rg perl; do
  status=0
  bash -c '
    set -euo pipefail
    if [ "$1" = rg ]; then
      rg() { return 2; }
      export -f rg
    else
      perl() { return 1; }
      export -f perl
    fi
    bash "$2/tools/check-proof-boundary.sh" --scan-only
  ' bash "$stage" "$root" > "$work/$stage.log" 2>&1 || status=$?
  test "$status" -ne 0
  if [ "$stage" = rg ]; then
    grep -Fq 'proof source search failed:' "$work/$stage.log"
  else
    grep -Fq 'proof source stripping failed:' "$work/$stage.log"
  fi
  if grep -Fq 'proof boundary source scan passed' "$work/$stage.log"; then
    printf 'scanner failure was reported as success: %s\n' "$stage" >&2
    exit 1
  fi
done

bash "$root/tools/check-proof-boundary.sh" --scan-only > "$work/success.log" 2>&1
grep -Fq 'proof boundary source scan passed' "$work/success.log"
printf 'proof boundary self-test passed (stripper and search failures rejected)\n'
