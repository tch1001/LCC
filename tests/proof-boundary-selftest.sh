#!/usr/bin/env bash
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
work="$(mktemp -d "${TMPDIR:-/tmp}/lcc-proof-boundary-selftest.XXXXXX")"
trap 'printf "Proof boundary self-test artifacts: %s\n" "$work"' EXIT

for stage in rg perl sed sort; do
  status=0
  bash -c '
    set -euo pipefail
    case "$1" in
      rg) rg() { return 2; }; export -f rg ;;
      perl) perl() { return 1; }; export -f perl ;;
      sed) sed() { return 73; }; export -f sed ;;
      sort) sort() { return 72; }; export -f sort ;;
    esac
    bash "$2/tools/check-proof-boundary.sh" --scan-only
  ' bash "$stage" "$root" > "$work/$stage.log" 2>&1 || status=$?
  test "$status" -ne 0
  case "$stage" in
    rg) expected='proof source search failed:' ;;
    perl) expected='proof source stripping failed:' ;;
    sed) expected='proof import discovery failed:' ;;
    sort) expected='proof source inventory sorting failed' ;;
  esac
  grep -Fq "$expected" "$work/$stage.log"
  if grep -Fq 'proof boundary source scan passed' "$work/$stage.log"; then
    printf 'scanner failure was reported as success: %s\n' "$stage" >&2
    exit 1
  fi
done

mkdir -p "$work/fixture/tools" "$work/fixture/LCC/Driver"
cp "$root/tools/check-proof-boundary.sh" "$work/fixture/tools/"
printf '%s\n' 'import LCC.Missing' > "$work/fixture/LCC/Driver/Complements.lean"
: > "$work/fixture/LCC/Driver/CompilerTrace.lean"
status=0
bash "$work/fixture/tools/check-proof-boundary.sh" --scan-only \
  > "$work/missing-local.log" 2>&1 || status=$?
test "$status" -ne 0
grep -Fq 'missing local proof source: LCC/Missing.lean' "$work/missing-local.log"

bash "$root/tools/check-proof-boundary.sh" --scan-only > "$work/success.log" 2>&1
grep -Fq 'proof boundary source scan passed' "$work/success.log"
printf 'proof boundary self-test passed (discovery, sorting, missing source, stripper, and search failures rejected)\n'
