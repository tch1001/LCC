#!/usr/bin/env bash
# Compares the reference interpreter of lcc-aarch64 (-interp, the executable
# semantics of CompCert C) with that of upstream CompCert for AArch64: output,
# messages and status.
#
#   tests/aarch64-interp.sh (linux|macos) [FILE.c ...]    (default: tests/c,
#       tests/aarch64-upstream/c and $COMPCERT_ROOT/test/regression)
#
# Programs that take upstream longer than TIMEOUT seconds (default 5) are left
# out. See tests/aarch64-c-compare.sh for UPSTREAM, LCC, JOBS and KEEP.
set -u
repo="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
system="${1:?linux or macos}"; shift
UP="${UPSTREAM:-$repo/.lake/upstream}"
export CC="$UP/ccomp-$system" LCC="${LCC:-$repo/.lake/build/bin/lcc-aarch64}"
[ -x "$CC/ccomp" ] || { echo "no $CC/ccomp" >&2; exit 2; }
[ -x "$LCC" ] || { echo "no $LCC; run lake build lcc-aarch64" >&2; exit 2; }
work="${KEEP:-$(mktemp -d)}"
[ -n "${KEEP:-}" ] && mkdir -p "$work" || trap 'rm -rf "$work"' EXIT
export work conf="$UP/conf/$system.ini" TIMEOUT="${TIMEOUT:-5}"

# Upstream breaks long lines of its messages.
plain() { tr -d ' \n' < "$1" | sed 's/main()\./main()/g'; }

one() {
  local n flags expected actual
  n="$(basename "$(dirname "$1")")-$(basename "$1" .c)"
  read -ra flags < <(echo -fall $(sed -n '1s|^// FLAGS: *||p' "$1"))
  set -- -conf "$conf" -stdlib "$CC/runtime" -I "$CC/runtime/include" \
    -DARCH_aarch64 -DMODEL_default "${flags[@]}" -interp "$1"
  timeout "$TIMEOUT" "$CC/ccomp" "$@" > "$work/$n.want" 2>&1
  expected=$?
  if [ "$expected" -eq 124 ]; then echo "slow $n"; return; fi
  timeout $((TIMEOUT * 100)) "$LCC" -interp-fuel 1000000000 -interp-string-limit 1000000 "$@" > "$work/$n.got" 2>&1
  actual=$?
  if [ "$expected" -ne "$actual" ]; then echo "STATUS $n: $actual instead of $expected"
  elif ! cmp -s <(plain "$work/$n.want") <(plain "$work/$n.got") &&
       [ "$n" != regression-switch3 ]  # upstream runs the undefined printf twice
  then echo "OUTPUT $n"
  elif grep -q '^ERROR: Undefined behavior' "$work/$n.want"; then echo "undefined $n"
  else echo "same $n"; fi
}
export -f one plain

if [ $# -eq 0 ]; then
  set -- "$repo"/tests/c/*.c "$repo"/tests/aarch64-upstream/c/*.c
  [ -z "${COMPCERT_ROOT:-}" ] || set -- "$@" "$COMPCERT_ROOT"/test/regression/*.c
fi
printf '%s\0' "$@" | xargs -0 -P "${JOBS:-4}" -I{} bash -c 'one "$1"' _ {} | sort > "$work/results"
grep '^[A-Z]' "$work/results"
count() { grep -c "^$1" "$work/results"; }
echo "$system: $(count same) programs agree, $(count undefined) are undefined for both," \
  "$(count STATUS) with another status, $(count OUTPUT) with other output, $(count slow) left out"
! grep -q '^[A-Z]' "$work/results"
