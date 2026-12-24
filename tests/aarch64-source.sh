#!/usr/bin/env bash
# Runs tests/AArch64Source.lean on the unedited files of tests/c, for the Linux
# and the Apple ABI. The program prints the output and returns the exit status
# that the theorems of LCC/AArch64/Integration/SourceText.lean give for the
# expanded assembly. Both are compared with a native build: by the x86-64 ccomp
# for Apple, where char is signed too, and by gcc -funsigned-char, or ccomp if
# gcc rejects the program, for Linux.
# tests/aarch64-source.txt records which theorem covers each program, or why
# the program is refused. A change of a verdict is a failure too.
#
# Usage: tests/aarch64-source.sh [NAME ...]        (default: tests/c without LONG)
#   TIMEOUT=<seconds>   limit for one run (default 900)
#   JOBS=<n>            runs in parallel (default 4)
#   VERDICTS=<file>     write the verdicts found to this file
set -u
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
CCOMP="$(realpath "${CCOMP:-$root/../ccomp}")"
RUNTIME="$(realpath "${RUNTIME:-$root/../runtime}")"
RUN="${RUN:-$root/.lake/build/bin/aarch64-source}"
export CCOMP RUNTIME RUN TIMEOUT="${TIMEOUT:-900}" CCOMP_INCLUDE="$RUNTIME/include"
export TABLE="$here/aarch64-source.txt"

# The evaluation of the source takes too long for these.
LONG=" 37_binarytrees 38_fannkuch 39_fft 41_nbody 44_sorts 45_sha1 46_sha256 47_spectralnorm "

[ -x "$CCOMP" ] || { echo "no ccomp at $CCOMP" >&2; exit 2; }
[ -x "$RUN" ] || { echo "no $RUN; run lake build aarch64-source" >&2; exit 2; }
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
export WORK="$work"
cd "$root" || exit 2

one() {
  local name="$1" source="tests/c/$1.c" flags abi want got verdict expected dir="$WORK/$1"
  mkdir -p "$dir"
  flags="$(sed -n '1s|^// FLAGS: *||p' "$source")"
  # shellcheck disable=SC2086
  "$CCOMP" -stdlib "$RUNTIME" -I "$RUNTIME/include" $flags -o "$dir/apple.native" "$source" -lm \
    > "$dir/log" 2>&1 || { echo "FAIL $name reference"; return; }
  # shellcheck disable=SC2086
  gcc -w -O0 -ffp-contract=off -funsigned-char $flags -o "$dir/linux.native" "$source" -lm \
    > /dev/null 2>&1 || cp "$dir/apple.native" "$dir/linux.native"
  for abi in linux apple; do
    # shellcheck disable=SC2086
    timeout "$TIMEOUT" "$RUN" "$abi" "$source" $flags > "$dir/$abi" 2> "$dir/$abi.err"
    got=$?
    if [ "$got" = 124 ] && [ ! -s "$dir/$abi.err" ]; then
      echo "FAIL $name $abi: no result in $TIMEOUT s"; continue
    fi
    verdict="$(tail -n 1 "$dir/$abi.err")"
    printf '%s %s %s\n' "$name" "$abi" "$verdict" >> "$WORK/verdicts"
    expected="$(sed -n "s/^$name $abi //p" "$TABLE")"
    if [ "$verdict" != "$expected" ]; then
      echo "FAIL $name $abi: verdict '$verdict', recorded '$expected'"; continue
    fi
    case "$verdict" in
      refused:*)
        if [ "$got" = 125 ] && [ ! -s "$dir/$abi" ]; then echo "refused $name $abi"
        else echo "FAIL $name $abi: refused with status $got"; fi
        continue ;;
    esac
    timeout "$TIMEOUT" "$dir/$abi.native" > "$dir/want" 2> /dev/null
    want=$?
    if [ "$got" = "$want" ] && cmp -s "$dir/want" "$dir/$abi"; then echo "pass $name $abi"
    else echo "FAIL $name $abi: status $got, expected $want"; fi
  done
}
export -f one

names=()
if [ $# -eq 0 ]; then
  for source in "$here"/c/*.c; do
    name="$(basename "$source" .c)"
    [[ "$LONG" == *" $name "* ]] || names+=("$name")
  done
else for name in "$@"; do
  [ -f "$here/c/${name%.c}.c" ] || { echo "no test $name" >&2; exit 2; }
  names+=("${name%.c}")
done; fi

: > "$work/verdicts"
printf '%s\0' "${names[@]}" | xargs -0 -P "${JOBS:-4}" -I{} bash -c 'one "$1"' _ {} |
  tee "$work/results" | grep --line-buffered '^FAIL'
[ -z "${VERDICTS:-}" ] || sort "$work/verdicts" > "$VERDICTS"
passed=$(grep -c '^pass' "$work/results")
refused=$(grep -c '^refused' "$work/results")
failed=$(grep -c '^FAIL' "$work/results")
echo "passed $passed, refused as recorded $refused, failed $failed"
[ "$failed" -eq 0 ] && [ $((passed + refused)) -eq $((2 * ${#names[@]})) ]
