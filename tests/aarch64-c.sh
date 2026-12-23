#!/usr/bin/env bash
# Compiles the C corpus with the verified AArch64 pipeline, for the Linux and
# the Apple ABI, runs the assembly code in the semantics of Asm.v
# (tests/AArch64C.lean) and compares the output and the exit status with a
# native build by the reference ccomp.
#
# The front end uses the data model of LCC/Cparser/Machine.lean, which is
# that of x86-64. It agrees with AArch64 on the layout of all types that the
# corpus uses; char is signed, as on Apple systems.
#
# Usage: tests/aarch64-c.sh [NAME ...]        (default: all of tests/c)
#   TIMEOUT=<seconds>   limit for one run (default 300)
#   JOBS=<n>            runs in parallel (default 4)
set -u
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
CCOMP="${CCOMP:-$root/../ccomp}"
RUNTIME="${RUNTIME:-$root/../runtime}"
export CCOMP RUNTIME TIMEOUT="${TIMEOUT:-300}" RUN="${RUN:-$root/.lake/build/bin/aarch64-run}"

# Functions that read their own variadic arguments: va_start has no semantics
# before the expansion of builtins.
export UNSUPPORTED=" 22_varargs 51_miniprintf 75_varargs_promotions 76_varargs_register_spill "

[ -x "$CCOMP" ] || { echo "no ccomp at $CCOMP" >&2; exit 2; }
[ -x "$RUN" ] || { echo "no $RUN; run lake build aarch64-run" >&2; exit 2; }
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
export WORK="$work"

one() {
  local source="$1" name flags abi want got
  name="$(basename "$source" .c)"
  mkdir -p "$WORK/$name"
  flags="$(sed -n '1s|^// FLAGS: *||p' "$source")"
  # shellcheck disable=SC2086
  if ! "$CCOMP" -stdlib "$RUNTIME" -I "$RUNTIME/include" $flags -o "$WORK/$name/native" "$source" \
      -lm > "$WORK/$name/log" 2>&1 ||
     ! "$CCOMP" -I "$RUNTIME/include" $flags -E "$source" > "$WORK/$name/$name.i" 2>> "$WORK/$name/log"
  then echo "FAIL $name reference"; return; fi
  timeout "$TIMEOUT" "$WORK/$name/native" > "$WORK/$name/want" 2> /dev/null
  want=$?
  for abi in linux apple; do
    # shellcheck disable=SC2086
    timeout "$TIMEOUT" "$RUN" "$abi" ${flags//-D*/} "$WORK/$name/$name.i" \
      > "$WORK/$name/$abi" 2> "$WORK/$name/$abi.err"
    got=$?
    if [ "$got" = "$want" ] && cmp -s "$WORK/$name/want" "$WORK/$name/$abi"; then
      case "$UNSUPPORTED" in
        *" $name "*) echo "FAIL $name $abi: listed as unsupported but passes" ;;
        *) echo "pass $name $abi" ;;
      esac
    elif [[ "$UNSUPPORTED" == *" $name "* ]] && [ "$got" = 123 ] &&
         grep -q '^stuck: unsupported external function __builtin_va_start$' "$WORK/$name/$abi.err"; then
      echo "skip $name $abi: va_start"
    elif [ "$got" = 123 ] && grep -q '^stuck: ' "$WORK/$name/$abi.err" &&
         timeout "$TIMEOUT" "$CCOMP" -I "$RUNTIME/include" $flags -interp "$source" 2>&1 |
           grep -q '^ERROR: Undefined behavior'; then
      echo "skip $name $abi: undefined behavior according to ccomp -interp"
    elif [ "$got" = 124 ] && [ ! -s "$WORK/$name/$abi.err" ]; then
      echo "FAIL $name $abi: no result in $TIMEOUT s"
    else
      echo "FAIL $name $abi: status $got, expected $want; $(head -c 300 "$WORK/$name/$abi.err" | tr '\n' ' ')"
    fi
  done
}
export -f one

sources=()
if [ $# -eq 0 ]; then sources=("$here"/c/*.c)
else for name in "$@"; do
  [ -f "$here/c/${name%.c}.c" ] || { echo "no test $name" >&2; exit 2; }
  sources+=("$here/c/${name%.c}.c")
done; fi

printf '%s\0' "${sources[@]}" | xargs -0 -P "${JOBS:-4}" -I{} bash -c 'one "$1"' _ {} |
  tee "$work/results" | grep --line-buffered -v '^pass'
passed=$(grep -c '^pass' "$work/results")
skipped=$(grep -c '^skip' "$work/results")
failed=$(grep -c '^FAIL' "$work/results")
echo "passed $passed, skipped $skipped, failed $failed"
[ "$failed" -eq 0 ] && [ $((passed + skipped)) -eq $((2 * ${#sources[@]})) ]
