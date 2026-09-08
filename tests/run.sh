#!/usr/bin/env bash
# Differential test: LCC (`lake exe lcc`) against CompCert (`ccomp`).
#
# For every tests/c/*.c file:
#   1. `ccomp -S` and `lcc -S`, then diff the two `.s` files;
#   2. `ccomp` and `lcc` full compile + link, then run both binaries and
#      compare exit status and stdout.
#
# Both compilers are run in their own directory on an identically named
# copy of the source with identical arguments, so `PrintAsmaux`'s
# `# Command line:` banner is the same on both sides and the `.s` files
# can be compared byte for byte.
#
# A test file may request extra compiler options with a first line
#   // FLAGS: -fstruct-passing
# which is passed to both compilers.
#
# ASM is the *exact* byte comparison.  ASM-CLASS classifies a difference:
#
#   tabs        identical once runs of whitespace are collapsed — the two
#               known one-character deviations of `LCC/Backend/PrintAsm.lean`
#               (`.data`/`.section` without the leading tab, `.globl name`
#               with a space instead of a tab for variables)
#   registers   identical once register names are also normalised — the
#               register allocator picked other colours
#   ordering    identical once the lines are also sorted — mostly the order
#               of `__stringlit_N` globals (OCaml `Hashtbl.fold` order)
#   DIFF(n)     a real difference; see docs/progress/Frontend-e2e.md
#
# Usage: tests/run.sh [-v] [name-filter ...]
set -u

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"

CCOMP="${CCOMP:-/home/degen2/lcc/ccomp}"
LCC="${LCC:-$root/.lake/build/bin/lcc}"
RUNTIME="${RUNTIME:-/home/degen2/lcc/runtime}"

verbose=0
if [ "${1:-}" = "-v" ]; then verbose=1; shift; fi

[ -x "$CCOMP" ] || { echo "no ccomp at $CCOMP" >&2; exit 1; }
[ -x "$LCC" ]   || { echo "no lcc at $LCC (run: lake build lcc)" >&2; exit 1; }

work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/ref" "$work/new"

sources=()
if [ $# -gt 0 ]; then
  for pat in "$@"; do
    for f in "$here"/c/*"$pat"*.c; do [ -e "$f" ] && sources+=("$f"); done
  done
else
  for f in "$here"/c/*.c; do sources+=("$f"); done
fi

pass_asm=0; fail_asm=0; pass_ws=0; fail_ws=0; pass_run=0; fail_run=0
norm()  { sed -e 's/[[:space:]][[:space:]]*/ /g' -e 's/^[[:space:]]*//' "$1"; }
normr() { sed -e 's/[[:space:]][[:space:]]*/ /g' -e 's/^[[:space:]]*//' \
              -e 's/%[a-z0-9]*/%R/g' "$1"; }

printf '%-26s %-11s %-11s %-22s %s\n' TEST ASM ASM-CLASS RUN NOTE
printf '%s\n' "--------------------------------------------------------------------------------------"

for src in "${sources[@]}"; do
  name="$(basename "$src" .c)"
  cp "$src" "$work/ref/u.c"
  cp "$src" "$work/new/u.c"

  # --- assembly ---------------------------------------------------------
  flags=$(sed -n 's|^// *FLAGS: *||p' "$src" | head -1)
  # shellcheck disable=SC2206
  extra=($flags)

  ( cd "$work/ref" && "$CCOMP" "${extra[@]+"${extra[@]}"}" -S u.c -o u.s ) >"$work/ref/S.out" 2>&1
  rc_ref_s=$?
  ( cd "$work/new" && "$LCC"   "${extra[@]+"${extra[@]}"}" -S u.c -o u.s ) >"$work/new/S.out" 2>&1
  rc_new_s=$?

  asm="?"; asmws="-"
  note=""
  if [ $rc_ref_s -ne 0 ]; then
    asm="ccomp-fail"
  elif [ $rc_new_s -ne 0 ]; then
    asm="LCC-FAIL"
    note="$(head -c 200 "$work/new/S.out" | tr '\n' ' ')"
  elif diff -q "$work/ref/u.s" "$work/new/u.s" >/dev/null; then
    asm="identical"; asmws="identical"
  else
    asm="DIFF($(diff "$work/ref/u.s" "$work/new/u.s" | grep -c '^[<>]'))"
    if   diff -q <(norm "$work/ref/u.s")  <(norm "$work/new/u.s")  >/dev/null; then
      asmws="tabs"
    elif diff -q <(normr "$work/ref/u.s") <(normr "$work/new/u.s") >/dev/null; then
      asmws="registers"
    elif diff -q <(normr "$work/ref/u.s" | sort) <(normr "$work/new/u.s" | sort) >/dev/null; then
      asmws="ordering"
    else
      asmws="DIFF($(diff <(normr "$work/ref/u.s") <(normr "$work/new/u.s") | grep -c '^[<>]'))"
      note="asm differs"
    fi
    if [ $verbose -eq 1 ]; then
      diff -u "$work/ref/u.s" "$work/new/u.s" | head -40
    fi
  fi
  case "$asm" in identical) pass_asm=$((pass_asm+1));; ccomp-fail) ;; *) fail_asm=$((fail_asm+1));; esac
  case "$asmws" in identical|tabs|registers|ordering) pass_ws=$((pass_ws+1));; -) ;; *) fail_ws=$((fail_ws+1));; esac

  # --- full compile, link and run --------------------------------------
  ( cd "$work/ref" && "$CCOMP" "${extra[@]+"${extra[@]}"}" u.c -o u.exe "-L$RUNTIME" ) >"$work/ref/C.out" 2>&1
  rc_ref_c=$?
  ( cd "$work/new" && "$LCC"   "${extra[@]+"${extra[@]}"}" u.c -o u.exe "-L$RUNTIME" ) >"$work/new/C.out" 2>&1
  rc_new_c=$?

  run="?"
  if [ $rc_ref_c -ne 0 ]; then
    run="ccomp-fail"
  elif [ $rc_new_c -ne 0 ]; then
    run="LCC-LINK-FAIL"
    [ -z "$note" ] && note="$(head -c 200 "$work/new/C.out" | tr '\n' ' ')"
  else
    ( cd "$work/ref" && ./u.exe ) >"$work/ref/run.out" 2>"$work/ref/run.err"
    st_ref=$?
    ( cd "$work/new" && ./u.exe ) >"$work/new/run.out" 2>"$work/new/run.err"
    st_new=$?
    if [ "$st_ref" != "$st_new" ]; then
      run="STATUS $st_ref/$st_new"
      note="exit status differs"
    elif ! diff -q "$work/ref/run.out" "$work/new/run.out" >/dev/null; then
      run="STDOUT-DIFF (exit $st_ref)"
      note="stdout differs"
      [ $verbose -eq 1 ] && diff -u "$work/ref/run.out" "$work/new/run.out" | head -20
    else
      run="ok exit=$st_ref"
    fi
  fi
  case "$run" in ok*) pass_run=$((pass_run+1));; ccomp-fail) ;; *) fail_run=$((fail_run+1));; esac

  printf '%-26s %-11s %-11s %-22s %s\n' "$name" "$asm" "$asmws" "$run" "$note"
done

printf '%s\n' "--------------------------------------------------------------------------------------"
echo "assembly byte-identical:             $pass_asm   differing: $fail_asm"
echo "assembly explained (tabs/regs/order): $pass_ws   unexplained: $fail_ws"
echo "run matches (status + stdout):       $pass_run   differing: $fail_run"
[ $fail_ws -eq 0 ] && [ $fail_run -eq 0 ]
