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
# Every compiler invocation and every test binary runs under `timeout`.
# Completion markers distinguish a real timeout from a program that exits
# with status 124.  A successful compiler must also produce the requested
# assembly file or executable before the harness compares or runs it.
#
# Usage: tests/run.sh [-v] [name-filter ...]
#   TIMEOUT=<seconds>  per-compiler-invocation limit (default 600)
#   RUNTIMEOUT=<secs>  per-test-binary limit (default 120)
#   TEST_DIR=<path>     corpus directory (default tests/c; used by selftest)
set -u

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"

CCOMP="${CCOMP:-/home/degen2/lcc/ccomp}"
LCC="${LCC:-$root/.lake/build/bin/lcc}"
RUNTIME="${RUNTIME:-/home/degen2/lcc/runtime}"
TIMEOUT="${TIMEOUT:-600}"
RUNTIMEOUT="${RUNTIMEOUT:-120}"
TIMEOUT_KILL_AFTER="${TIMEOUT_KILL_AFTER:-5}"
TEST_DIR="${TEST_DIR:-$here/c}"

verbose=0
if [ "${1:-}" = "-v" ]; then verbose=1; shift; fi

[ -x "$CCOMP" ] || { echo "no ccomp at $CCOMP" >&2; exit 1; }
[ -x "$LCC" ]   || { echo "no lcc at $LCC (run: lake build lcc)" >&2; exit 1; }
[ -d "$TEST_DIR" ] || { echo "no test corpus at $TEST_DIR" >&2; exit 1; }
command -v timeout >/dev/null 2>&1 || { echo "no timeout command" >&2; exit 1; }
command -v python3 >/dev/null 2>&1 || { echo "no python3 command" >&2; exit 1; }
timeout --kill-after="$TIMEOUT_KILL_AFTER" "$TIMEOUT" true >/dev/null 2>&1 || {
  echo "invalid TIMEOUT or TIMEOUT_KILL_AFTER" >&2
  exit 1
}
timeout --kill-after="$TIMEOUT_KILL_AFTER" "$RUNTIMEOUT" true >/dev/null 2>&1 || {
  echo "invalid RUNTIMEOUT or TIMEOUT_KILL_AFTER" >&2
  exit 1
}

work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

sources=()
declare -A seen_sources=()
shopt -s nullglob
if [ $# -gt 0 ]; then
  for pat in "$@"; do
    matches=("$TEST_DIR"/*"$pat"*.c)
    if [ ${#matches[@]} -eq 0 ]; then
      echo "no tests match filter: $pat" >&2
      exit 2
    fi
    for f in "${matches[@]}"; do
      if [ -z "${seen_sources[$f]+x}" ]; then
        sources+=("$f")
        seen_sources[$f]=1
      fi
    done
  done
else
  sources=("$TEST_DIR"/*.c)
fi
shopt -u nullglob
[ ${#sources[@]} -gt 0 ] || { echo "no C tests in $TEST_DIR" >&2; exit 2; }

timed_status=0
timed_completed=0
timed_out=0
run_timed() {
  local limit="$1" run_dir="$2" stdout_file="$3" stderr_file="$4"
  shift 4
  local status_file="$run_dir/.timed-status"
  local wrapper_status

  rm -f "$status_file"
  timeout --kill-after="$TIMEOUT_KILL_AFTER" "$limit" bash -c '
    status_file=$1
    run_dir=$2
    shift 2
    cd "$run_dir" || exit 125
    "$@"
    status=$?
    printf "%s\n" "$status" >"$status_file" || exit 125
    exit "$status"
  ' bash "$status_file" "$run_dir" "$@" >"$stdout_file" 2>"$stderr_file"
  wrapper_status=$?

  if [ -r "$status_file" ] && IFS= read -r timed_status <"$status_file"; then
    timed_completed=1
    timed_out=0
  else
    timed_status=$wrapper_status
    timed_completed=0
    timed_out=1
  fi
}

runtime_kind=""
runtime_status=0
runtime_completed=0
runtime_timed_out=0
run_executable() {
  local run_dir="$1"
  local meta_file="$run_dir/run.meta"
  rm -f "$meta_file"
  run_timed "$RUNTIMEOUT" "$run_dir" "$run_dir/run.out" "$run_dir/run.err" \
    python3 -c '
import subprocess
import sys

meta_path = sys.argv[1]
result = subprocess.run(sys.argv[2:])
if result.returncode < 0:
    kind = "signal"
    code = -result.returncode
    shell_status = 128 + code
else:
    kind = "exit"
    code = result.returncode
    shell_status = code
with open(meta_path, "w", encoding="ascii") as meta:
    meta.write(f"{kind} {code}\n")
raise SystemExit(shell_status)
' "$meta_file" ./u.exe

  runtime_completed=$timed_completed
  runtime_timed_out=$timed_out
  runtime_status=$timed_status
  runtime_kind=""
  if [ "$runtime_completed" -eq 1 ]; then
    if ! read -r runtime_kind runtime_status <"$meta_file"; then
      runtime_kind="harness-failure"
    fi
  fi
}

diagnostic() {
  { cat "$1"; cat "$2"; } | head -c 200 | tr '\n' ' '
}

pass_asm=0; fail_asm=0; pass_ws=0; fail_ws=0; pass_run=0; fail_run=0
norm()  { sed -e 's/[[:space:]][[:space:]]*/ /g' -e 's/^[[:space:]]*//' "$1"; }
normr() { sed -e 's/[[:space:]][[:space:]]*/ /g' -e 's/^[[:space:]]*//' \
              -e 's/%[a-z0-9]*/%R/g' "$1"; }

printf '%-26s %-11s %-11s %-22s %s\n' TEST ASM ASM-CLASS RUN NOTE
printf '%s\n' "--------------------------------------------------------------------------------------"

test_index=0
for src in "${sources[@]}"; do
  test_index=$((test_index+1))
  name="$(basename "$src" .c)"
  ref_dir="$work/$test_index/ref"
  new_dir="$work/$test_index/new"
  mkdir -p "$ref_dir" "$new_dir"
  cp "$src" "$ref_dir/u.c"
  cp "$src" "$new_dir/u.c"

  # --- assembly ---------------------------------------------------------
  flags=$(sed -n 's|^// *FLAGS: *||p' "$src" | head -1)
  extra=()
  if [ -n "$flags" ]; then
    read -r -a extra <<<"$flags"
  fi

  run_timed "$TIMEOUT" "$ref_dir" "$ref_dir/S.out" "$ref_dir/S.err" \
    "$CCOMP" "${extra[@]}" -S u.c -o u.s
  rc_ref_s=$timed_status; completed_ref_s=$timed_completed; timeout_ref_s=$timed_out
  run_timed "$TIMEOUT" "$new_dir" "$new_dir/S.out" "$new_dir/S.err" \
    "$LCC" "${extra[@]}" -S u.c -o u.s
  rc_new_s=$timed_status; completed_new_s=$timed_completed; timeout_new_s=$timed_out

  asm="?"; asmws="-"
  note=""
  if [ "$timeout_ref_s" -eq 1 ]; then
    asm="CCOMP-TIMEOUT"
    note="ccomp did not finish within ${TIMEOUT}s"
  elif [ "$completed_ref_s" -ne 1 ] || [ "$rc_ref_s" -ne 0 ]; then
    asm="CCOMP-FAIL"
    note="$(diagnostic "$ref_dir/S.out" "$ref_dir/S.err")"
  elif [ ! -f "$ref_dir/u.s" ]; then
    asm="CCOMP-NO-ASM"
    note="ccomp exited successfully without producing u.s"
  elif [ "$timeout_new_s" -eq 1 ]; then
    asm="LCC-TIMEOUT"
    note="lcc did not finish within ${TIMEOUT}s"
  elif [ "$completed_new_s" -ne 1 ] || [ "$rc_new_s" -ne 0 ]; then
    asm="LCC-FAIL"
    note="$(diagnostic "$new_dir/S.out" "$new_dir/S.err")"
  elif [ ! -f "$new_dir/u.s" ]; then
    asm="LCC-NO-ASM"
    note="lcc exited successfully without producing u.s"
  elif diff -q "$ref_dir/u.s" "$new_dir/u.s" >/dev/null; then
    asm="identical"; asmws="identical"
  else
    asm="DIFF($(diff "$ref_dir/u.s" "$new_dir/u.s" | grep -c '^[<>]'))"
    if   diff -q <(norm "$ref_dir/u.s")  <(norm "$new_dir/u.s")  >/dev/null; then
      asmws="tabs"
    elif diff -q <(normr "$ref_dir/u.s") <(normr "$new_dir/u.s") >/dev/null; then
      asmws="registers"
    elif diff -q <(normr "$ref_dir/u.s" | sort) <(normr "$new_dir/u.s" | sort) >/dev/null; then
      asmws="ordering"
    else
      asmws="DIFF($(diff <(normr "$ref_dir/u.s") <(normr "$new_dir/u.s") | grep -c '^[<>]'))"
      note="asm differs"
    fi
    if [ $verbose -eq 1 ]; then
      diff -u "$ref_dir/u.s" "$new_dir/u.s" | head -40
    fi
  fi
  case "$asm" in identical) pass_asm=$((pass_asm+1));; *) fail_asm=$((fail_asm+1));; esac
  case "$asmws" in identical|tabs|registers|ordering) pass_ws=$((pass_ws+1));; *) fail_ws=$((fail_ws+1));; esac

  # --- full compile, link and run --------------------------------------
  run_timed "$TIMEOUT" "$ref_dir" "$ref_dir/C.out" "$ref_dir/C.err" \
    "$CCOMP" "${extra[@]}" u.c -o u.exe "-L$RUNTIME"
  rc_ref_c=$timed_status; completed_ref_c=$timed_completed; timeout_ref_c=$timed_out
  run_timed "$TIMEOUT" "$new_dir" "$new_dir/C.out" "$new_dir/C.err" \
    "$LCC" "${extra[@]}" u.c -o u.exe "-L$RUNTIME"
  rc_new_c=$timed_status; completed_new_c=$timed_completed; timeout_new_c=$timed_out

  run="?"
  if [ "$timeout_ref_c" -eq 1 ]; then
    run="CCOMP-TIMEOUT"
    [ -n "$note" ] || note="ccomp compile/link exceeded ${TIMEOUT}s"
  elif [ "$completed_ref_c" -ne 1 ] || [ "$rc_ref_c" -ne 0 ]; then
    run="CCOMP-COMPILE/LINK-FAIL"
    [ -n "$note" ] || note="$(diagnostic "$ref_dir/C.out" "$ref_dir/C.err")"
  elif [ ! -x "$ref_dir/u.exe" ]; then
    run="CCOMP-NO-EXE"
    [ -n "$note" ] || note="ccomp exited successfully without an executable"
  elif [ "$timeout_new_c" -eq 1 ]; then
    run="LCC-TIMEOUT"
    [ -n "$note" ] || note="lcc compile/link exceeded ${TIMEOUT}s"
  elif [ "$completed_new_c" -ne 1 ] || [ "$rc_new_c" -ne 0 ]; then
    run="LCC-COMPILE/LINK-FAIL"
    [ -n "$note" ] || note="$(diagnostic "$new_dir/C.out" "$new_dir/C.err")"
  elif [ ! -x "$new_dir/u.exe" ]; then
    run="LCC-NO-EXE"
    [ -n "$note" ] || note="lcc exited successfully without an executable"
  else
    run_executable "$ref_dir"
    st_ref=$runtime_status; kind_ref=$runtime_kind
    completed_ref_run=$runtime_completed; timeout_ref_run=$runtime_timed_out
    run_executable "$new_dir"
    st_new=$runtime_status; kind_new=$runtime_kind
    completed_new_run=$runtime_completed; timeout_new_run=$runtime_timed_out
    if [ "$timeout_ref_run" -eq 1 ] && [ "$timeout_new_run" -eq 1 ]; then
      run="BOTH-RUN-TIMEOUT"
      note="both executables exceeded ${RUNTIMEOUT}s"
    elif [ "$timeout_ref_run" -eq 1 ]; then
      run="CCOMP-RUN-TIMEOUT"
      note="reference executable exceeded ${RUNTIMEOUT}s"
    elif [ "$timeout_new_run" -eq 1 ]; then
      run="LCC-RUN-TIMEOUT"
      note="lcc executable exceeded ${RUNTIMEOUT}s"
    elif [ "$completed_ref_run" -ne 1 ] || [ "$kind_ref" = "harness-failure" ]; then
      run="CCOMP-RUN-FAIL"
      note="could not obtain reference runtime status"
    elif [ "$completed_new_run" -ne 1 ] || [ "$kind_new" = "harness-failure" ]; then
      run="LCC-RUN-FAIL"
      note="could not obtain lcc runtime status"
    elif [ "$kind_ref" = "signal" ] || [ "$kind_new" = "signal" ]; then
      run="RUNTIME-SIGNAL"
      note="termination ref=$kind_ref:$st_ref lcc=$kind_new:$st_new"
    elif [ "$st_ref" != "$st_new" ]; then
      run="STATUS $st_ref/$st_new"
      note="exit status differs"
    elif ! diff -q "$ref_dir/run.out" "$new_dir/run.out" >/dev/null; then
      run="STDOUT-DIFF (exit $st_ref)"
      note="stdout differs"
      [ $verbose -eq 1 ] && diff -u "$ref_dir/run.out" "$new_dir/run.out" | head -20
    else
      run="ok exit=$st_ref"
    fi
  fi
  case "$run" in ok*) pass_run=$((pass_run+1));; *) fail_run=$((fail_run+1));; esac

  printf '%-26s %-11s %-11s %-22s %s\n' "$name" "$asm" "$asmws" "$run" "$note"
done

printf '%s\n' "--------------------------------------------------------------------------------------"
echo "assembly byte-identical:             $pass_asm   differing: $fail_asm"
echo "assembly explained (tabs/regs/order): $pass_ws   unexplained: $fail_ws"
echo "run matches (status + stdout):       $pass_run   differing: $fail_run"
echo "tests selected:                       ${#sources[@]}"
[ $fail_ws -eq 0 ] && [ $fail_run -eq 0 ]
