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
#   string-labels
#               identical after only complete `.rodata.str1.1` literal-block
#               permutation and content-based `__stringlit_N` renaming
#   DIFF(n)     a real difference; see docs/progress/Frontend-e2e.md
#
# Every compiler invocation and every test binary runs under `timeout`.
# Typed completion markers distinguish ordinary exit statuses, signals, and
# real timeouts.  A successful compiler must also produce the requested
# assembly file or executable before the harness compares or runs it.
#
# Selection is exact by default: each NAME must equal a test's basename
# (`01_return42.c`) or stem (`01_return42`).  Intentional shell-pattern
# selection against basenames or stems is available as `--glob PATTERN`;
# quote PATTERN at the shell.
# Repeated and overlapping selectors are deduplicated.
#
# Usage: tests/run.sh [-v] [NAME ...] [--glob PATTERN ...]
#   TIMEOUT=<seconds>  per-compiler-invocation limit (default 600)
#   RUNTIMEOUT=<secs>  per-test-binary limit (default 120)
#   TEST_DIR=<path>     corpus directory (default tests/c; used by selftest)
set -u

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"

CCOMP="${CCOMP:-$root/../ccomp}"
LCC="${LCC:-$root/.lake/build/bin/lcc}"
RUNTIME="${RUNTIME:-$root/../runtime}"
TIMEOUT="${TIMEOUT:-600}"
RUNTIMEOUT="${RUNTIMEOUT:-120}"
TIMEOUT_KILL_AFTER="${TIMEOUT_KILL_AFTER:-5}"
TEST_DIR="${TEST_DIR:-$here/c}"
ASSEMBLY_NORMALIZER="$here/assembly-normalize.py"

verbose=0
selectors=()
selector_kinds=()
while [ $# -gt 0 ]; do
  case "$1" in
    -v)
      verbose=1
      shift
      ;;
    --glob)
      [ $# -ge 2 ] || { echo "--glob requires a pattern" >&2; exit 2; }
      selectors+=("$2")
      selector_kinds+=(glob)
      shift 2
      ;;
    --glob=*)
      selectors+=("${1#--glob=}")
      selector_kinds+=(glob)
      shift
      ;;
    --)
      shift
      while [ $# -gt 0 ]; do
        selectors+=("$1")
        selector_kinds+=(exact)
        shift
      done
      ;;
    -*)
      echo "unknown option: $1" >&2
      exit 2
      ;;
    *)
      selectors+=("$1")
      selector_kinds+=(exact)
      shift
      ;;
  esac
done

[ -x "$CCOMP" ] || { echo "no ccomp at $CCOMP" >&2; exit 1; }
[ -x "$LCC" ]   || { echo "no lcc at $LCC (run: lake build lcc)" >&2; exit 1; }
[ -d "$TEST_DIR" ] || { echo "no test corpus at $TEST_DIR" >&2; exit 1; }
command -v timeout >/dev/null 2>&1 || { echo "no timeout command" >&2; exit 1; }
command -v python3 >/dev/null 2>&1 || { echo "no python3 command" >&2; exit 1; }
[ -r "$ASSEMBLY_NORMALIZER" ] || {
  echo "no assembly normalizer at $ASSEMBLY_NORMALIZER" >&2
  exit 1
}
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
all_sources=("$TEST_DIR"/*.c)
if [ ${#selectors[@]} -gt 0 ]; then
  for selector_index in "${!selectors[@]}"; do
    selector="${selectors[$selector_index]}"
    selector_kind="${selector_kinds[$selector_index]}"
    matches=()
    if [ "$selector_kind" = exact ]; then
      if [ "$(basename -- "$selector")" != "$selector" ] ||
         [[ "$selector" == *$'\t'* || "$selector" == *$'\r'* || "$selector" == *$'\n'* ]]; then
        echo "invalid test name: $selector" >&2
        exit 2
      fi
      case "$selector" in
        *.c) candidate="$TEST_DIR/$selector" ;;
        *) candidate="$TEST_DIR/$selector.c" ;;
      esac
      [ -f "$candidate" ] && matches+=("$candidate")
      if [ ${#matches[@]} -eq 0 ]; then
        echo "no test named: $selector" >&2
        exit 2
      fi
    else
      for candidate in "${all_sources[@]}"; do
        candidate_basename="$(basename "$candidate")"
        candidate_stem="${candidate_basename%.c}"
        if [[ "$candidate_basename" == $selector || "$candidate_stem" == $selector ]]; then
          matches+=("$candidate")
        fi
      done
      if [ ${#matches[@]} -eq 0 ]; then
        echo "no tests match glob: $selector" >&2
        exit 2
      fi
    fi
    for f in "${matches[@]}"; do
      if [ -z "${seen_sources[$f]+x}" ]; then
        sources+=("$f")
        seen_sources[$f]=1
      fi
    done
  done
else
  sources=("${all_sources[@]}")
fi
shopt -u nullglob
[ ${#sources[@]} -gt 0 ] || { echo "no C tests in $TEST_DIR" >&2; exit 2; }

timed_status=0
timed_completed=0
timed_out=0
timed_kind=""
timed_sequence=0
run_timed() {
  local limit="$1" run_dir="$2" stdout_file="$3" stderr_file="$4"
  shift 4
  local meta_file
  local wrapper_status
  local meta_extra
  local meta_valid

  timed_sequence=$((timed_sequence+1))
  meta_file="$work/timed-$timed_sequence.meta"
  rm -f "$meta_file" "$meta_file.tmp"

  timeout --kill-after="$TIMEOUT_KILL_AFTER" "$limit" python3 -c '
import os
import subprocess
import sys

meta_path = sys.argv[1]
os.chdir(sys.argv[2])
result = subprocess.run(sys.argv[3:])
if result.returncode < 0:
    kind = "signal"
    code = -result.returncode
else:
    kind = "exit"
    code = result.returncode
with open(meta_path + ".tmp", "x", encoding="ascii") as meta:
    meta.write(f"{kind} {code}\n")
os.replace(meta_path + ".tmp", meta_path)
' "$meta_file" "$run_dir" "$@" >"$stdout_file" 2>"$stderr_file"
  wrapper_status=$?

  timed_status=$wrapper_status
  timed_completed=0
  timed_out=0
  timed_kind="harness-failure"
  meta_valid=0
  if [ -r "$meta_file" ] && read -r timed_kind timed_status meta_extra <"$meta_file" &&
     [ -z "${meta_extra:-}" ] && [[ "$timed_status" =~ ^[0-9]+$ ]]; then
    case "$timed_kind" in
      exit)
        if [ "$timed_status" -le 255 ]; then
          meta_valid=1
        fi
        ;;
      signal)
        if [ "$timed_status" -ge 1 ] && [ "$timed_status" -le 127 ]; then
          meta_valid=1
        fi
        ;;
    esac
  fi
  if [ "$wrapper_status" -eq 124 ] || [ "$wrapper_status" -eq 137 ]; then
    timed_out=1
    timed_kind="harness-failure"
    timed_status=$wrapper_status
  elif [ "$wrapper_status" -eq 0 ] && [ "$meta_valid" -eq 1 ]; then
    timed_completed=1
  else
    timed_kind="harness-failure"
    timed_status=$wrapper_status
  fi
}

runtime_kind=""
runtime_status=0
runtime_completed=0
runtime_timed_out=0
run_executable() {
  local run_dir="$1"
  run_timed "$RUNTIMEOUT" "$run_dir" "$run_dir/run.out" "$run_dir/run.err" \
    ./u.exe

  runtime_completed=$timed_completed
  runtime_timed_out=$timed_out
  runtime_status=$timed_status
  runtime_kind=$timed_kind
}

diagnostic() {
  { cat "$1"; cat "$2"; } | head -c 200 | tr '\n' ' '
}

pass_asm=0; fail_asm=0; pass_ws=0; fail_ws=0; pass_run=0; fail_run=0
receipt_rows=0
declare -A emitted_sources=()
declare -A emitted_names=()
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
  rc_ref_s=$timed_status; kind_ref_s=$timed_kind
  completed_ref_s=$timed_completed; timeout_ref_s=$timed_out
  run_timed "$TIMEOUT" "$new_dir" "$new_dir/S.out" "$new_dir/S.err" \
    "$LCC" "${extra[@]}" -S u.c -o u.s
  rc_new_s=$timed_status; kind_new_s=$timed_kind
  completed_new_s=$timed_completed; timeout_new_s=$timed_out

  asm="?"; asmws="-"
  note=""
  if [ "$timeout_ref_s" -eq 1 ]; then
    asm="CCOMP-TIMEOUT"
    note="ccomp did not finish within ${TIMEOUT}s"
  elif [ "$completed_ref_s" -ne 1 ]; then
    asm="CCOMP-HARNESS-FAIL"
    note="could not obtain ccomp assembly status (wrapper exit $rc_ref_s)"
  elif [ "$kind_ref_s" = signal ]; then
    asm="CCOMP-SIGNAL"
    note="ccomp assembly terminated by signal $rc_ref_s"
  elif [ "$rc_ref_s" -ne 0 ]; then
    asm="CCOMP-FAIL"
    note="$(diagnostic "$ref_dir/S.out" "$ref_dir/S.err")"
  elif [ ! -f "$ref_dir/u.s" ]; then
    asm="CCOMP-NO-ASM"
    note="ccomp exited successfully without producing u.s"
  elif [ "$timeout_new_s" -eq 1 ]; then
    asm="LCC-TIMEOUT"
    note="lcc did not finish within ${TIMEOUT}s"
  elif [ "$completed_new_s" -ne 1 ]; then
    asm="LCC-HARNESS-FAIL"
    note="could not obtain lcc assembly status (wrapper exit $rc_new_s)"
  elif [ "$kind_new_s" = signal ]; then
    asm="LCC-SIGNAL"
    note="lcc assembly terminated by signal $rc_new_s"
  elif [ "$rc_new_s" -ne 0 ]; then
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
    elif python3 -B "$ASSEMBLY_NORMALIZER" "$ref_dir/u.s" "$new_dir/u.s" \
        >"$new_dir/string-labels.out" 2>"$new_dir/string-labels.err"; then
      asmws="string-labels"
    else
      asmws="DIFF($(diff <(normr "$ref_dir/u.s") <(normr "$new_dir/u.s") | grep -c '^[<>]'))"
      note="asm differs"
    fi
    if [ $verbose -eq 1 ]; then
      diff -u "$ref_dir/u.s" "$new_dir/u.s" | head -40
    fi
  fi
  case "$asm" in identical) pass_asm=$((pass_asm+1));; *) fail_asm=$((fail_asm+1));; esac
  case "$asmws" in identical|tabs|registers|string-labels) pass_ws=$((pass_ws+1));; *) fail_ws=$((fail_ws+1));; esac

  # --- full compile, link and run --------------------------------------
  run_timed "$TIMEOUT" "$ref_dir" "$ref_dir/C.out" "$ref_dir/C.err" \
    "$CCOMP" "${extra[@]}" u.c -o u.exe "-L$RUNTIME"
  rc_ref_c=$timed_status; kind_ref_c=$timed_kind
  completed_ref_c=$timed_completed; timeout_ref_c=$timed_out
  run_timed "$TIMEOUT" "$new_dir" "$new_dir/C.out" "$new_dir/C.err" \
    "$LCC" "${extra[@]}" u.c -o u.exe "-L$RUNTIME"
  rc_new_c=$timed_status; kind_new_c=$timed_kind
  completed_new_c=$timed_completed; timeout_new_c=$timed_out

  run="?"
  if [ "$timeout_ref_c" -eq 1 ]; then
    run="CCOMP-TIMEOUT"
    [ -n "$note" ] || note="ccomp compile/link exceeded ${TIMEOUT}s"
  elif [ "$completed_ref_c" -ne 1 ]; then
    run="CCOMP-HARNESS-FAIL"
    [ -n "$note" ] || note="could not obtain ccomp compile/link status (wrapper exit $rc_ref_c)"
  elif [ "$kind_ref_c" = signal ]; then
    run="CCOMP-SIGNAL"
    [ -n "$note" ] || note="ccomp compile/link terminated by signal $rc_ref_c"
  elif [ "$rc_ref_c" -ne 0 ]; then
    run="CCOMP-COMPILE/LINK-FAIL"
    [ -n "$note" ] || note="$(diagnostic "$ref_dir/C.out" "$ref_dir/C.err")"
  elif [ ! -x "$ref_dir/u.exe" ]; then
    run="CCOMP-NO-EXE"
    [ -n "$note" ] || note="ccomp exited successfully without an executable"
  elif [ "$timeout_new_c" -eq 1 ]; then
    run="LCC-TIMEOUT"
    [ -n "$note" ] || note="lcc compile/link exceeded ${TIMEOUT}s"
  elif [ "$completed_new_c" -ne 1 ]; then
    run="LCC-HARNESS-FAIL"
    [ -n "$note" ] || note="could not obtain lcc compile/link status (wrapper exit $rc_new_c)"
  elif [ "$kind_new_c" = signal ]; then
    run="LCC-SIGNAL"
    [ -n "$note" ] || note="lcc compile/link terminated by signal $rc_new_c"
  elif [ "$rc_new_c" -ne 0 ]; then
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

  if [ -n "${emitted_sources[$src]+x}" ] || [ -n "${emitted_names[$name]+x}" ]; then
    echo "internal error: duplicate receipt row for $src" >&2
    exit 1
  fi
  if ! printf '%-26s %-11s %-11s %-22s %s\n' "$name" "$asm" "$asmws" "$run" "$note"; then
    echo "failed to write receipt row for $src" >&2
    exit 1
  fi
  emitted_sources[$src]=1
  emitted_names[$name]=1
  receipt_rows=$((receipt_rows+1))
done

expected_rows=${#sources[@]}
if [ "$receipt_rows" -ne "$expected_rows" ] || [ "$test_index" -ne "$expected_rows" ]; then
  echo "internal error: receipt has $receipt_rows rows for $expected_rows selected tests" >&2
  exit 1
fi
if [ $((pass_asm+fail_asm)) -ne "$expected_rows" ] ||
   [ $((pass_ws+fail_ws)) -ne "$expected_rows" ] ||
   [ $((pass_run+fail_run)) -ne "$expected_rows" ]; then
  echo "internal error: receipt counters do not cover every selected test" >&2
  exit 1
fi
for src in "${sources[@]}"; do
  if [ -z "${emitted_sources[$src]+x}" ]; then
    echo "internal error: no receipt row for $src" >&2
    exit 1
  fi
done

if ! {
  printf '%s\n' "--------------------------------------------------------------------------------------"
  printf 'assembly byte-identical:             %s   differing: %s\n' "$pass_asm" "$fail_asm"
  printf 'assembly explained (tabs/regs/string-labels): %s   unexplained: %s\n' "$pass_ws" "$fail_ws"
  printf 'run matches (status + stdout):       %s   differing: %s\n' "$pass_run" "$fail_run"
  printf 'tests selected:                       %s\n' "$expected_rows"
  printf 'receipt rows:                         %s   complete and unique\n' "$receipt_rows"
}; then
  echo "failed to write receipt summary" >&2
  exit 1
fi
[ $fail_ws -eq 0 ] && [ $fail_run -eq 0 ]
