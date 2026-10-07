#!/usr/bin/env bash
# Differential GNU debug corpus: compile/link/run all tests with -g, compare
# observable behavior, and independently parse every LCC object with readelf.
set -u

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"

CCOMP="${CCOMP:-$root/../ccomp}"
LCC="${LCC:-$root/.lake/build/bin/lcc}"
RUNTIME="${RUNTIME:-$root/../runtime}"
READELF="${READELF:-readelf}"
TEST_DIR="${TEST_DIR:-$here/c}"
TIMEOUT="${TIMEOUT:-180}"
RUNTIMEOUT="${RUNTIMEOUT:-120}"
TIMEOUT_KILL_AFTER="${TIMEOUT_KILL_AFTER:-5}"
EXPECTED_CASES="${EXPECTED_CASES:-84}"
ARTIFACTS="${ARTIFACTS:-}"

fail() {
  printf 'debug corpus: %s\n' "$*" >&2
  exit 1
}

[ -x "$CCOMP" ] || fail "reference compiler unavailable: $CCOMP"
[ -x "$LCC" ] || fail "LCC unavailable: $LCC"
[ -d "$RUNTIME" ] || fail "runtime directory unavailable: $RUNTIME"
[ -d "$TEST_DIR" ] || fail "test directory unavailable: $TEST_DIR"
command -v timeout >/dev/null 2>&1 || fail 'GNU timeout is unavailable'
command -v python3 >/dev/null 2>&1 || fail 'python3 is unavailable'
command -v sha256sum >/dev/null 2>&1 || fail 'sha256sum is unavailable'
command -v "$READELF" >/dev/null 2>&1 || fail "readelf is unavailable: $READELF"
timeout --kill-after="$TIMEOUT_KILL_AFTER" "$TIMEOUT" true >/dev/null 2>&1 ||
  fail 'invalid compile timeout configuration'
timeout --kill-after="$TIMEOUT_KILL_AFTER" "$RUNTIMEOUT" true >/dev/null 2>&1 ||
  fail 'invalid runtime timeout configuration'

if [ -z "$ARTIFACTS" ]; then
  ARTIFACTS="$(mktemp -d "${TMPDIR:-/tmp}/lcc-debug-corpus.XXXXXX")"
else
  mkdir -p "$ARTIFACTS"
  [ -z "$(find "$ARTIFACTS" -mindepth 1 -maxdepth 1 -print -quit)" ] ||
    fail "artifact directory is not empty: $ARTIFACTS"
fi
ARTIFACTS="$(cd "$ARTIFACTS" && pwd)"

export LC_ALL=C
unset COMPCERT_CONFIG

shopt -s nullglob
sources=("$TEST_DIR"/*.c)
shopt -u nullglob
[ "${#sources[@]}" -eq "$EXPECTED_CASES" ] ||
  fail "expected $EXPECTED_CASES C tests, found ${#sources[@]}"

printf 'setting\tvalue\n' > "$ARTIFACTS/config.tsv"
printf 'CCOMP\t%s\nLCC\t%s\nRUNTIME\t%s\nTEST_DIR\t%s\n' \
  "$CCOMP" "$LCC" "$RUNTIME" "$TEST_DIR" >> "$ARTIFACTS/config.tsv"
printf 'TIMEOUT\t%s\nRUNTIMEOUT\t%s\nTIMEOUT_KILL_AFTER\t%s\nEXPECTED_CASES\t%s\n' \
  "$TIMEOUT" "$RUNTIMEOUT" "$TIMEOUT_KILL_AFTER" "$EXPECTED_CASES" \
  >> "$ARTIFACTS/config.tsv"
sha256sum "$CCOMP" "$LCC" > "$ARTIFACTS/compiler-hashes.before"
stat -c '%n\t%s\t%Y\t%i' "$CCOMP" "$LCC" > "$ARTIFACTS/compiler-stat.before"
sha256sum "${sources[@]}" > "$ARTIFACTS/source-hashes.txt"
sha256sum "$here/debug-corpus.sh" > "$ARTIFACTS/harness.sha256"

TIMED_KIND=harness-failure
TIMED_STATUS=125
TIMED_COMPLETED=0
TIMED_TIMEOUT=0
timed_sequence=0

run_timed() {
  local limit="$1" run_dir="$2" stdout_file="$3" stderr_file="$4" meta_file="$5"
  shift 5
  local wrapper_status meta_kind meta_status meta_extra meta_valid

  timed_sequence=$((timed_sequence + 1))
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
    status = -result.returncode
else:
    kind = "exit"
    status = result.returncode
with open(meta_path + ".tmp", "x", encoding="ascii") as receipt:
    receipt.write(f"{kind} {status}\n")
os.replace(meta_path + ".tmp", meta_path)
' "$meta_file" "$run_dir" "$@" >"$stdout_file" 2>"$stderr_file"
  wrapper_status=$?

  TIMED_KIND=harness-failure
  TIMED_STATUS="$wrapper_status"
  TIMED_COMPLETED=0
  TIMED_TIMEOUT=0
  meta_valid=0
  if [ "$wrapper_status" -eq 124 ] || [ "$wrapper_status" -eq 137 ]; then
    TIMED_TIMEOUT=1
  elif [ "$wrapper_status" -eq 0 ] &&
      read -r meta_kind meta_status meta_extra < "$meta_file" 2>/dev/null &&
      [ -z "${meta_extra:-}" ] && [[ "$meta_status" =~ ^[0-9]+$ ]]; then
    case "$meta_kind" in
      exit)
        [ "$meta_status" -le 255 ] && meta_valid=1
        ;;
      signal)
        [ "$meta_status" -ge 1 ] && [ "$meta_status" -le 127 ] && meta_valid=1
        ;;
    esac
    if [ "$meta_valid" -eq 1 ]; then
      TIMED_KIND="$meta_kind"
      TIMED_STATUS="$meta_status"
      TIMED_COMPLETED=1
    fi
  fi
}

diagnostic() {
  { sed -n '1,2p' "$1"; sed -n '1,2p' "$2"; } |
    head -c 240 | tr '\t\n' '  '
}

add_issue() {
  case_result=FAIL
  if [ -z "$case_note" ]; then
    case_note="$1"
  else
    case_note="$case_note; $1"
  fi
}

printf 'test\tresult\treference_compile\tlcc_compile\tlcc_object\tdwarf\t'\
'reference_run\tlcc_run\tstdout\tnote\n' > "$ARTIFACTS/summary.tsv"

passed=0
failed=0
global_failures=0
index=0
for source_path in "${sources[@]}"; do
  index=$((index + 1))
  source_name="$(basename "$source_path")"
  case_name="${source_name%.c}"
  case_dir="$ARTIFACTS/$(printf '%03d' "$index")-$case_name"
  reference_dir="$case_dir/reference"
  lcc_dir="$case_dir/lcc"
  mkdir -p "$reference_dir" "$lcc_dir"
  cp "$source_path" "$reference_dir/u.c"
  cp "$source_path" "$lcc_dir/u.c"

  flags="$(sed -n 's|^// *FLAGS: *||p' "$source_path" | head -1)"
  extra=()
  if [ -n "$flags" ]; then
    read -r -a extra <<< "$flags"
  fi
  printf '%s\n' "$flags" > "$case_dir/flags.txt"
  sha256sum "$source_path" > "$case_dir/source.sha256"

  case_result=PASS
  case_note=''
  reference_compile=not-run
  lcc_compile=not-run
  lcc_object=not-run
  dwarf=not-run
  reference_run=not-run
  lcc_run=not-run
  stdout_result=not-compared

  run_timed "$TIMEOUT" "$reference_dir" \
    "$reference_dir/compile.stdout" "$reference_dir/compile.stderr" \
    "$reference_dir/compile.meta" \
    "$CCOMP" -g "${extra[@]}" u.c -o u.exe "-L$RUNTIME"
  reference_compile="$TIMED_KIND:$TIMED_STATUS"
  reference_compile_ok=0
  if [ "$TIMED_TIMEOUT" -eq 1 ]; then
    reference_compile=timeout
    add_issue "reference compile/link exceeded ${TIMEOUT}s"
  elif [ "$TIMED_COMPLETED" -eq 1 ] && [ "$TIMED_KIND" = exit ] &&
      [ "$TIMED_STATUS" -eq 0 ] && [ -x "$reference_dir/u.exe" ]; then
    reference_compile_ok=1
  else
    add_issue "reference compile/link failed: $(diagnostic "$reference_dir/compile.stdout" "$reference_dir/compile.stderr")"
  fi

  run_timed "$TIMEOUT" "$lcc_dir" \
    "$lcc_dir/compile.stdout" "$lcc_dir/compile.stderr" \
    "$lcc_dir/compile.meta" \
    "$LCC" -g "${extra[@]}" u.c -o u.exe "-L$RUNTIME"
  lcc_compile="$TIMED_KIND:$TIMED_STATUS"
  lcc_compile_ok=0
  if [ "$TIMED_TIMEOUT" -eq 1 ]; then
    lcc_compile=timeout
    add_issue "LCC compile/link exceeded ${TIMEOUT}s"
  elif [ "$TIMED_COMPLETED" -eq 1 ] && [ "$TIMED_KIND" = exit ] &&
      [ "$TIMED_STATUS" -eq 0 ] && [ -x "$lcc_dir/u.exe" ]; then
    lcc_compile_ok=1
  else
    add_issue "LCC compile/link failed: $(diagnostic "$lcc_dir/compile.stdout" "$lcc_dir/compile.stderr")"
  fi

  run_timed "$TIMEOUT" "$lcc_dir" \
    "$lcc_dir/object.stdout" "$lcc_dir/object.stderr" \
    "$lcc_dir/object.meta" \
    "$LCC" -g "${extra[@]}" -c u.c -o u.o
  lcc_object="$TIMED_KIND:$TIMED_STATUS"
  lcc_object_ok=0
  if [ "$TIMED_TIMEOUT" -eq 1 ]; then
    lcc_object=timeout
    add_issue "LCC object compilation exceeded ${TIMEOUT}s"
  elif [ "$TIMED_COMPLETED" -eq 1 ] && [ "$TIMED_KIND" = exit ] &&
      [ "$TIMED_STATUS" -eq 0 ] && [ -s "$lcc_dir/u.o" ]; then
    lcc_object_ok=1
  else
    add_issue "LCC object compilation failed: $(diagnostic "$lcc_dir/object.stdout" "$lcc_dir/object.stderr")"
  fi

  if [ "$lcc_object_ok" -eq 1 ]; then
    run_timed "$TIMEOUT" "$lcc_dir" \
      "$lcc_dir/readelf.stdout" "$lcc_dir/readelf.stderr" \
      "$lcc_dir/readelf.meta" \
      "$READELF" -W -S --debug-dump=info --debug-dump=decodedline \
        --debug-dump=loc u.o
    dwarf="$TIMED_KIND:$TIMED_STATUS"
    if [ "$TIMED_TIMEOUT" -eq 1 ]; then
      dwarf=timeout
      add_issue "readelf exceeded ${TIMEOUT}s"
    elif [ "$TIMED_COMPLETED" -ne 1 ] || [ "$TIMED_KIND" != exit ] ||
        [ "$TIMED_STATUS" -ne 0 ]; then
      add_issue "readelf rejected LCC object: $(diagnostic "$lcc_dir/readelf.stdout" "$lcc_dir/readelf.stderr")"
    elif ! grep -Eq '(^|[[:space:]])\.debug_info([[:space:]]|$)' \
        "$lcc_dir/readelf.stdout" ||
        ! grep -Eq '(^|[[:space:]])\.debug_line([[:space:]]|$)' \
        "$lcc_dir/readelf.stdout" ||
        ! grep -Fq 'DW_TAG_compile_unit' "$lcc_dir/readelf.stdout"; then
      add_issue 'readelf output lacks required GNU DWARF structure'
    elif grep -Eiq 'error:|corrupt|invalid|malformed|unsupported' \
        "$lcc_dir/readelf.stderr"; then
      add_issue 'readelf diagnosed malformed GNU DWARF'
    else
      dwarf=ok
    fi
  fi

  if [ "$reference_compile_ok" -eq 1 ] && [ "$lcc_compile_ok" -eq 1 ]; then
    run_timed "$RUNTIMEOUT" "$reference_dir" \
      "$reference_dir/run.stdout" "$reference_dir/run.stderr" \
      "$reference_dir/run.meta" ./u.exe
    reference_run="$TIMED_KIND:$TIMED_STATUS"
    reference_run_kind="$TIMED_KIND"
    reference_run_status="$TIMED_STATUS"
    reference_run_completed="$TIMED_COMPLETED"
    reference_run_timeout="$TIMED_TIMEOUT"

    run_timed "$RUNTIMEOUT" "$lcc_dir" \
      "$lcc_dir/run.stdout" "$lcc_dir/run.stderr" \
      "$lcc_dir/run.meta" ./u.exe
    lcc_run="$TIMED_KIND:$TIMED_STATUS"
    lcc_run_kind="$TIMED_KIND"
    lcc_run_status="$TIMED_STATUS"
    lcc_run_completed="$TIMED_COMPLETED"
    lcc_run_timeout="$TIMED_TIMEOUT"

    if [ "$reference_run_timeout" -eq 1 ]; then
      reference_run=timeout
      add_issue "reference runtime exceeded ${RUNTIMEOUT}s"
    elif [ "$lcc_run_timeout" -eq 1 ]; then
      lcc_run=timeout
      add_issue "LCC runtime exceeded ${RUNTIMEOUT}s"
    elif [ "$reference_run_completed" -ne 1 ] || [ "$lcc_run_completed" -ne 1 ]; then
      add_issue 'runtime harness did not produce typed completion receipts'
    elif [ "$reference_run_kind" != "$lcc_run_kind" ] ||
        [ "$reference_run_status" != "$lcc_run_status" ]; then
      add_issue "runtime status differs: reference=$reference_run LCC=$lcc_run"
    elif ! cmp -s "$reference_dir/run.stdout" "$lcc_dir/run.stdout"; then
      stdout_result=diff
      diff -a -u "$reference_dir/run.stdout" "$lcc_dir/run.stdout" \
        > "$case_dir/stdout.diff" || true
      add_issue 'runtime stdout differs'
    else
      stdout_result=match
    fi
  fi

  printf 'test\tresult\treference_compile\tlcc_compile\tlcc_object\tdwarf\t'\
'reference_run\tlcc_run\tstdout\tnote\n' > "$case_dir/receipt.tsv"
  printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' \
    "$source_name" "$case_result" "$reference_compile" "$lcc_compile" \
    "$lcc_object" "$dwarf" "$reference_run" "$lcc_run" \
    "$stdout_result" "$case_note" >> "$case_dir/receipt.tsv"
  printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' \
    "$source_name" "$case_result" "$reference_compile" "$lcc_compile" \
    "$lcc_object" "$dwarf" "$reference_run" "$lcc_run" \
    "$stdout_result" "$case_note" >> "$ARTIFACTS/summary.tsv"

  (
    cd "$case_dir"
    find . -type f ! -name artifacts.sha256 -print0 | sort -z |
      xargs -0 sha256sum > artifacts.sha256
  )

  if [ "$case_result" = PASS ]; then
    passed=$((passed + 1))
    printf 'ok   %s\n' "$source_name"
  else
    failed=$((failed + 1))
    printf 'FAIL %s: %s\n' "$source_name" "$case_note"
  fi
done

sha256sum "$CCOMP" "$LCC" > "$ARTIFACTS/compiler-hashes.after"
stat -c '%n\t%s\t%Y\t%i' "$CCOMP" "$LCC" > "$ARTIFACTS/compiler-stat.after"
compiler_immutable=yes
if ! cmp -s "$ARTIFACTS/compiler-hashes.before" "$ARTIFACTS/compiler-hashes.after"; then
  compiler_immutable=no
  global_failures=$((global_failures + 1))
  printf '%s\n' 'FAIL compiler bytes changed during the run'
fi

printf 'passed\tfailed\ttotal\tglobal_failures\tcompiler_immutable\n' \
  > "$ARTIFACTS/totals.tsv"
printf '%s\t%s\t%s\t%s\t%s\n' "$passed" "$failed" "${#sources[@]}" \
  "$global_failures" "$compiler_immutable" >> "$ARTIFACTS/totals.tsv"
(
  cd "$ARTIFACTS"
  find . -type f ! -name all-artifacts.sha256 -print0 | sort -z |
    xargs -0 sha256sum > all-artifacts.sha256
)

printf 'debug corpus: passed=%s failed=%s total=%s immutable=%s\n' \
  "$passed" "$failed" "${#sources[@]}" "$compiler_immutable"
printf 'debug corpus artifacts: %s\n' "$ARTIFACTS"
[ "$failed" -eq 0 ] && [ "$global_failures" -eq 0 ]
