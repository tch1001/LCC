#!/usr/bin/env bash
# Upstream's interpreter manifest, exact stdout/status vs ccomp -interp.
# Run every TESTS and TESTS_DIFF member; retain upstream Runtest conditions.
# No filters, skips, stdout normalization, or matching-crash acceptance.
set -euo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
upstream_root="$(cd "${COMPCERT_ROOT:-$root/..}" && pwd)"
suite="${UPSTREAM_TEST_DIR:-$upstream_root/test}"
ccomp="${CCOMP:-$upstream_root/ccomp}"
lcc="${LCC:-$root/.lake/build/bin/lcc}"
runtime="${RUNTIME:-$upstream_root/runtime}"
interp_timeout="${INTERP_TIMEOUT:-180}"
kill_after="${TIMEOUT_KILL_AFTER:-5}"
fuel="${INTERP_FUEL:-10000000}"
string_limit="${INTERP_STRING_LIMIT:-1048576}"
export LC_ALL=C GIT_OPTIONAL_LOCKS=0
export COMPCERT_CONFIG="${COMPCERT_CONFIG:-$upstream_root/compcert.ini}"

fail() { echo "interpreter regression: $*" >&2; exit 1; }
if [ "${1:-}" = --help ]; then
  cat <<'HELP'
usage: tests/interpreter-regression.sh

Runs all upstream regression/Makefile TESTS and TESTS_DIFF in interpreter mode
through ccomp and lcc. Compares stdout byte for byte and exit status separately.
TESTS also pass the actual upstream Runtest with INTERP=1; an expected semantic
failure must return 126 on both sides and still match stdout exactly. Skips,
timeouts, missing inputs, zero cases, and any other failures fail the suite.

Environment:
  COMPCERT_ROOT           CompCert root with pinned test checkout (default ..)
  UPSTREAM_TEST_DIR       clean pinned small-tests checkout (default ../test)
  CCOMP                  reference compiler (default ../ccomp)
  LCC                    interpreter under test (default .lake/build/bin/lcc)
  RUNTIME                runtime headers (default ../runtime)
  COMPCERT_CONFIG        compiler configuration (default ../compcert.ini)
  INTERP_TIMEOUT         seconds per invocation (default 180; positive)
  TIMEOUT_KILL_AFTER     timeout kill grace (default 5; positive)
  INTERP_FUEL             positive LCC transition bound (default 10000000)
  INTERP_STRING_LIMIT     positive LCC C-string bound (default 1048576)
  INTERPRETER_REGRESSION_WORK  empty/nonexistent artifact directory (mktemp)

Inputs are archived into separate read-only-source working copies. Commands,
conditions, stdout/stderr/status, Runtest results, exact diffs, and summaries
remain in the artifact directory, with verified SHA-256 input/artifact receipts.
No case selection or additional exclusions are supported.
HELP
  exit 0
fi
[ "$#" -eq 0 ] || fail "no case filters supported; use --help"
for command in git make tar timeout sha256sum realpath python3; do
  command -v "$command" >/dev/null 2>&1 || fail "missing command: $command"
done
for value in "$fuel" "$string_limit"; do
  [[ "$value" =~ ^[1-9][0-9]*$ ]] || fail "interpreter bounds must be positive integers"
done
for value in "$interp_timeout" "$kill_after"; do
  [[ "$value" =~ ^[0-9]+([.][0-9]+)?$ ]] || fail "timeouts must be positive seconds"
  awk -v value="$value" 'BEGIN {exit !(value > 0)}' || fail "timeouts must be positive"
done
[ -x "$ccomp" ] || fail "reference compiler unavailable: $ccomp"
[ -x "$lcc" ] || fail "LCC unavailable: $lcc"
[ -r "$runtime/include/stddef.h" ] || fail "runtime headers unavailable: $runtime"
[ -r "$COMPCERT_CONFIG" ] || fail "compiler configuration unavailable: $COMPCERT_CONFIG"
[ -r "$suite/regression/Makefile" ] && [ -r "$suite/regression/Runtest" ] ||
  fail "upstream interpreter suite unavailable: $suite"
[ -r "$upstream_root/Makefile.config" ] || fail "upstream Makefile.config unavailable"
ccomp="$(realpath "$ccomp")"
lcc="$(realpath "$lcc")"
runtime="$(realpath "$runtime")"
suite="$(realpath "$suite")"
COMPCERT_CONFIG="$(realpath "$COMPCERT_CONFIG")"
[ "$(git -C "$suite" rev-parse --show-toplevel)" = "$suite" ] || fail "suite is not its own checkout"
[ -z "$(git -C "$suite" status --porcelain --untracked-files=all)" ] || fail "upstream checkout must be clean"
expected_revision="$(git -C "$upstream_root" ls-tree HEAD test | awk '$1 == "160000" {print $3}')"
actual_revision="$(git -C "$suite" rev-parse HEAD)"
[ -n "$expected_revision" ] && [ "$actual_revision" = "$expected_revision" ] ||
  fail "suite revision $actual_revision differs from pinned revision $expected_revision"
arch="$(sed -n 's/^ARCH=//p' "$upstream_root/Makefile.config")"
model="$(sed -n 's/^MODEL=//p' "$upstream_root/Makefile.config")"
bits="$(sed -n 's/^BITSIZE=//p' "$upstream_root/Makefile.config")"
[ "$arch/$model/$bits" = x86/64/64 ] || fail "requires ARCH=x86 MODEL=64 BITSIZE=64"

if [ -n "${INTERPRETER_REGRESSION_WORK:-}" ]; then
  work="$(realpath -m "$INTERPRETER_REGRESSION_WORK")"
  case "$work/" in "$suite/"*) fail "artifacts must be outside the upstream checkout";; esac
  if [ -e "$work" ]; then
    [ -d "$work" ] && [ -z "$(find "$work" -mindepth 1 -maxdepth 1 -print -quit)" ] ||
      fail "artifact directory must be empty: $work"
  else
    mkdir -p "$work"
  fi
else
  work="$(mktemp -d "${TMPDIR:-/tmp}/lcc-interpreter-regression.XXXXXX")"
  work="$(realpath "$work")"
fi
echo "artifacts: $work"
cp "$here/interpreter-regression.sh" "$work/runner.sh"
printf '%s\n' "$actual_revision" > "$work/upstream-revision.txt"
printf 'fuel=%s\nstring_limit=%s\ntimeout=%s\nkill_after=%s\n' \
  "$fuel" "$string_limit" "$interp_timeout" "$kill_after" > "$work/limits.txt"
hash_inputs() {
  sha256sum "$ccomp" "$lcc" "$COMPCERT_CONFIG" "$upstream_root/Makefile.config"
  find "$runtime/include" -type f -print0 | sort -z | xargs -0 -r sha256sum
  (cd "$suite" && git ls-files -z | xargs -0 -r sha256sum)
}
hash_inputs > "$work/inputs-before.sha256"
git -C "$suite" archive --format=tar "$actual_revision" > "$work/upstream.tar"
for compiler_name in reference lcc; do
  mkdir -p "$work/$compiler_name/test"
  tar -xf "$work/upstream.tar" -C "$work/$compiler_name/test"
  cp "$upstream_root/Makefile.config" "$work/$compiler_name/Makefile.config"
  cat > "$work/$compiler_name/test/regression/lcc-replay-output.sh" <<'REPLAY'
#!/usr/bin/env bash
set -eu
cat "$CAPTURE_STDOUT"
exit "$(cat "$CAPTURE_STATUS")"
REPLAY
done
cat > "$work/manifest.mk" <<'MAKE'
.PHONY: lcc-interpreter-manifest
lcc-interpreter-manifest:
	@printf '%s\t%s\n' 'TESTS' '$(TESTS)' 'TESTS_DIFF' '$(TESTS_DIFF)'
MAKE
env MAKEFLAGS= MFLAGS= make --no-print-directory -rR \
  -C "$work/reference/test/regression" -f Makefile -f "$work/manifest.mk" \
  ARCH=x86 MODEL=64 BITSIZE=64 lcc-interpreter-manifest > "$work/makefile-lists.tsv"
declare -A groups=() case_group=() fixture=()
cases=()
printf 'group\tcase\tfixture\n' > "$work/selected.tsv"
while IFS=$'\t' read -r group members; do
  case "$group" in TESTS|TESTS_DIFF) ;; *) fail "unexpected Makefile group: $group";; esac
  [ -z "${groups[$group]+x}" ] || fail "duplicate Makefile group: $group"
  groups[$group]=1
  read -r -a names <<< "$members"
  [ "${#names[@]}" -gt 0 ] || fail "zero cases in $group"
  for case_name in "${names[@]}"; do
    [[ "$case_name" =~ ^[A-Za-z0-9_-]+$ ]] || fail "invalid case: $case_name"
    [ -z "${case_group[$case_name]+x}" ] || fail "duplicate case: $case_name"
    case_group[$case_name]="$group"
    [ -r "$work/reference/test/regression/$case_name.c" ] || fail "missing source: $case_name"
    fixture[$case_name]=-
    if [ "$group" = TESTS ]; then
      for suffix in "-$arch-$bits" "-$arch" "-$bits" ""; do
        candidate="Results/$case_name$suffix"
        if [ -f "$work/reference/test/regression/$candidate" ]; then
          fixture[$case_name]="$candidate"
          break
        fi
      done
      [ "${fixture[$case_name]}" != - ] || fail "missing fixture: $case_name"
    fi
    cases+=("$case_name")
    printf '%s\t%s\t%s\n' "$group" "$case_name" "${fixture[$case_name]}" >> "$work/selected.tsv"
  done
done < "$work/makefile-lists.tsv"
[ "${#groups[@]}" -eq 2 ] && [ "${#cases[@]}" -gt 0 ] || fail "incomplete or empty manifest"

# Python records normal exits separately from signals and timeout's own exit
# code. A process genuinely returning 124/137 cannot masquerade as a timeout.
cat > "$work/capture.py" <<'PY'
import pathlib, subprocess, sys
status_path, run_dir, *command = sys.argv[1:]
result = subprocess.run(command, cwd=run_dir).returncode
pathlib.Path(status_path).write_text(f"signal:{-result}\n" if result < 0 else f"{result}\n")
PY
run_timed() {
  local run_dir="$1" prefix="$2"
  shift 2
  printf '%q ' "$@" > "$prefix.command"
  printf '\n' >> "$prefix.command"
  : > "$prefix.status"
  local wrapper_status=0
  timeout --kill-after="$kill_after" "$interp_timeout" python3 "$work/capture.py" \
    "$prefix.status" "$run_dir" "$@" > "$prefix.stdout" 2> "$prefix.stderr" || wrapper_status=$?
  if [ -s "$prefix.status" ] && [ "$wrapper_status" -eq 0 ]; then
    timed_status="$(cat "$prefix.status")"
  else
    timed_status="wrapper-$wrapper_status"
    if [ "$wrapper_status" -eq 124 ] || [ "$wrapper_status" -eq 137 ]; then timed_status=timeout; fi
    printf '%s\n' "$timed_status" > "$prefix.status"
  fi
}
printf 'group\tcase\tresult\tcondition\treference_status\tlcc_status\tstdout\n' > "$work/summary.tsv"
printf 'case\tphase\treason\n' > "$work/failures.tsv"
passed=0
failed=0
issue() {
  case_failed=1
  printf 'FAIL %-18s %-20s %s\n' "$case_name" "$1" "$2" >&2
  printf '%s\t%s\t%s\n' "$case_name" "$1" "$2" >> "$work/failures.tsv"
}
for case_name in "${cases[@]}"; do
  group="${case_group[$case_name]}"
  case_dir="$work/cases/$case_name"
  mkdir -p "$case_dir"
  case_failed=0
  condition=0
  run_dir="$work/reference/test/regression"
  if [ -f "$run_dir/$case_name.cond" ]; then
    run_timed "$run_dir" "$case_dir/condition" \
      env INTERP=1 RUN=0 SKIP=1 EXPECT_FAIL=2 ARCH=x86 BITS=64 sh "$case_name.cond"
    condition="$timed_status"
  fi
  case "$condition" in
    0) expected_status=0;;
    2) expected_status=126;;
    *) expected_status=invalid; issue condition "skip or invalid condition status=$condition";;
  esac
  declare -A statuses=()
  for compiler_name in reference lcc; do
    compiler="$ccomp"
    flags=()
    if [ "$compiler_name" = lcc ]; then
      compiler="$lcc"
      flags=(-interp-fuel "$fuel" -interp-string-limit "$string_limit")
    fi
    run_dir="$work/$compiler_name/test/regression"
    prefix="$case_dir/$compiler_name"
    run_timed "$run_dir" "$prefix.run" "$compiler" \
      -stdlib "$runtime" -interp -quiet -fall "${flags[@]}" "$case_name.c"
    statuses[$compiler_name]="$timed_status"
    if [ "$timed_status" != "$expected_status" ]; then
      issue "$compiler_name-run" "expected=$expected_status actual=$timed_status; see $prefix.run.stderr"
    fi
    if [ "$group" = TESTS ] && [[ "$timed_status" =~ ^[0-9]+$ ]]; then
      run_timed "$run_dir" "$prefix.runtest" \
        env INTERP=1 SIMU= CAPTURE_STDOUT="$prefix.run.stdout" CAPTURE_STATUS="$prefix.run.status" \
        sh ./Runtest "$case_name" bash ./lcc-replay-output.sh
      expected_runtest="$case_name: passed"
      if [ "$condition" = 2 ]; then expected_runtest="$case_name: passed (failed as expected)"; fi
      printf '%s\n' "$expected_runtest" > "$prefix.runtest.expected"
      if [ "$timed_status" != 0 ] || ! cmp -s "$prefix.runtest.expected" "$prefix.runtest.stdout"; then
        issue "$compiler_name-runtest" "failed or skipped; see $prefix.runtest.stdout"
      fi
    fi
  done
  if ! cmp -s "$case_dir/reference.run.status" "$case_dir/lcc.run.status"; then
    issue differential-status "reference=${statuses[reference]} lcc=${statuses[lcc]}"
  fi
  stdout_result=MATCH
  if ! cmp -s "$case_dir/reference.run.stdout" "$case_dir/lcc.run.stdout"; then
    stdout_result=DIFF
    diff -a -u "$case_dir/reference.run.stdout" "$case_dir/lcc.run.stdout" > "$case_dir/stdout.diff" || true
    issue differential-stdout "see $case_dir/stdout.diff"
  fi
  result=PASS
  if [ "$case_failed" -eq 0 ]; then
    passed=$((passed + 1))
    printf 'PASS %-18s %s\n' "$case_name" "$group"
  else
    result=FAIL
    failed=$((failed + 1))
  fi
  printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$group" "$case_name" "$result" \
    "$condition" "${statuses[reference]}" "${statuses[lcc]}" "$stdout_result" >> "$work/summary.tsv"
done
hash_inputs > "$work/inputs-after.sha256"
stability=PASS
if ! cmp -s "$work/inputs-before.sha256" "$work/inputs-after.sha256" ||
   [ "$(git -C "$suite" rev-parse HEAD)" != "$actual_revision" ] ||
   [ -n "$(git -C "$suite" status --porcelain --untracked-files=all)" ]; then
  echo 'FAIL stability: compiler, configuration, runtime headers, or suite changed' >&2
  stability=FAIL
fi
[ "$((passed + failed))" -eq "${#cases[@]}" ] || fail "not all cases ran"
printf 'interpreter regression: %d passed, %d failed, %d selected; stability=%s\n' \
  "$passed" "$failed" "${#cases[@]}" "$stability" > "$work/result.txt"
(
  cd "$work"
  find . \( -type f -o -type l \) ! -path ./artifacts.sha256 -print0 |
    sort -z | xargs -0 -r sha256sum -- > artifacts.sha256
) || fail "cannot hash all artifacts"
(cd "$work" && sha256sum --check --strict --quiet artifacts.sha256) || fail "artifact verification failed"
cat "$work/result.txt"
echo "artifacts preserved at $work"
[ "$failed" -eq 0 ] && [ "$stability" = PASS ] && [ "$passed" -gt 0 ]
