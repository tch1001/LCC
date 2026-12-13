#!/usr/bin/env bash
set -euo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
upstream_root="$(cd "${COMPCERT_ROOT:-$root/..}" && pwd)"
suite="${UPSTREAM_TEST_DIR:-$upstream_root/test}"
ccomp="${CCOMP:-$upstream_root/ccomp}"
lcc="${LCC:-$root/.lake/build/bin/lcc}"
runtime="${RUNTIME:-$upstream_root/runtime}"
compile_timeout="${TIMEOUT:-180}"
runtime_timeout="${RUNTIMEOUT:-30}"
kill_after="${TIMEOUT_KILL_AFTER:-5}"
export LC_ALL=C GIT_OPTIONAL_LOCKS=0

fail() {
  echo "upstream regression: $*" >&2
  exit 1
}

if [ "${1:-}" = --help ]; then
  cat <<'EOF'
usage: tests/upstream-regression.sh

Runs the complete pinned x86-64 regression Makefile TESTS and TESTS_COMP,
TESTS_DIFF (NaNs without fixtures), and EXTRAS (compile to assembly only).
Only upstream FAILURES are excluded. No case filters or failure waivers.

Environment:
  COMPCERT_ROOT           CompCert root with pinned test checkout (default ..)
  UPSTREAM_TEST_DIR        clean pinned checkout (default ../test)
  CCOMP                   upstream compiler (default ../ccomp)
  LCC                     compiler under test (default .lake/build/bin/lcc)
  RUNTIME                 CompCert runtime (default ../runtime)
  TIMEOUT                 seconds per compile (default 180)
  RUNTIMEOUT              seconds per execution (default 30)
  TIMEOUT_KILL_AFTER       timeout kill grace (default 5)
  UPSTREAM_REGRESSION_WORK empty/nonexistent artifact directory (default mktemp)

The source checkout is read only. Independent copies, stdout, stderr, status,
commands, upstream Runtest results, exclusions, and a copy of this runner remain
in artifacts. artifacts.sha256 covers every retained file except itself and is
verified before exit; unreadable or changed artifacts fail the run.
EOF
  exit 0
fi
[ "$#" -eq 0 ] || fail "no case filters supported; use --help"

for required_command in git make tar timeout sha256sum realpath; do
  command -v "$required_command" >/dev/null 2>&1 || fail "missing command: $required_command"
done
[ -x "$ccomp" ] || fail "reference compiler unavailable: $ccomp"
[ -x "$lcc" ] || fail "LCC unavailable: $lcc"
[ -r "$runtime/libcompcert.a" ] || fail "runtime library unavailable: $runtime/libcompcert.a"
[ -r "$suite/regression/Makefile" ] && [ -r "$suite/regression/Runtest" ] ||
  fail "upstream regression suite unavailable: $suite"
[ -r "$upstream_root/Makefile.config" ] || fail "upstream Makefile.config unavailable"
ccomp="$(realpath "$ccomp")"
lcc="$(realpath "$lcc")"
runtime="$(realpath "$runtime")"
suite="$(realpath "$suite")"
suite_status="$(git -C "$suite" status --porcelain --untracked-files=all)"
[ -z "$suite_status" ] || fail "upstream checkout must be clean: $suite"
expected_revision="$(git -C "$upstream_root" ls-tree HEAD test | awk '$1 == "160000" {print $3}')"
actual_revision="$(git -C "$suite" rev-parse HEAD)"
[ -n "$expected_revision" ] && [ "$actual_revision" = "$expected_revision" ] ||
  fail "suite revision $actual_revision differs from pinned revision $expected_revision"
arch="$(sed -n 's/^ARCH=//p' "$upstream_root/Makefile.config")"
model="$(sed -n 's/^MODEL=//p' "$upstream_root/Makefile.config")"
bits="$(sed -n 's/^BITSIZE=//p' "$upstream_root/Makefile.config")"
[ "$arch/$model/$bits" = x86/64/64 ] || fail "requires ARCH=x86 MODEL=64 BITSIZE=64, got $arch/$model/$bits"
timeout --kill-after="$kill_after" "$compile_timeout" true || fail "invalid compile timeout"
timeout --kill-after="$kill_after" "$runtime_timeout" true || fail "invalid runtime timeout"

if [ -n "${UPSTREAM_REGRESSION_WORK:-}" ]; then
  work="$(realpath -m "$UPSTREAM_REGRESSION_WORK")"
  case "$work/" in "$suite/"*) fail "artifact directory must be outside upstream checkout";; esac
  if [ -e "$work" ]; then
    [ -d "$work" ] && [ -z "$(find "$work" -mindepth 1 -maxdepth 1 -print -quit)" ] ||
      fail "artifact directory must be empty: $work"
  else
    mkdir -p "$work"
  fi
else
  work="$(mktemp -d "${TMPDIR:-/tmp}/lcc-upstream-regression.XXXXXX")"
  work="$(realpath "$work")"
fi
echo "artifacts: $work"
cp "$here/upstream-regression.sh" "$work/runner.sh"

hash_suite() {
  (cd "$suite" && git ls-files -z | xargs -0 sha256sum)
}

hash_suite > "$work/source-hashes-before.txt"
git -C "$suite" status --porcelain --untracked-files=all > "$work/source-status-before.txt"
printf '%s\n' "$actual_revision" > "$work/upstream-revision.txt"
sha256sum "$ccomp" "$lcc" "$runtime/libcompcert.a" "$upstream_root/Makefile.config" \
  > "$work/compiler-hashes-before.txt"
stat -c '%n %s %Y %i' "$ccomp" "$lcc" "$runtime/libcompcert.a" \
  > "$work/compiler-stat-before.txt"
git -C "$suite" archive --format=tar "$actual_revision" > "$work/upstream.tar"
for compiler_name in reference lcc; do
  mkdir -p "$work/$compiler_name/test"
  tar -xf "$work/upstream.tar" -C "$work/$compiler_name/test"
  cp "$upstream_root/Makefile.config" "$work/$compiler_name/Makefile.config"
done

cat > "$work/manifest.mk" <<'EOF'
.PHONY: lcc-regression-manifest
lcc-regression-manifest:
	@printf '%s\t%s\n' 'TESTS' '$(TESTS)' 'TESTS_COMP' '$(TESTS_COMP)' 'TESTS_DIFF' '$(TESTS_DIFF)' 'EXTRAS' '$(EXTRAS)' 'FAILURES' '$(FAILURES)' 'LIBS' '$(LIBS)'
EOF
env MAKEFLAGS= MFLAGS= make --no-print-directory -rR \
  -C "$work/reference/test/regression" -f Makefile -f "$work/manifest.mk" \
  ARCH=x86 MODEL=64 BITSIZE=64 lcc-regression-manifest > "$work/makefile-lists.tsv"

declare -A group_seen=() excluded=() case_group=() fixture=()
case_names=()
library_flags=()
while IFS=$'\t' read -r group members; do
  [ -z "${group_seen[$group]+x}" ] || fail "duplicate Makefile group: $group"
  group_seen[$group]=1
  read -r -a member_names <<< "$members"
  case "$group" in
    FAILURES)
      for case_name in "${member_names[@]}"; do excluded[$case_name]=1; done
      ;;
    LIBS) library_flags=("${member_names[@]}");;
    TESTS|TESTS_COMP|TESTS_DIFF|EXTRAS)
      [ "${#member_names[@]}" -gt 0 ] || fail "empty upstream group: $group"
      for case_name in "${member_names[@]}"; do
        [[ "$case_name" =~ ^[A-Za-z0-9_-]+$ ]] || fail "invalid upstream case: $case_name"
        [ -z "${case_group[$case_name]+x}" ] || fail "duplicate upstream case: $case_name"
        case_group[$case_name]="$group"
        case_names+=("$case_name")
      done
      ;;
    *) fail "unexpected Makefile group: $group";;
  esac
done < "$work/makefile-lists.tsv"
for group in TESTS TESTS_COMP TESTS_DIFF EXTRAS FAILURES LIBS; do
  [ -n "${group_seen[$group]+x}" ] || fail "missing upstream group: $group"
done

printf 'case\treason\n' > "$work/excluded.tsv"
for case_name in "${!excluded[@]}"; do
  [ -r "$work/reference/test/regression/$case_name.c" ] || fail "excluded source missing: $case_name"
  printf '%s\tupstream Makefile FAILURES\n' "$case_name" >> "$work/excluded.tsv"
done
printf 'group\tcase\tfixture\n' > "$work/selected.tsv"
selected=()
for case_name in "${case_names[@]}"; do
  [ -z "${excluded[$case_name]+x}" ] || continue
  [ -r "$work/reference/test/regression/$case_name.c" ] || fail "test source unavailable: $case_name"
  fixture[$case_name]="-"
  group="${case_group[$case_name]}"
  if [ "$group" = TESTS ] || [ "$group" = TESTS_COMP ]; then
    for suffix in "-$arch-$bits" "-$arch" "-$bits" ""; do
      candidate="Results/$case_name$suffix"
      if [ -f "$work/reference/test/regression/$candidate" ]; then
        fixture[$case_name]="$candidate"
        break
      fi
    done
  fi
  selected+=("$case_name")
  printf '%s\t%s\t%s\n' "$group" "$case_name" "${fixture[$case_name]}" >> "$work/selected.tsv"
done

cat > "$work/comparison-policy.txt" <<'EOF'
TESTS and TESTS_COMP: execute both compilers' binaries, require zero status,
replay their captured stdout/status through the actual upstream Runtest, and
compare stdout and status separately between compilers. Runtest uses cmp -s:
there is no numeric or floating tolerance, whitespace normalization, or NaN
canonicalization. Fixtures prefer name-arch-bits, name-arch, name-bits, name.
If no fixture exists, Runtest requires successful execution without a fixture.
TESTS_DIFF: require zero status and byte-identical differential stdout only.
EXTRAS: compile both compilers to nonempty assembly; never link or execute.
FAILURES: excluded explicitly by upstream membership and recorded separately.
All other failures/timeouts remain failures, including reference failures.
This complete upstream suite includes implementation-specific and ill-defined
probes (for example funptr2 and alias). It is a compatibility regression suite,
not a certification that every source has defined ISO C behavior.
EOF

for compiler_name in reference lcc; do
  cat > "$work/$compiler_name/test/regression/lcc-replay-output.sh" <<'EOF'
#!/usr/bin/env bash
set -eu
cat "$CAPTURE_STDOUT"
exit "$(cat "$CAPTURE_STATUS")"
EOF
done

run_timed() {
  local limit="$1" run_dir="$2" prefix="$3"
  shift 3
  printf '%q ' "$@" > "$prefix.command"
  printf '\n' >> "$prefix.command"
  : > "$prefix.status"
  local wrapper_status=0
  timeout --kill-after="$kill_after" "$limit" bash -c '
    status_file=$1
    run_dir=$2
    shift 2
    cd "$run_dir" || exit 125
    "$@"
    result=$?
    printf "%s\n" "$result" > "$status_file" || exit 125
    exit "$result"
  ' bash "$prefix.status" "$run_dir" "$@" > "$prefix.stdout" 2> "$prefix.stderr" || wrapper_status=$?
  if [ -s "$prefix.status" ]; then
    timed_status="$(cat "$prefix.status")"
  elif [ "$wrapper_status" = 124 ] || [ "$wrapper_status" = 137 ]; then
    timed_status=timeout
    printf 'timeout\n' > "$prefix.status"
  else
    timed_status="wrapper-$wrapper_status"
    printf '%s\n' "$timed_status" > "$prefix.status"
  fi
}

printf 'case\tphase\treason\n' > "$work/failures.tsv"
printf 'group\tcase\tresult\treference_compile\tlcc_compile\treference_run\tlcc_run\tfixture\n' \
  > "$work/summary.tsv"
passed=0
failed=0
issue() {
  case_failed=1
  printf 'FAIL %-18s %-20s %s\n' "$case_name" "$1" "$2" >&2
  printf '%s\t%s\t%s\n' "$case_name" "$1" "$2" >> "$work/failures.tsv"
}

compile_flags=(-stdlib "$runtime" -dparse -dc -dclight -dasm -fall -DARCH_x86 -DMODEL_64)
printf '%q ' "${compile_flags[@]}" > "$work/compile-flags.txt"
printf '\n' >> "$work/compile-flags.txt"
for case_name in "${selected[@]}"; do
  group="${case_group[$case_name]}"
  case_dir="$work/cases/$case_name"
  mkdir -p "$case_dir"
  case_failed=0
  declare -A compile_status=() run_status=()
  if [ "${fixture[$case_name]}" != - ]; then
    cp "$work/reference/test/regression/${fixture[$case_name]}" "$case_dir/expected.stdout"
  fi
  for compiler_name in reference lcc; do
    compiler="$ccomp"
    [ "$compiler_name" = reference ] || compiler="$lcc"
    run_dir="$work/$compiler_name/test/regression"
    prefix="$case_dir/$compiler_name"
    run_status[$compiler_name]=not-run
    printf 'not-run\n' > "$prefix.run.status"
    : > "$prefix.run.stdout"
    : > "$prefix.run.stderr"
    output_file="$run_dir/$case_name.compcert"
    mode_flags=(-o "$output_file" "$case_name.c" "${library_flags[@]}")
    if [ "$group" = EXTRAS ]; then
      output_file="$run_dir/$case_name.s"
      mode_flags=(-S -o "$output_file" "$case_name.c")
    fi
    run_timed "$compile_timeout" "$run_dir" "$prefix.compile" \
      "$compiler" "${compile_flags[@]}" "${mode_flags[@]}"
    compile_status[$compiler_name]="$timed_status"
    if [ "$timed_status" != 0 ]; then
      issue "$compiler_name-compile" "status=$timed_status; see $prefix.compile.stderr"
      continue
    fi
    if [ ! -s "$output_file" ]; then
      issue "$compiler_name-compile" "missing or empty output: $output_file"
      continue
    fi
    [ "$group" != EXTRAS ] || continue
    if [ -f "$run_dir/$case_name.cond" ]; then
      run_timed "$runtime_timeout" "$run_dir" "$prefix.condition" \
        env -u INTERP RUN=0 SKIP=1 EXPECT_FAIL=2 ARCH=x86 BITS=64 sh "$case_name.cond"
      if [ "$timed_status" != 0 ]; then
        issue "$compiler_name-condition" "unexpected x86-64 compiled condition status=$timed_status"
      fi
    fi
    run_timed "$runtime_timeout" "$run_dir" "$prefix.run" "$output_file"
    run_status[$compiler_name]="$timed_status"
    if [ "$timed_status" != 0 ]; then
      issue "$compiler_name-run" "status=$timed_status; see $prefix.run.stderr"
      continue
    fi
    if [ "$group" != TESTS_DIFF ]; then
      run_timed "$runtime_timeout" "$run_dir" "$prefix.runtest" \
        env -u INTERP SIMU= CAPTURE_STDOUT="$prefix.run.stdout" CAPTURE_STATUS="$prefix.run.status" \
        sh ./Runtest "$case_name" bash ./lcc-replay-output.sh
      if [ "$timed_status" != 0 ]; then
        issue "$compiler_name-runtest" "status=$timed_status; see $prefix.runtest.stdout"
      fi
    fi
  done
  if [ "$group" != EXTRAS ] && [ "${run_status[reference]}" != not-run ] && [ "${run_status[lcc]}" != not-run ]; then
    if ! cmp -s "$case_dir/reference.run.status" "$case_dir/lcc.run.status"; then
      issue differential-status "reference=${run_status[reference]} lcc=${run_status[lcc]}"
    fi
    if ! cmp -s "$case_dir/reference.run.stdout" "$case_dir/lcc.run.stdout"; then
      diff -a -u "$case_dir/reference.run.stdout" "$case_dir/lcc.run.stdout" > "$case_dir/runtime.diff" || true
      issue differential-stdout "see $case_dir/runtime.diff"
    fi
  fi
  result=PASS
  if [ "$case_failed" -eq 0 ]; then
    passed=$((passed + 1))
    printf 'PASS %-18s %s\n' "$case_name" "$group"
  else
    result=FAIL
    failed=$((failed + 1))
  fi
  printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$group" "$case_name" "$result" \
    "${compile_status[reference]}" "${compile_status[lcc]}" "${run_status[reference]}" "${run_status[lcc]}" \
    "${fixture[$case_name]}" >> "$work/summary.tsv"
done

sha256sum "$ccomp" "$lcc" "$runtime/libcompcert.a" "$upstream_root/Makefile.config" \
  > "$work/compiler-hashes-after.txt"
stat -c '%n %s %Y %i' "$ccomp" "$lcc" "$runtime/libcompcert.a" \
  > "$work/compiler-stat-after.txt"
hash_suite > "$work/source-hashes-after.txt"
git -C "$suite" status --porcelain --untracked-files=all > "$work/source-status-after.txt"
git -C "$suite" rev-parse HEAD > "$work/upstream-revision-after.txt"
stability=PASS
for receipt in compiler-hashes compiler-stat source-hashes source-status; do
  if ! cmp -s "$work/$receipt-before.txt" "$work/$receipt-after.txt"; then
    echo "FAIL stability: $receipt changed" >&2
    stability=FAIL
  fi
done
if ! cmp -s "$work/upstream-revision.txt" "$work/upstream-revision-after.txt"; then
  echo "FAIL stability: upstream checkout revision changed" >&2
  stability=FAIL
fi
printf '%s\n' "$stability" > "$work/stability.txt"
printf 'upstream regression: %d passed, %d failed, %d selected, %d upstream exclusions; stability=%s\n' \
  "$passed" "$failed" "${#selected[@]}" "${#excluded[@]}" "$stability" > "$work/result.txt"
(
  cd "$work"
  find . \( -type f -o -type l \) ! -path ./artifacts.sha256 -print0 |
    sort -z | xargs -0 -r sha256sum -- > artifacts.sha256
) || fail "cannot hash all retained artifacts: $work"
(
  cd "$work"
  sha256sum --check --strict --quiet artifacts.sha256
) || fail "artifact manifest verification failed: $work/artifacts.sha256"
cat "$work/result.txt"
echo "artifacts preserved at $work"
[ "$failed" -eq 0 ] && [ "$stability" = PASS ]
