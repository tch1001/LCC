#!/usr/bin/env bash
# Differential smoke test over the pinned CompCert-small-tests submodule.
#
# This runner intentionally selects upstream programs that are runnable tests,
# have checked-in expected stdout, and do not rely on known undefined behavior.
# It compares each compiler's runtime status and stdout as separate artifacts.
#
# Usage: tests/upstream-smoke.sh [case ...]
#
# Environment:
#   UPSTREAM_TEST_DIR  CompCert-small-tests checkout (default ../test)
#   CCOMP              reference compiler (default ../ccomp)
#   LCC                compiler under test (default .lake/build/bin/lcc)
#   RUNTIME            CompCert runtime directory (default ../runtime)
#   TIMEOUT            compile/link timeout per compiler (default 180)
#   RUNTIMEOUT         execution timeout per binary (default 90)
#   TIMEOUT_KILL_AFTER grace period before SIGKILL (default 5)
#   UPSTREAM_SMOKE_WORK empty/nonexistent artifact directory (default mktemp)
set -u

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
upstream_root="$(cd "$root/.." && pwd)"

suite="${UPSTREAM_TEST_DIR:-$upstream_root/test}"
ccomp="${CCOMP:-$upstream_root/ccomp}"
lcc="${LCC:-$root/.lake/build/bin/lcc}"
runtime="${RUNTIME:-$upstream_root/runtime}"
compile_timeout="${TIMEOUT:-180}"
runtime_timeout="${RUNTIMEOUT:-90}"
kill_after="${TIMEOUT_KILL_AFTER:-5}"

all_cases=(
  regression-varargs2
  regression-telescopes
  regression-struct8
  regression-struct11
  regression-struct12
  regression-floats-basics
  benchmark-fftw
  benchmark-siphash24
  benchmark-perlin
  benchmark-lists
  benchmark-knucleotide
  benchmark-almabench
)

arch=""
model=""

usage() {
  cat <<'EOF'
usage: tests/upstream-smoke.sh [case ...]

Cases:
  regression-varargs2        va_list reuse/copy, register overflow, struct varargs
  regression-telescopes      mixed int/long long/double calls and returns
  regression-struct8         small and mixed-field structure arguments/results
  regression-struct11        by-value nested structures containing bitfields
  regression-struct12        256-byte structure return and overlapping union layout
  regression-floats-basics   target IEEE literal rounding and representation checks
  benchmark-fftw             generated floating-point FFT kernel
  benchmark-siphash24        million-iteration 64-bit hash/vector test
  benchmark-perlin           floating-point three-dimensional noise workload
  benchmark-lists            allocation, recursion, and pointer-heavy list workload
  benchmark-knucleotide      file I/O, allocation, hashing, sorting, and strings
  benchmark-almabench        larger libm-heavy astronomical computation
EOF
}

fail() {
  echo "upstream smoke: $*" >&2
  exit 1
}

case_config() {
  source_rel=""
  expected_rel=""
  source_dir_rel=""
  compile_flags=()
  link_flags=()
  run_args=()
  suitability=""

  case "$1" in
    regression-varargs2)
      source_rel="regression/varargs2.c"
      expected_rel="regression/Results/varargs2"
      source_dir_rel="regression"
      suitability="exact va_arg types; upstream runnable compiled test"
      ;;
    regression-telescopes)
      source_rel="regression/telescopes.c"
      expected_rel="regression/Results/telescopes"
      source_dir_rel="regression"
      suitability="defined mixed scalar calls and conditional results"
      ;;
    regression-struct8)
      source_rel="regression/struct8.c"
      expected_rel="regression/Results/struct8"
      source_dir_rel="regression"
      suitability="defined small and mixed-field aggregate passing"
      ;;
    regression-struct11)
      source_rel="regression/struct11.c"
      expected_rel="regression/Results/struct11"
      source_dir_rel="regression"
      suitability="zero-initialized nested bitfield aggregate passed by value"
      ;;
    regression-struct12)
      source_rel="regression/struct12.c"
      expected_rel="regression/Results/struct12"
      source_dir_rel="regression"
      suitability="large aggregate result is materialized before overlapping write"
      ;;
    regression-floats-basics)
      source_rel="regression/floats-basics.c"
      expected_rel="regression/Results/floats-basics"
      source_dir_rel="regression"
      suitability="upstream target-representation test; no out-of-range conversion"
      ;;
    benchmark-fftw)
      source_rel="c/fftw.c"
      expected_rel="c/Results/fftw"
      source_dir_rel="c"
      suitability="bounded generated FFT kernel with in-range array accesses"
      ;;
    benchmark-siphash24)
      source_rel="c/siphash24.c"
      expected_rel="c/Results/siphash24"
      source_dir_rel="c"
      suitability="unsigned fixed-width-style shifts and checked vectors"
      ;;
    benchmark-perlin)
      source_rel="c/perlin.c"
      expected_rel="c/Results/perlin"
      source_dir_rel="c"
      suitability="bounded libm workload with in-range floor-to-int conversions"
      ;;
    benchmark-lists)
      source_rel="c/lists.c"
      expected_rel="c/Results/lists"
      source_dir_rel="c"
      run_args=(300 1)
      suitability="bounded allocation/recursion workload; reduced deterministic size"
      ;;
    benchmark-knucleotide)
      source_rel="c/knucleotide.c"
      expected_rel="c/Results/knucleotide"
      source_dir_rel="c"
      suitability="checked input file, bounded hashing/allocation/string workload"
      ;;
    benchmark-almabench)
      source_rel="c/almabench.c"
      expected_rel="c/Results/almabench"
      source_dir_rel="c"
      suitability="bounded libm-heavy benchmark with checked output"
      ;;
    *)
      return 1
      ;;
  esac

  if [[ "$1" == regression-* ]]; then
    compile_flags=(-fall "-DARCH_$arch" "-DMODEL_$model")
  else
    link_flags=(-lm)
  fi
}

if [ "${1:-}" = "--help" ]; then
  usage
  exit 0
fi

selected=()
declare -A seen=()
if [ "$#" -eq 0 ]; then
  selected=("${all_cases[@]}")
else
  for requested in "$@"; do
    case_config "$requested" || fail "unknown case: $requested"
    if [ -z "${seen[$requested]+x}" ]; then
      selected+=("$requested")
      seen[$requested]=1
    fi
  done
fi

[ -x "$ccomp" ] || fail "reference compiler unavailable: $ccomp"
[ -x "$lcc" ] || fail "LCC unavailable: $lcc"
[ -d "$runtime" ] || fail "runtime directory unavailable: $runtime"
[ -d "$suite/regression" ] && [ -d "$suite/c" ] ||
  fail "upstream suite unavailable at $suite (initialize the test submodule or set UPSTREAM_TEST_DIR)"
command -v timeout >/dev/null 2>&1 || fail "timeout command unavailable"
command -v sha256sum >/dev/null 2>&1 || fail "sha256sum command unavailable"

timeout --kill-after="$kill_after" "$compile_timeout" true >/dev/null 2>&1 ||
  fail "invalid TIMEOUT or TIMEOUT_KILL_AFTER"
timeout --kill-after="$kill_after" "$runtime_timeout" true >/dev/null 2>&1 ||
  fail "invalid RUNTIMEOUT or TIMEOUT_KILL_AFTER"

arch="$(sed -n 's/^ARCH=//p' "$upstream_root/Makefile.config" | head -1)"
model="$(sed -n 's/^MODEL=//p' "$upstream_root/Makefile.config" | head -1)"
[ -n "$arch" ] && [ -n "$model" ] || fail "cannot read ARCH/MODEL from $upstream_root/Makefile.config"

expected_revision="$(git -C "$upstream_root" ls-tree HEAD test 2>/dev/null | awk '$1 == "160000" {print $3}')"
actual_revision="$(git -C "$suite" rev-parse HEAD 2>/dev/null || true)"
[ -n "$expected_revision" ] || fail "cannot determine pinned test submodule revision"
[ "$actual_revision" = "$expected_revision" ] ||
  fail "upstream suite revision $actual_revision does not match pinned revision $expected_revision"

needs_knucleotide_input=0
for case_name in "${selected[@]}"; do
  case_config "$case_name" || fail "internal case configuration missing: $case_name"
  [ -r "$suite/$source_rel" ] || fail "source unavailable for $case_name: $suite/$source_rel"
  [ -r "$suite/$expected_rel" ] || fail "expected stdout unavailable for $case_name: $suite/$expected_rel"
  if [ "$case_name" = benchmark-knucleotide ]; then
    needs_knucleotide_input=1
  fi
done
if [ "$needs_knucleotide_input" -eq 1 ]; then
  [ -r "$suite/c/Results/knucleotide-input.txt" ] ||
    fail "required benchmark input unavailable: $suite/c/Results/knucleotide-input.txt"
fi

if [ -n "${UPSTREAM_SMOKE_WORK:-}" ]; then
  work="$UPSTREAM_SMOKE_WORK"
  if [ -e "$work" ]; then
    [ -d "$work" ] || fail "UPSTREAM_SMOKE_WORK is not a directory: $work"
    [ -z "$(find "$work" -mindepth 1 -maxdepth 1 -print -quit)" ] ||
      fail "UPSTREAM_SMOKE_WORK must be empty: $work"
  else
    mkdir -p "$work" || fail "cannot create artifact directory: $work"
  fi
else
  work="$(mktemp -d "${TMPDIR:-/tmp}/lcc-upstream-smoke.XXXXXX")" || fail "cannot create artifact directory"
fi

printf '%s\n' "$actual_revision" > "$work/upstream-revision.txt"
printf 'ARCH=%s\nMODEL=%s\n' "$arch" "$model" > "$work/target.txt"
printf '%s\n' "${selected[@]}" > "$work/selected-cases.txt"
sha256sum "$ccomp" "$lcc" > "$work/compiler-hashes-before.txt"
stat -c '%n %s %Y %i' "$ccomp" "$lcc" > "$work/compiler-stat-before.txt"

run_timed() {
  local limit="$1" run_dir="$2" stdout_file="$3" stderr_file="$4" status_file="$5"
  shift 5
  local wrapper_status

  rm -f "$status_file"
  timeout --kill-after="$kill_after" "$limit" bash -c '
    status_file=$1
    run_dir=$2
    shift 2
    cd "$run_dir" || exit 125
    "$@"
    status=$?
    printf "%s\n" "$status" > "$status_file" || exit 125
    exit "$status"
  ' bash "$status_file" "$run_dir" "$@" >"$stdout_file" 2>"$stderr_file"
  wrapper_status=$?

  if [ -r "$status_file" ]; then
    timed_status="$(head -1 "$status_file")"
    timed_out=0
  else
    printf 'timeout\n' > "$status_file"
    timed_status="$wrapper_status"
    timed_out=1
  fi
}

diagnostic() {
  { cat "$1"; cat "$2"; } 2>/dev/null | head -c 160 | tr '\n' ' '
}

printf 'artifacts: %s\n' "$work"
printf '%-27s %-18s %s\n' TEST RESULT NOTE
printf '%s\n' '--------------------------------------------------------------------------------'
printf 'test\tresult\treference_status\tlcc_status\tnote\n' > "$work/summary.tsv"

passed=0
failed=0
for case_name in "${selected[@]}"; do
  case_config "$case_name"
  case_dir="$work/$case_name"
  source_dir="$suite/$source_dir_rel"
  source_path="$suite/$source_rel"
  expected_path="$suite/$expected_rel"
  mkdir -p "$case_dir"
  cp "$expected_path" "$case_dir/expected.stdout"
  sha256sum "$source_path" "$expected_path" > "$case_dir/upstream-inputs.sha256"
  printf '%s\n' "$suitability" > "$case_dir/suitability.txt"

  ref_exe="$case_dir/reference.exe"
  lcc_exe="$case_dir/lcc.exe"
  run_timed "$compile_timeout" "$source_dir" \
    "$case_dir/reference.compile.stdout" "$case_dir/reference.compile.stderr" \
    "$case_dir/reference.compile.status" \
    "$ccomp" "${compile_flags[@]}" "$source_path" -o "$ref_exe" \
    "-L$runtime" "${link_flags[@]}"
  ref_compile_status="$timed_status"
  ref_compile_timeout="$timed_out"

  run_timed "$compile_timeout" "$source_dir" \
    "$case_dir/lcc.compile.stdout" "$case_dir/lcc.compile.stderr" \
    "$case_dir/lcc.compile.status" \
    "$lcc" "${compile_flags[@]}" "$source_path" -o "$lcc_exe" \
    "-L$runtime" "${link_flags[@]}"
  lcc_compile_status="$timed_status"
  lcc_compile_timeout="$timed_out"

  result="PASS"
  note="stdout and status match upstream expectation"
  ref_run_status="-"
  lcc_run_status="-"
  : > "$case_dir/reference.stdout"
  : > "$case_dir/reference.stderr"
  : > "$case_dir/lcc.stdout"
  : > "$case_dir/lcc.stderr"
  printf 'not-run\n' > "$case_dir/reference.status"
  printf 'not-run\n' > "$case_dir/lcc.status"

  if [ "$ref_compile_timeout" -eq 1 ]; then
    result="REF-COMPILE-TIMEOUT"
    note="reference compile exceeded ${compile_timeout}s"
  elif [ "$ref_compile_status" != 0 ] || [ ! -x "$ref_exe" ]; then
    result="REF-COMPILE-FAIL"
    note="$(diagnostic "$case_dir/reference.compile.stdout" "$case_dir/reference.compile.stderr")"
  elif [ "$lcc_compile_timeout" -eq 1 ]; then
    result="LCC-COMPILE-TIMEOUT"
    note="LCC compile exceeded ${compile_timeout}s"
  elif [ "$lcc_compile_status" != 0 ] || [ ! -x "$lcc_exe" ]; then
    result="LCC-COMPILE-FAIL"
    note="$(diagnostic "$case_dir/lcc.compile.stdout" "$case_dir/lcc.compile.stderr")"
  else
    run_timed "$runtime_timeout" "$source_dir" \
      "$case_dir/reference.stdout" "$case_dir/reference.stderr" \
      "$case_dir/reference.status" "$ref_exe" "${run_args[@]}"
    ref_run_status="$timed_status"
    ref_run_timeout="$timed_out"

    run_timed "$runtime_timeout" "$source_dir" \
      "$case_dir/lcc.stdout" "$case_dir/lcc.stderr" \
      "$case_dir/lcc.status" "$lcc_exe" "${run_args[@]}"
    lcc_run_status="$timed_status"
    lcc_run_timeout="$timed_out"

    if [ "$ref_run_timeout" -eq 1 ]; then
      result="REF-RUN-TIMEOUT"
      note="reference execution exceeded ${runtime_timeout}s"
    elif [ "$lcc_run_timeout" -eq 1 ]; then
      result="LCC-RUN-TIMEOUT"
      note="LCC execution exceeded ${runtime_timeout}s"
    elif [ "$ref_run_status" != 0 ]; then
      result="REF-STATUS"
      note="reference exited $ref_run_status; zero required by selected upstream test"
    elif ! cmp -s "$case_dir/expected.stdout" "$case_dir/reference.stdout"; then
      result="REF-EXPECTED-DIFF"
      note="reference stdout differs from checked-in upstream result"
      diff -a -u "$case_dir/expected.stdout" "$case_dir/reference.stdout" \
        > "$case_dir/reference-expected.diff" || true
    elif [ "$lcc_run_status" != "$ref_run_status" ]; then
      result="STATUS-DIFF"
      note="reference=$ref_run_status LCC=$lcc_run_status"
    elif ! cmp -s "$case_dir/reference.stdout" "$case_dir/lcc.stdout"; then
      result="STDOUT-DIFF"
      note="runtime stdout differs"
      diff -a -u "$case_dir/reference.stdout" "$case_dir/lcc.stdout" \
        > "$case_dir/runtime.diff" || true
    fi
  fi

  if [ "$result" = PASS ]; then
    passed=$((passed + 1))
  else
    failed=$((failed + 1))
  fi
  printf '%-27s %-18s %s\n' "$case_name" "$result" "$note"
  printf '%s\t%s\t%s\t%s\t%s\n' \
    "$case_name" "$result" "$ref_run_status" "$lcc_run_status" "$note" \
    >> "$work/summary.tsv"
done

sha256sum "$ccomp" "$lcc" > "$work/compiler-hashes-after.txt"
stat -c '%n %s %Y %i' "$ccomp" "$lcc" > "$work/compiler-stat-after.txt"
if ! cmp -s "$work/compiler-hashes-before.txt" "$work/compiler-hashes-after.txt" ||
   ! cmp -s "$work/compiler-stat-before.txt" "$work/compiler-stat-after.txt"; then
  echo "compiler binaries changed during the run" > "$work/binary-stability.txt"
  failed=$((failed + 1))
  stability="FAIL"
else
  echo "compiler binaries unchanged" > "$work/binary-stability.txt"
  stability="PASS"
fi

printf '%s\n' '--------------------------------------------------------------------------------'
printf 'passed: %d  failed: %d  selected: %d  binary stability: %s\n' \
  "$passed" "$failed" "${#selected[@]}" "$stability"
printf 'artifacts preserved at %s\n' "$work"
[ "$failed" -eq 0 ]
