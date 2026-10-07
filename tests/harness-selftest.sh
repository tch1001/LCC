#!/usr/bin/env bash
# Focused tests for tests/run.sh.  Uses only temporary C stubs and fake
# compilers; it does not compile or modify the real corpus.
set -euo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
runner="$here/run.sh"
scratch="$(mktemp -d)"
trap 'rm -rf "$scratch"' EXIT

corpus="$scratch/corpus"
runtime="$scratch/runtime"
fake_log="$scratch/compiler.log"
mkdir -p "$corpus" "$runtime"

fail() {
  echo "harness selftest: $*" >&2
  exit 1
}

make_test() {
  local name="$1" mode="$2"
  local flags="${3:-}"
  {
    if [ -n "$flags" ]; then
      printf '// FLAGS: %s\n' "$flags"
    fi
    printf '// SELFTEST: %s\n' "$mode"
    printf 'int main(void) { return 0; }\n'
  } >"$corpus/$name.c"
}

make_test 01_pass pass '-fselftest -DVALUE=7'
make_test 01_pass_extra plain-pass
make_test 02_ref_asm_fail ref-asm-fail
make_test 03_lcc_link_fail lcc-link-fail
make_test 04_ref_link_fail ref-link-fail
make_test 05_lcc_no_exe lcc-no-exe
make_test 06_lcc_asm_timeout lcc-asm-timeout
make_test 07_runtime_timeout runtime-timeout
make_test 08_runtime_signal runtime-signal
make_test 09_exit_124 exit-124
make_test 10_lcc_no_asm lcc-no-asm
make_test 11_lcc_asm_signal lcc-asm-signal
make_test 12_lcc_asm_exit_124 lcc-asm-exit-124
make_test 13_signal_vs_status signal-vs-status
make_test 14_lcc_link_signal lcc-link-signal
make_test 15_lcc_link_exit_124 lcc-link-exit-124
make_test 16_lcc_asm_exit_143 lcc-asm-exit-143
make_test 17_string_labels string-labels-pass
make_test 18_string_content string-labels-content
make_test 19_instruction_order string-labels-order

fake_cc="$scratch/fake-cc"
cat >"$fake_cc" <<'FAKE_CC'
#!/usr/bin/env bash
set -u

side="${0##*/}"
case "$side" in
  ref-cc) side=ref ;;
  lcc-cc) side=lcc ;;
  *) exit 97 ;;
esac

assembly=0
output=""
source_file=""
previous=""
for argument in "$@"; do
  if [ "$previous" = "-o" ]; then
    output="$argument"
    previous=""
    continue
  fi
  case "$argument" in
    -S) assembly=1 ;;
    -o) previous=-o ;;
    *.c) source_file="$argument" ;;
  esac
done
[ -n "$source_file" ] && [ -n "$output" ] || exit 96

mode="$(sed -n 's|^// SELFTEST: ||p' "$source_file" | head -1)"
printf '%s|%s|' "$side" "$mode" >>"$FAKE_LOG"
printf '<%s>' "$@" >>"$FAKE_LOG"
printf '\n' >>"$FAKE_LOG"

if [ "$mode" = pass ]; then
  saw_feature=0
  saw_define=0
  for argument in "$@"; do
    [ "$argument" = -fselftest ] && saw_feature=1
    [ "$argument" = -DVALUE=7 ] && saw_define=1
  done
  [ "$saw_feature" -eq 1 ] && [ "$saw_define" -eq 1 ] || exit 95
fi

if [ "$assembly" -eq 1 ]; then
  case "$mode:$side" in
    ref-asm-fail:ref) exit 41 ;;
    lcc-asm-timeout:lcc) sleep 2 ;;
    lcc-no-asm:lcc) exit 0 ;;
    lcc-asm-signal:lcc) kill -TERM "$$" ;;
    lcc-asm-exit-124:lcc) printf 'deliberate exit 124\n' >&2; exit 124 ;;
    lcc-asm-exit-143:lcc) printf 'deliberate exit 143\n' >&2; exit 143 ;;
  esac
  case "$mode" in
    string-labels-pass|string-labels-content|string-labels-order)
      if [ "$side" = ref ]; then
        payload1='"alpha\000"'
        payload2='"beta\000"'
        reference1=__stringlit_1
        reference2=__stringlit_2
      else
        payload1='"beta\000"'
        [ "$mode" = string-labels-content ] && payload1='"gamma\000"'
        payload2='"alpha\000"'
        reference1=__stringlit_2
        reference2=__stringlit_1
        if [ "$mode" = string-labels-order ]; then
          reference1=__stringlit_1
          reference2=__stringlit_2
        fi
      fi
      {
        printf '%s\n' $'\t.section\t.rodata.str1.1,"aMS",@progbits,1'
        printf '%s\n' $'\t.align\t1' '__stringlit_1:'
        printf '\t.ascii\t%s\n' "$payload1"
        printf '%s\n' $'\t.type\t__stringlit_1, @object' $'\t.size\t__stringlit_1, . - __stringlit_1'
        printf '%s\n' $'\t.section\t.rodata.str1.1,"aMS",@progbits,1'
        printf '%s\n' $'\t.align\t1' '__stringlit_2:'
        printf '\t.ascii\t%s\n' "$payload2"
        printf '%s\n' $'\t.type\t__stringlit_2, @object' $'\t.size\t__stringlit_2, . - __stringlit_2'
        printf '%s\n' $'\t.text' 'probe:'
        printf '\tleaq\t%s(%%rip), %%rdi\n' "$reference1"
        printf '\tleaq\t%s(%%rip), %%rsi\n' "$reference2"
        printf '%s\n' $'\tret'
      } >"$output"
      exit 0
      ;;
  esac
  printf 'same assembly\n' >"$output"
  exit 0
fi

case "$mode:$side" in
  lcc-link-fail:lcc) exit 42 ;;
  ref-link-fail:ref) exit 43 ;;
  lcc-no-exe:lcc) exit 0 ;;
  lcc-link-signal:lcc) kill -KILL "$$" ;;
  lcc-link-exit-124:lcc) printf 'deliberate exit 124\n' >&2; exit 124 ;;
esac

{
  printf '%s\n' '#!/usr/bin/env bash'
  case "$mode" in
    runtime-timeout) printf '%s\n' 'sleep 2' ;;
    runtime-signal) printf '%s\n' 'kill -SEGV "$$"' ;;
    signal-vs-status)
      if [ "$side" = ref ]; then
        printf '%s\n' 'kill -TERM "$$"'
      else
        printf '%s\n' 'exit 143'
      fi
      ;;
    exit-124) printf '%s\n' 'printf "exit 124\n"' 'exit 124' ;;
    *) printf '%s\n' 'printf "pass\n"' 'exit 42' ;;
  esac
} >"$output"
chmod +x "$output"
FAKE_CC
chmod +x "$fake_cc"
ln -s "$fake_cc" "$scratch/ref-cc"
ln -s "$fake_cc" "$scratch/lcc-cc"

last_output="$scratch/last.out"
run_case() {
  local expected_status="$1"
  shift
  local actual_status
  set +e
  TEST_DIR="$corpus" \
  CCOMP="$scratch/ref-cc" \
  LCC="$scratch/lcc-cc" \
  RUNTIME="$runtime" \
  FAKE_LOG="$fake_log" \
  TIMEOUT=0.5 \
  RUNTIMEOUT=0.5 \
  TIMEOUT_KILL_AFTER=0.1 \
    "$runner" "$@" >"$last_output" 2>&1
  actual_status=$?
  set -e
  if [ "$actual_status" -ne "$expected_status" ]; then
    sed -n '1,120p' "$last_output" >&2
    sed -n '1,120p' "$fake_log" >&2
    fail "expected status $expected_status, got $actual_status for: $*"
  fi
}

assert_output() {
  grep -F -- "$1" "$last_output" >/dev/null || {
    sed -n '1,120p' "$last_output" >&2
    fail "missing output: $1"
  }
}

assert_not_output() {
  if grep -F -- "$1" "$last_output" >/dev/null; then
    sed -n '1,120p' "$last_output" >&2
    fail "unexpected output: $1"
  fi
}

: >"$fake_log"
run_case 0 01_pass 01_pass
assert_output 'ok exit=42'
assert_output 'tests selected:                       1'
assert_output 'receipt rows:                         1   complete and unique'
[ "$(grep -c '^01_pass ' "$last_output")" -eq 1 ] || \
  fail "exact selection did not emit exactly one 01_pass row"
[ "$(grep -c '^01_pass_extra ' "$last_output")" -eq 0 ] || \
  fail "exact selection accidentally included a substring match"
[ "$(wc -l <"$fake_log")" -eq 4 ] || fail "duplicate filter ran a test more than once"
[ "$(grep -c -- '<-fselftest><-DVALUE=7>' "$fake_log")" -eq 4 ] || \
  fail "FLAGS were not preserved across all compiler invocations"

: >"$fake_log"
run_case 0 01_pass --glob '01_pass*' --glob '*pass_extra.c'
assert_output 'tests selected:                       2'
assert_output 'receipt rows:                         2   complete and unique'
[ "$(wc -l <"$fake_log")" -eq 8 ] || \
  fail "overlapping exact/glob selectors were not deduplicated"
[ "$(grep -c '^01_pass ' "$last_output")" -eq 1 ] || fail "missing exact glob receipt row"
[ "$(grep -c '^01_pass_extra ' "$last_output")" -eq 1 ] || fail "missing pattern receipt row"

run_case 0 01_pass.c
assert_output 'tests selected:                       1'

run_case 2 pass
assert_output 'no test named: pass'

run_case 2 does-not-exist
assert_output 'no test named: does-not-exist'

run_case 2 --glob 'does-not-exist*'
assert_output 'no tests match glob: does-not-exist*'

run_case 1 02_ref_asm_fail
assert_output 'CCOMP-FAIL'

run_case 1 03_lcc_link_fail
assert_output 'LCC-COMPILE/LINK-FAIL'

run_case 1 04_ref_link_fail
assert_output 'CCOMP-COMPILE/LINK-FAIL'

run_case 1 05_lcc_no_exe
assert_output 'LCC-NO-EXE'

run_case 1 06_lcc_asm_timeout
assert_output 'LCC-TIMEOUT'
assert_not_output 'LCC-SIGNAL'

run_case 1 07_runtime_timeout
assert_output 'BOTH-RUN-TIMEOUT'
assert_not_output 'RUNTIME-SIGNAL'

run_case 1 08_runtime_signal
assert_output 'RUNTIME-SIGNAL'
assert_output 'termination ref=signal:11 lcc=signal:11'
assert_not_output 'RUN-TIMEOUT'

run_case 0 09_exit_124
assert_output 'ok exit=124'
assert_not_output 'RUN-TIMEOUT'
assert_not_output 'RUNTIME-SIGNAL'

run_case 1 10_lcc_no_asm
assert_output 'LCC-NO-ASM'

run_case 1 11_lcc_asm_signal
assert_output 'LCC-SIGNAL'
assert_output 'terminated by signal 15'
assert_not_output 'LCC-TIMEOUT'

run_case 1 12_lcc_asm_exit_124
assert_output 'LCC-FAIL'
assert_output 'deliberate exit 124'
assert_not_output 'LCC-TIMEOUT'
assert_not_output 'LCC-SIGNAL'

run_case 1 13_signal_vs_status
assert_output 'RUNTIME-SIGNAL'
assert_output 'termination ref=signal:15 lcc=exit:143'

run_case 1 14_lcc_link_signal
assert_output 'LCC-SIGNAL'
assert_output 'compile/link terminated by signal 9'
assert_not_output 'LCC-TIMEOUT'

run_case 1 15_lcc_link_exit_124
assert_output 'LCC-COMPILE/LINK-FAIL'
assert_output 'deliberate exit 124'
assert_not_output 'LCC-TIMEOUT'
assert_not_output 'LCC-SIGNAL'

run_case 1 16_lcc_asm_exit_143
assert_output 'LCC-FAIL'
assert_output 'deliberate exit 143'
assert_not_output 'LCC-TIMEOUT'
assert_not_output 'LCC-SIGNAL'

run_case 0 17_string_labels
assert_output 'string-labels'
assert_output 'assembly explained (tabs/regs/string-labels): 1   unexplained: 0'
assert_not_output ' ordering '

run_case 1 18_string_content
assert_output 'asm differs'
assert_not_output ' string-labels '
assert_not_output ' ordering '

run_case 1 19_instruction_order
assert_output 'asm differs'
assert_not_output ' string-labels '
assert_not_output ' ordering '

echo 'harness selftest: ok'
