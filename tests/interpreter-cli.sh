#!/usr/bin/env bash
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
compiler="${LCC:-$root/.lake/build/bin/lcc}"
interp_timeout="${INTERP_TIMEOUT:-30}"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
unset COMPCERT_CONFIG

[ -x "$compiler" ] || {
  printf 'no lcc at %s (rebuild the executable first)\n' "$compiler" >&2
  exit 1
}
command -v timeout >/dev/null 2>&1 || {
  printf '%s\n' 'no timeout command' >&2
  exit 1
}
timeout "$interp_timeout" true >/dev/null 2>&1 || {
  printf 'invalid INTERP_TIMEOUT: %s\n' "$interp_timeout" >&2
  exit 1
}

last_status=0
last_stdout=
last_stderr=
run_lcc() {
  local name="$1"
  shift
  last_stdout="$work/$name.out"
  last_stderr="$work/$name.err"
  set +e
  timeout "$interp_timeout" "$compiler" "$@" >"$last_stdout" 2>"$last_stderr"
  last_status=$?
  set -e
  if [ "$last_status" -eq 124 ]; then
    printf 'interpreter case timed out: %s\n' "$name" >&2
    cat "$last_stdout" "$last_stderr" >&2
    exit 1
  fi
}

fail_case() {
  local message="$1"
  printf '%s\n' "$message" >&2
  cat "$last_stdout" "$last_stderr" >&2
  exit 1
}

expect_status() {
  local expected="$1"
  if [ "$last_status" -ne "$expected" ]; then
    fail_case "expected status $expected, got $last_status"
  fi
}

expect_stdout() {
  local expected="$1"
  printf '%s' "$expected" >"$work/expected.out"
  if ! cmp -s "$work/expected.out" "$last_stdout"; then
    printf '%s\n' 'unexpected interpreter stdout' >&2
    diff -u "$work/expected.out" "$last_stdout" >&2 || true
    cat "$last_stderr" >&2
    exit 1
  fi
}

expect_diagnostic() {
  local pattern="$1"
  if ! grep -Eiq -- "$pattern" "$last_stdout" "$last_stderr"; then
    fail_case "missing diagnostic matching: $pattern"
  fi
}

expect_stdout_pattern() {
  local pattern="$1"
  if ! grep -Eiq -- "$pattern" "$last_stdout"; then
    fail_case "missing stdout matching: $pattern"
  fi
}

reject_diagnostic() {
  local pattern="$1"
  if grep -Eiq -- "$pattern" "$last_stdout" "$last_stderr"; then
    fail_case "unexpected diagnostic matching: $pattern"
  fi
}

expect_limit_failure() {
  if [ "$last_status" -eq 0 ] || [ "$last_status" -eq 126 ]; then
    fail_case "execution limit must be a nonzero driver error, got $last_status"
  fi
  expect_diagnostic 'fuel|limit'
}

cat >"$work/return.c" <<'EOF'
int main(void) { return 298; }
EOF

cat >"$work/main.c" <<'EOF'
int alternate(void) { return 73; }
int main(void) { return 3; }
EOF

cat >"$work/printf.c" <<'EOF'
extern int printf(const char *, ...);
int main(void) { return printf("p=%d\n", 7); }
EOF

cat >"$work/string-limit.c" <<'EOF'
extern int printf(const char *, ...);
int main(void) { return printf("1234\n"); }
EOF

cat >"$work/string-argument-limit.c" <<'EOF'
extern int printf(const char *, ...);
int main(void) { return printf("%s\n", "1234"); }
EOF

cat >"$work/stuck.c" <<'EOF'
volatile int zero = 0;
int main(void) { return 1 / zero; }
EOF

cat >"$work/loop.c" <<'EOF'
int main(void) { for (;;) { } }
EOF

# The two totalization limits are mandatory for every successful interpreter run.
run_lcc missing-fuel -interp -quiet -interp-string-limit 256 "$work/return.c"
[ "$last_status" -ne 0 ] || fail_case 'missing -interp-fuel was accepted'
expect_diagnostic '-interp-fuel'

run_lcc missing-string-limit -interp -quiet -interp-fuel 10000 "$work/return.c"
[ "$last_status" -ne 0 ] || fail_case 'missing -interp-string-limit was accepted'
expect_diagnostic '-interp-string-limit'

# First propagates the interpreted program's low-byte process status (298 % 256).
run_lcc first -interp -quiet -interp-fuel 10000 -interp-string-limit 256 \
  "$work/return.c"
expect_status 42
expect_stdout ''

# Random mode is never skipped; this deterministic program makes its result stable.
run_lcc random -interp -quiet -random -interp-fuel 10000 \
  -interp-string-limit 256 "$work/return.c"
expect_status 42
expect_stdout ''

# All mode has exploration status, not one terminal state's return code.
run_lcc all -interp -quiet -all -interp-fuel 10000 -interp-string-limit 256 \
  "$work/return.c"
expect_status 0
expect_stdout ''

run_lcc main -interp -quiet -main alternate -interp-fuel 10000 \
  -interp-string-limit 256 "$work/main.c"
expect_status 73
expect_stdout ''

# printf bytes are emitted once, and its return value reaches the process status.
run_lcc printf -interp -quiet -interp-fuel 10000 -interp-string-limit 256 \
  "$work/printf.c"
expect_status 4
expect_stdout $'p=7\n'

run_lcc printf-trace1 -interp -interp-fuel 10000 -interp-string-limit 256 \
  "$work/printf.c"
expect_status 4
expect_stdout_pattern '^p=7$'
expect_stdout_pattern 'observable event: extcall printf'
expect_stdout_pattern 'program terminated \(exit code = 4\)'

run_lcc printf-trace2 -interp -trace -interp-fuel 10000 \
  -interp-string-limit 256 "$work/printf.c"
expect_status 4
expect_stdout_pattern '^Time [0-9]+: in function'
expect_stdout_pattern '^--\[[^]]+\]-->$'
expect_stdout_pattern 'observable event: extcall printf'
expect_stdout_pattern 'program terminated \(exit code = 4\)'

# The bound counts the terminating NUL: six bytes succeed and five become stuck.
run_lcc string-limit-ok -interp -quiet -interp-fuel 10000 \
  -interp-string-limit 6 "$work/string-limit.c"
expect_status 5
expect_stdout $'1234\n'

run_lcc string-limit-stuck -interp -quiet -interp-fuel 10000 \
  -interp-string-limit 5 "$work/string-limit.c"
expect_status 1
expect_stdout ''
expect_diagnostic 'C-string byte limit exhausted after 5 bytes'
reject_diagnostic 'undefined behavior|stuck'

run_lcc string-limit-zero-rejected -interp -quiet -interp-fuel 10000 \
  -interp-string-limit 0 "$work/string-limit.c"
expect_status 2
expect_diagnostic 'positive.*-interp-string-limit|-interp-string-limit.*positive'

# Upstream's printf formatter deliberately renders a failed %s read as
# <bad string> and continues.  Only format-pointer exhaustion aborts the
# callback and becomes the typed string-limit completion above.
run_lcc string-argument-limit -interp -quiet -interp-fuel 10000 \
  -interp-string-limit 4 "$work/string-argument-limit.c"
expect_status 13
expect_stdout $'<bad string>\n'
reject_diagnostic 'C-string byte limit|undefined behavior|stuck'

run_lcc string-limit-trace -interp -interp-fuel 10000 \
  -interp-string-limit 5 "$work/string-limit.c"
expect_status 1
expect_diagnostic 'C-string byte limit exhausted after 5 bytes'
reject_diagnostic 'undefined behavior|stuck'

run_lcc stuck -interp -quiet -interp-fuel 10000 -interp-string-limit 256 \
  "$work/stuck.c"
expect_status 126
# As upstream `ccomp -interp -quiet`: fatal diagnostics are not trace output.
expect_stdout $'Stuck state: in function main, expression 1 / 0\nStuck subexpression: 1 / 0\nERROR: Undefined behavior\n'

run_lcc stuck-diagnostic -interp -interp-fuel 10000 -interp-string-limit 256 \
  "$work/stuck.c"
expect_status 126
expect_diagnostic 'undefined behavior|stuck'
reject_diagnostic 'C-string byte limit'

# Bound exhaustion must fail as a driver limit, never as successful termination
# or undefined behavior.  Exercise both execution engines.
run_lcc first-limit -interp -quiet -interp-fuel 1 -interp-string-limit 256 \
  "$work/loop.c"
expect_limit_failure

run_lcc all-limit -interp -quiet -all -interp-fuel 1 -interp-string-limit 256 \
  "$work/loop.c"
expect_limit_failure

run_lcc all-string-limit -interp -quiet -all -interp-fuel 10000 \
  -interp-string-limit 5 "$work/string-limit.c"
expect_status 1
expect_stdout ''
expect_diagnostic 'C-string byte limit exhausted after 5 bytes'
reject_diagnostic 'undefined behavior|stuck'

run_lcc all-string-limit-multiple -interp -quiet -all -interp-fuel 10000 \
  -interp-string-limit 5 "$work/string-limit.c" "$work/printf.c"
expect_status 1
expect_stdout ''
expect_diagnostic 'C-string byte limit exhausted after 5 bytes'
reject_diagnostic 'undefined behavior|stuck'

run_lcc first-multiple -interp -quiet -interp-fuel 10000 -interp-string-limit 256 \
  "$work/return.c" "$work/printf.c"
expect_status 42
expect_stdout ''

run_lcc all-multiple -interp -quiet -all -interp-fuel 10000 -interp-string-limit 256 \
  "$work/printf.c" "$work/printf.c"
expect_status 0
expect_stdout $'p=7\np=7\n'

printf '%s\n' 'interpreter CLI checks passed'
