#!/usr/bin/env bash
# Focused GCC, CompCert, and LCC mixed-object ABI smoke test for x86-64.
#
# Usage: tests/abi-smoke.sh
#
# Environment:
#   CC              host C compiler (default gcc)
#   CCOMP           upstream CompCert compiler (default ../ccomp)
#   LCC             compiler under test (default .lake/build/bin/lcc)
#   RUNTIME         CompCert runtime directory (default ../runtime)
#   TIMEOUT         per compile/link invocation timeout (default 180)
#   RUNTIMEOUT      per executable timeout (default 30)
#   ABI_SMOKE_WORK  empty/nonexistent artifact directory (default mktemp)
set -u

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
upstream_root="$(cd "$root/.." && pwd)"

cc="${CC:-gcc}"
ccomp="${CCOMP:-$upstream_root/ccomp}"
lcc="${LCC:-$root/.lake/build/bin/lcc}"
runtime="${RUNTIME:-$upstream_root/runtime}"
compile_timeout="${TIMEOUT:-180}"
runtime_timeout="${RUNTIMEOUT:-30}"
kill_after="${TIMEOUT_KILL_AFTER:-5}"

fail() {
  echo "ABI smoke: $*" >&2
  exit 1
}

command -v "$cc" >/dev/null 2>&1 || fail "host compiler unavailable: $cc"
[ -x "$ccomp" ] || fail "CompCert compiler unavailable: $ccomp"
[ -x "$lcc" ] || fail "LCC unavailable: $lcc"
[ -d "$runtime" ] || fail "runtime directory unavailable: $runtime"
command -v timeout >/dev/null 2>&1 || fail "timeout command unavailable"
command -v sha256sum >/dev/null 2>&1 || fail "sha256sum command unavailable"

arch="$(sed -n 's/^ARCH=//p' "$upstream_root/Makefile.config" | head -1)"
model="$(sed -n 's/^MODEL=//p' "$upstream_root/Makefile.config" | head -1)"
[ "$arch" = x86 ] && [ "$model" = 64 ] ||
  fail "callee-saved probe requires configured ARCH=x86 MODEL=64 (got $arch/$model)"

timeout --kill-after="$kill_after" "$compile_timeout" true >/dev/null 2>&1 ||
  fail "invalid TIMEOUT or TIMEOUT_KILL_AFTER"
timeout --kill-after="$kill_after" "$runtime_timeout" true >/dev/null 2>&1 ||
  fail "invalid RUNTIMEOUT or TIMEOUT_KILL_AFTER"

if [ -n "${ABI_SMOKE_WORK:-}" ]; then
  work="$ABI_SMOKE_WORK"
  if [ -e "$work" ]; then
    [ -d "$work" ] || fail "ABI_SMOKE_WORK is not a directory: $work"
    [ -z "$(find "$work" -mindepth 1 -maxdepth 1 -print -quit)" ] ||
      fail "ABI_SMOKE_WORK must be empty: $work"
  else
    mkdir -p "$work" || fail "cannot create artifact directory: $work"
  fi
else
  work="$(mktemp -d "${TMPDIR:-/tmp}/lcc-abi-smoke.XXXXXX")" || fail "cannot create artifact directory"
fi

cat > "$work/abi.h" <<'EOF'
#ifndef LCC_ABI_SMOKE_H
#define LCC_ABI_SMOKE_H

struct small_value {
  long integer;
  double fraction;
};

struct large_value {
  long values[5];
  double tail;
};

typedef long (*long_callback)(long, double, long);

double fixed_mix(long, double, long, double, long, double, long, double,
                 long, double, long, double, long, double, long, double,
                 double, double);
struct small_value mix_small(struct small_value, struct small_value, long);
struct large_value rotate_large(struct large_value, long);
void mix_varargs(int, long *, double *, ...);
long invoke_callback(long_callback, long, double, long);
unsigned long abi_stress(unsigned long, unsigned long, unsigned long,
                         unsigned long, unsigned long, unsigned long,
                         unsigned long, unsigned long, unsigned long,
                         unsigned long);
int check_callee_saved(void);

#endif
EOF

cat > "$work/provider.c" <<'EOF'
#include "abi.h"
#include <stdarg.h>

double fixed_mix(long a1, double b1, long a2, double b2,
                 long a3, double b3, long a4, double b4,
                 long a5, double b5, long a6, double b6,
                 long a7, double b7, long a8, double b8,
                 double b9, double b10)
{
  long integer_part = a1 + 2 * a2 + 3 * a3 + 4 * a4
                    + 5 * a5 + 6 * a6 + 7 * a7 + 8 * a8;
  double floating_part = 2.0 * b1 + 4.0 * b2 + 6.0 * b3 + 8.0 * b4
                       + 10.0 * b5 + 12.0 * b6 + 14.0 * b7 + 16.0 * b8
                       + 18.0 * b9 + 20.0 * b10;
  return (double) integer_part + floating_part;
}

struct small_value mix_small(struct small_value left,
                             struct small_value right, long bias)
{
  struct small_value result = {
    left.integer + right.integer + bias,
    left.fraction - right.fraction + 0.5
  };
  return result;
}

struct large_value rotate_large(struct large_value input, long delta)
{
  struct large_value result;
  int index;
  result.values[0] = input.values[4] + delta;
  for (index = 1; index < 5; ++index)
    result.values[index] = input.values[index - 1] - delta;
  result.tail = input.tail + 0.25;
  return result;
}

void mix_varargs(int count, long *integer_sum, double *floating_sum, ...)
{
  va_list arguments;
  int index;
  *integer_sum = 0;
  *floating_sum = 0.0;
  va_start(arguments, floating_sum);
  for (index = 0; index < count; ++index) {
    *integer_sum += va_arg(arguments, long);
    *floating_sum += va_arg(arguments, double);
  }
  va_end(arguments);
}

long invoke_callback(long_callback callback, long input,
                     double offset, long scale)
{
  return callback(input, offset, scale);
}

static unsigned long abi_helper(unsigned long value)
  __attribute__((noinline));

static unsigned long abi_helper(unsigned long value)
{
  return value * 3UL + 1UL;
}

unsigned long abi_stress(unsigned long a1, unsigned long a2,
                         unsigned long a3, unsigned long a4,
                         unsigned long a5, unsigned long a6,
                         unsigned long a7, unsigned long a8,
                         unsigned long a9, unsigned long a10)
{
  unsigned long v1 = a1 + 11UL;
  unsigned long v2 = a2 + 22UL;
  unsigned long v3 = a3 + 33UL;
  unsigned long v4 = a4 + 44UL;
  unsigned long v5 = a5 + 55UL;
  unsigned long v6 = a6 + 66UL;
  unsigned long v7 = a7 + 77UL;
  unsigned long v8 = a8 + 88UL;
  unsigned long v9 = a9 + 99UL;
  unsigned long v10 = a10 + 110UL;
  unsigned long odd = abi_helper(v1 + v3 + v5 + v7 + v9);
  return odd + v2 + v4 + v6 + v8 + v10;
}
EOF

cat > "$work/consumer.c" <<'EOF'
#include "abi.h"
#include <stdio.h>
#include <string.h>

static long callback_impl(long input, double offset, long scale)
{
  return input * scale + (long) offset;
}

static int test_fixed(void)
{
  double fixed = fixed_mix(1, 0.5, 2, 1.0, 3, 1.5, 4, 2.0,
                           5, 2.5, 6, 3.0, 7, 3.5, 8, 4.0, 4.5, 5.0);
  printf("fixed %.1f\n", fixed);
  return fixed == 589.0 ? 0 : 1;
}

static int test_struct_small(void)
{
  struct small_value small = mix_small((struct small_value) { 10, 3.5 },
                                        (struct small_value) { -4, 1.25 }, 7);
  printf("small %ld %.2f\n", small.integer, small.fraction);
  return small.integer == 13 && small.fraction == 2.75 ? 0 : 1;
}

static int test_struct_large(void)
{
  struct large_value large = rotate_large(
      (struct large_value) { { 1, 2, 3, 4, 5 }, 0.5 }, 10);
  long large_sum = 0;
  int index;
  for (index = 0; index < 5; ++index) large_sum += large.values[index];
  printf("large %ld %.2f\n", large_sum, large.tail);
  return large.values[0] == 15 && large.values[1] == -9
      && large.values[2] == -8 && large.values[3] == -7
      && large.values[4] == -6 && large_sum == -15 && large.tail == 0.75
      ? 0 : 1;
}

static int test_varargs(void)
{
  long integer_sum;
  double floating_sum;
  mix_varargs(10, &integer_sum, &floating_sum,
              1L, 0.5, 2L, 1.0, 3L, 1.5, 4L, 2.0, 5L, 2.5,
              6L, 3.0, 7L, 3.5, 8L, 4.0, 9L, 4.5, 10L, 5.0);
  printf("varargs %ld %.1f\n", integer_sum, floating_sum);
  return integer_sum == 55 && floating_sum == 27.5 ? 0 : 1;
}

static int test_callback(void)
{
  long callback = invoke_callback(callback_impl, 6, 2.0, 4);
  printf("callback %ld\n", callback);
  return callback == 26 ? 0 : 1;
}

static int test_callee_saved(void)
{
  int callee_saved = check_callee_saved();
  printf("callee-saved %d\n", callee_saved);
  return callee_saved == 1 ? 0 : 1;
}

int main(int argc, char **argv)
{
  if (argc != 2) return 2;
  if (strcmp(argv[1], "fixed") == 0) return test_fixed();
  if (strcmp(argv[1], "struct-small") == 0) return test_struct_small();
  if (strcmp(argv[1], "struct-large") == 0) return test_struct_large();
  if (strcmp(argv[1], "varargs") == 0) return test_varargs();
  if (strcmp(argv[1], "callback") == 0) return test_callback();
  if (strcmp(argv[1], "callee-saved") == 0) return test_callee_saved();
  return 2;
}
EOF

cat > "$work/callee-saved.S" <<'EOF'
	.text
	.globl check_callee_saved
	.type check_callee_saved, @function
check_callee_saved:
	pushq %rbx
	pushq %r12
	pushq %r13
	pushq %r14
	pushq %r15
	movabsq $0x1122334455667788, %rbx
	movabsq $0x2233445566778899, %r12
	movabsq $0x33445566778899aa, %r13
	movabsq $0x445566778899aabb, %r14
	movabsq $0x5566778899aabbcc, %r15
	pushq $10
	pushq $9
	pushq $8
	pushq $7
	movl $1, %edi
	movl $2, %esi
	movl $3, %edx
	movl $4, %ecx
	movl $5, %r8d
	movl $6, %r9d
	call abi_stress
	addq $32, %rsp
	cmpq $1261, %rax
	jne .Lfailure
	movabsq $0x1122334455667788, %r10
	cmpq %r10, %rbx
	jne .Lfailure
	movabsq $0x2233445566778899, %r10
	cmpq %r10, %r12
	jne .Lfailure
	movabsq $0x33445566778899aa, %r10
	cmpq %r10, %r13
	jne .Lfailure
	movabsq $0x445566778899aabb, %r10
	cmpq %r10, %r14
	jne .Lfailure
	movabsq $0x5566778899aabbcc, %r10
	cmpq %r10, %r15
	jne .Lfailure
	movl $1, %eax
	jmp .Ldone
.Lfailure:
	xorl %eax, %eax
.Ldone:
	popq %r15
	popq %r14
	popq %r13
	popq %r12
	popq %rbx
	ret
	.size check_callee_saved, .-check_callee_saved
	.section .note.GNU-stack,"",@progbits
EOF

cat > "$work/expected-fixed.stdout" <<'EOF'
fixed 589.0
EOF
cat > "$work/expected-struct-small.stdout" <<'EOF'
small 13 2.75
EOF
cat > "$work/expected-struct-large.stdout" <<'EOF'
large -15 0.75
EOF
cat > "$work/expected-varargs.stdout" <<'EOF'
varargs 55 27.5
EOF
cat > "$work/expected-callback.stdout" <<'EOF'
callback 26
EOF
cat > "$work/expected-callee-saved.stdout" <<'EOF'
callee-saved 1
EOF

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

run_step() {
  local label="$1" limit="$2" run_dir="$3"
  shift 3
  run_timed "$limit" "$run_dir" "$work/$label.stdout" "$work/$label.stderr" \
    "$work/$label.status" "$@"
  [ "$timed_out" -eq 0 ] || fail "$label timed out after ${limit}s (artifacts: $work)"
  [ "$timed_status" = 0 ] || fail "$label failed with status $timed_status (artifacts: $work)"
}

cc_path="$(command -v "$cc")"
sha256sum "$cc_path" "$ccomp" "$lcc" > "$work/compiler-hashes-before.txt"
stat -c '%n %s %Y %i' "$cc_path" "$ccomp" "$lcc" > "$work/compiler-stat-before.txt"
printf 'ARCH=%s\nMODEL=%s\n' "$arch" "$model" > "$work/target.txt"
cat > "$work/suitability.txt" <<'EOF'
All generated calls have matching declarations and definitions, use initialized
objects, stay within scalar conversion ranges, and use exact variadic types.
The GCC/GCC and CompCert/CompCert directions establish the expected behavior of
the same source cases.  Mixed GCC aggregate probes are diagnostic rather than
gates: CompCert -fstruct-passing deliberately uses its private by-reference
aggregate convention, not the platform GCC aggregate ABI.  Scalar fixed calls,
varargs, scalar callbacks, and callee-saved registers remain required gates in
every mixed direction.  LCC/CompCert aggregate directions are required gates
for compatibility with that private convention.
EOF

run_step checker-compile "$compile_timeout" "$work" \
  "$cc" -c callee-saved.S -o callee-saved.o

directions=(
  gcc-caller-gcc-provider
  ccomp-caller-ccomp-provider
  gcc-caller-lcc-provider
  lcc-caller-gcc-provider
  gcc-caller-ccomp-provider
  ccomp-caller-gcc-provider
  lcc-caller-ccomp-provider
  ccomp-caller-lcc-provider
)
features=(fixed struct-small struct-large varargs callback callee-saved)
printf 'direction\tfeature\tgate\tresult\tstatus\tstdout\n' > "$work/summary.tsv"
passed=0
failed=0
diagnostic_failures=0
for direction in "${directions[@]}"; do
  direction_dir="$work/$direction"
  mkdir -p "$direction_dir"
  cp "$work/abi.h" "$work/provider.c" "$work/consumer.c" \
    "$work/callee-saved.o" "$direction_dir/"

  case "$direction" in
    gcc-caller-gcc-provider)
      caller=gcc; provider=gcc
      ;;
    ccomp-caller-ccomp-provider)
      caller=ccomp; provider=ccomp
      ;;
    gcc-caller-lcc-provider)
      caller=gcc; provider=lcc
      ;;
    lcc-caller-gcc-provider)
      caller=lcc; provider=gcc
      ;;
    gcc-caller-ccomp-provider)
      caller=gcc; provider=ccomp
      ;;
    ccomp-caller-gcc-provider)
      caller=ccomp; provider=gcc
      ;;
    lcc-caller-ccomp-provider)
      caller=lcc; provider=ccomp
      ;;
    ccomp-caller-lcc-provider)
      caller=ccomp; provider=lcc
      ;;
  esac

  case "$provider" in
    gcc)
      run_step "$direction.provider-compile" "$compile_timeout" "$direction_dir" \
        "$cc" -std=c11 -O2 -Wall -Wextra -Werror -c provider.c -o provider.o
      ;;
    ccomp)
      run_step "$direction.provider-compile" "$compile_timeout" "$direction_dir" \
        "$ccomp" -fstruct-passing -c provider.c -o provider.o
      ;;
    lcc)
      run_step "$direction.provider-compile" "$compile_timeout" "$direction_dir" \
        "$lcc" -fstruct-passing -c provider.c -o provider.o
      ;;
  esac

  case "$caller" in
    gcc)
      run_step "$direction.consumer-compile" "$compile_timeout" "$direction_dir" \
        "$cc" -std=c11 -O2 -Wall -Wextra -Werror -c consumer.c -o consumer.o
      ;;
    ccomp)
      run_step "$direction.consumer-compile" "$compile_timeout" "$direction_dir" \
        "$ccomp" -fstruct-passing -c consumer.c -o consumer.o
      ;;
    lcc)
      run_step "$direction.consumer-compile" "$compile_timeout" "$direction_dir" \
        "$lcc" -fstruct-passing -c consumer.c -o consumer.o
      ;;
  esac

  run_step "$direction.link" "$compile_timeout" "$direction_dir" \
    "$cc" provider.o consumer.o callee-saved.o -o abi-smoke.exe \
    "-L$runtime" -lcompcert

  for feature in "${features[@]}"; do
    : > "$direction_dir/$feature.stdout"
    : > "$direction_dir/$feature.stderr"
    printf 'not-run\n' > "$direction_dir/$feature.status"
    run_timed "$runtime_timeout" "$direction_dir" \
      "$direction_dir/$feature.stdout" "$direction_dir/$feature.stderr" \
      "$direction_dir/$feature.status" ./abi-smoke.exe "$feature"
    feature_status="$timed_status"
    gate="required"
    if [[ "$feature" == struct-* ]] && [ "$caller" != "$provider" ] &&
       { [ "$caller" = gcc ] || [ "$provider" = gcc ]; }; then
      gate="upstream-diagnostic"
    fi

    if [ "$timed_out" -eq 1 ]; then
      result="TIMEOUT"
      stdout_result="not-compared"
    elif [ "$feature_status" != 0 ]; then
      result="STATUS-$feature_status"
      stdout_result="not-compared"
    elif cmp -s "$work/expected-$feature.stdout" "$direction_dir/$feature.stdout"; then
      result="PASS"
      stdout_result="match"
    else
      result="STDOUT-DIFF"
      stdout_result="diff"
      diff -a -u "$work/expected-$feature.stdout" "$direction_dir/$feature.stdout" \
        > "$direction_dir/$feature.diff" || true
    fi

    if [ "$result" = PASS ]; then
      passed=$((passed + 1))
    elif [ "$timed_out" -eq 1 ]; then
      failed=$((failed + 1))
    elif [ "$gate" = upstream-diagnostic ]; then
      diagnostic_failures=$((diagnostic_failures + 1))
    else
      failed=$((failed + 1))
    fi
    printf '%-30s %-14s %-19s %s\n' "$direction" "$feature" "$gate" "$result"
    printf '%s\t%s\t%s\t%s\t%s\t%s\n' \
      "$direction" "$feature" "$gate" "$result" "$feature_status" "$stdout_result" \
      >> "$work/summary.tsv"
  done
done

sha256sum "$cc_path" "$ccomp" "$lcc" > "$work/compiler-hashes-after.txt"
stat -c '%n %s %Y %i' "$cc_path" "$ccomp" "$lcc" > "$work/compiler-stat-after.txt"
cmp -s "$work/compiler-hashes-before.txt" "$work/compiler-hashes-after.txt" &&
  cmp -s "$work/compiler-stat-before.txt" "$work/compiler-stat-after.txt" ||
  fail "compiler binaries changed during the run (artifacts: $work)"

printf 'ABI smoke: %d passed, %d required failures, %d upstream diagnostic failures; artifacts preserved at %s\n' \
  "$passed" "$failed" "$diagnostic_failures" "$work"
[ "$failed" -eq 0 ]
