#!/usr/bin/env bash
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
gcc_bin="$(command -v gcc || true)"
ccomp="${CCOMP:-$root/../ccomp}"
lcc="${LCC:-$root/.lake/build/bin/lcc}"
expected_lcc_sha256="${EXPECTED_LCC_SHA256:-}"
lcc_hash_manifest="${LCC_HASH_MANIFEST:-}"
config="${COMPCERT_CONFIG:-$root/../compcert.ini}"
runtime="${COMPCERT_RUNTIME:-$root/../runtime}"
artifact_root="${ARTIFACT_ROOT:-${TMPDIR:-/tmp}}"
compile_timeout="${GENERATED_C_COMPILE_TIMEOUT:-180s}"
runtime_timeout="${GENERATED_C_RUNTIME_TIMEOUT:-20s}"
kill_after="${GENERATED_C_KILL_AFTER:-5s}"
seed="${GENERATED_C_SEED:-0x134056c0decafe}"
function_count=48

fail() {
  printf 'generated C smoke failure: %s\nartifacts: %s\n' "$*" "$work" >&2
  exit 1
}

for command_name in python3 timeout sha256sum cmp diff find sort xargs awk stat mktemp readlink; do
  command -v "$command_name" >/dev/null 2>&1 || {
    printf 'generated C smoke requires %s\n' "$command_name" >&2
    exit 1
  }
done
[ -n "$gcc_bin" ] && [ -x "$gcc_bin" ] || {
  printf '%s\n' 'generated C smoke requires GCC' >&2
  exit 1
}
[ -x "$ccomp" ] || { printf 'no ccomp at %s\n' "$ccomp" >&2; exit 1; }
[ -x "$lcc" ] || { printf 'no LCC compiler at %s\n' "$lcc" >&2; exit 1; }
if [ -n "$lcc_hash_manifest" ] && [ ! -r "$lcc_hash_manifest" ]; then
  printf 'no LCC hash manifest at %s\n' "$lcc_hash_manifest" >&2
  exit 1
fi
[ -r "$config" ] || { printf 'no CompCert configuration at %s\n' "$config" >&2; exit 1; }
[ -d "$runtime" ] || { printf 'no CompCert runtime directory at %s\n' "$runtime" >&2; exit 1; }

timeout --kill-after="$kill_after" "$compile_timeout" true >/dev/null 2>&1 || {
  printf 'invalid compile timeout: %s\n' "$compile_timeout" >&2
  exit 1
}
timeout --kill-after="$kill_after" "$runtime_timeout" true >/dev/null 2>&1 || {
  printf 'invalid runtime timeout: %s\n' "$runtime_timeout" >&2
  exit 1
}

mkdir -p "$artifact_root"
work="$(mktemp -d "$artifact_root/generated-c-smoke.XXXXXX")"
source_one="$work/source-one"
source_two="$work/source-two"
mkdir -p "$source_one" "$source_two"
cp "$root/tests/generated-c-smoke.sh" "$work/harness.sh"
sha256sum "$work/harness.sh" > "$work/harness.sha256"

lcc_resolved="$(readlink -f "$lcc")"
manifest_lcc_sha256=""
if [ -n "$lcc_hash_manifest" ]; then
  manifest_lcc_sha256="$(awk -v requested="$lcc" -v resolved="$lcc_resolved" '
    {
      path = $2
      sub(/^\*/, "", path)
      if (path == requested || path == resolved) {
        print $1
        exit
      }
    }
  ' "$lcc_hash_manifest")"
  if [ -z "$manifest_lcc_sha256" ]; then
    manifest_entry_count="$(awk 'NF >= 2 { count++ } END { print count + 0 }' \
      "$lcc_hash_manifest")"
    if [ "$manifest_entry_count" -eq 1 ]; then
      manifest_lcc_sha256="$(awk 'NF >= 2 { print $1; exit }' "$lcc_hash_manifest")"
    fi
  fi
  [ -n "$manifest_lcc_sha256" ] ||
    fail "LCC path is absent from $lcc_hash_manifest"
fi
if [ -n "$expected_lcc_sha256" ] && [ -n "$manifest_lcc_sha256" ] &&
    [ "${expected_lcc_sha256,,}" != "${manifest_lcc_sha256,,}" ]; then
  fail "EXPECTED_LCC_SHA256 disagrees with LCC_HASH_MANIFEST"
fi
if [ -z "$expected_lcc_sha256" ]; then
  expected_lcc_sha256="$manifest_lcc_sha256"
fi
if [ -n "$expected_lcc_sha256" ]; then
  case "$expected_lcc_sha256" in
    *[!0-9a-fA-F]*|'') fail "expected LCC SHA-256 is not hexadecimal" ;;
  esac
  [ "${#expected_lcc_sha256}" -eq 64 ] ||
    fail "expected LCC SHA-256 does not contain 64 hexadecimal digits"
fi
actual_lcc_sha256="$(sha256sum "$lcc" | awk '{print $1}')"
if [ -n "$expected_lcc_sha256" ] &&
    [ "$actual_lcc_sha256" != "${expected_lcc_sha256,,}" ]; then
  fail "requested LCC compiler does not match its expected SHA-256"
fi

cat > "$work/generate.py" <<'PY'
import pathlib
import sys

MASK32 = (1 << 32) - 1
MASK64 = (1 << 64) - 1
LCG_MULTIPLIER = 6364136223846793005
LCG_INCREMENT = 1442695040888963407
FNV_PRIME = 1099511628211


def u32(value):
    return value & MASK32


def u64(value):
    return value & MASK64


class Lcg:
    def __init__(self, seed):
        self.state = seed & MASK64

    def next64(self):
        self.state = u64(self.state * LCG_MULTIPLIER + LCG_INCREMENT)
        return self.state

    def next32(self):
        return self.next64() >> 32


def evaluate(category, constants, x, y, pair):
    c1, c2, c64, shift32, shift64, divisor, mask = constants
    left, right, pair_wide = pair
    if category == 0:
        value = u32(x + c1)
        value = u32(value * c2)
        value = u32(value ^ (value >> shift32))
        value = u32(value + y % divisor)
        value = u32(value - right)
        return u64(value + (y & c64))
    if category == 1:
        value = u64(y + c64)
        value = u64(value ^ u64(value << shift64))
        value = u64(value + u64(x << shift32))
        value //= divisor
        value = u64(value + y % divisor)
        value = u64(value ^ pair_wide)
        return value
    if category == 2:
        value = u32(x + c1) ^ (u32(x * c2) >> shift32)
        mixed = (value & mask) | (left ^ right)
        factor = divisor | 1
        return u64(u64(u32(value + mixed) * factor) + (y >> shift64))
    if category == 3:
        guarded_divisor = x & 15
        quotient_test = int(guarded_divisor != 0 and x // guarded_divisor > (c1 & 31))
        remainder_test = int(guarded_divisor == 0 or x % guarded_divisor <= (c2 & 7))
        chosen = u64(y + c64) if quotient_test else u64(y ^ c64)
        chosen = u64(chosen + (pair_wide if remainder_test else left))
        return chosen
    if category == 4:
        values = [x, c1, left, right, u32(y)]
        index = (x ^ c2) % 5
        local_left = values[(index + 1) % 5]
        local_right = values[(index + 3) % 5]
        local_wide = u64(y + c64)
        values[index] = u32(values[index] + local_left)
        other = (index + 2) % 5
        values[other] = u32(values[other] ^ local_right)
        return u64(local_wide + values[index] + u64(values[other] << shift32))
    accumulator = u32(x ^ c1)
    wide = u64(y + c64)
    for iteration in range(8):
        term = u32(u32(left + iteration) * c2)
        accumulator = u32(accumulator + term)
        accumulator = u32(accumulator ^ (accumulator >> (iteration % 5 + 1)))
        accumulator = u32(accumulator * 33)
        wide = u64(wide + accumulator)
        wide = u64(wide ^ (wide >> (iteration % 13 + 1)))
    return u64(wide ^ accumulator ^ pair_wide)


def function_body(index, constants):
    c1, c2, c64, shift32, shift64, divisor, mask = constants
    category = index % 6
    prefix = [
        f"u64 generated_{index:02d}(u32 x, u64 y, const struct GeneratedPair *p)",
        "{",
    ]
    if category == 0:
        lines = [
            f"  u32 value = x + 0x{c1:08x}U;",
            f"  value *= 0x{c2:08x}U;",
            f"  value ^= value >> {shift32}U;",
            f"  value += (u32)(y % {divisor}ULL);",
            "  value -= p->right;",
            f"  return (u64)value + (y & 0x{c64:016x}ULL);",
        ]
    elif category == 1:
        lines = [
            f"  u64 value = y + 0x{c64:016x}ULL;",
            f"  value ^= value << {shift64}U;",
            f"  value += (u64)x << {shift32}U;",
            f"  value /= {divisor}ULL;",
            f"  value += y % {divisor}ULL;",
            "  value ^= p->wide;",
            "  return value;",
        ]
    elif category == 2:
        lines = [
            f"  u32 value = x + 0x{c1:08x}U ^ x * 0x{c2:08x}U >> {shift32}U;",
            f"  u32 mixed = value & 0x{mask:08x}U | p->left ^ p->right;",
            f"  return (u64)(value + mixed) * {divisor | 1}ULL + (y >> {shift64}U);",
        ]
    elif category == 3:
        lines = [
            "  u32 divisor = x & 15U;",
            f"  u32 quotient_test = divisor != 0U && x / divisor > {c1 & 31}U;",
            f"  u32 remainder_test = divisor == 0U || x % divisor <= {c2 & 7}U;",
            f"  u64 chosen = quotient_test ? y + 0x{c64:016x}ULL : y ^ 0x{c64:016x}ULL;",
            "  chosen += remainder_test ? p->wide : (u64)p->left;",
            "  return chosen;",
        ]
    elif category == 4:
        lines = [
            f"  u32 values[5] = {{ x, 0x{c1:08x}U, p->left, p->right, (u32)y }};",
            f"  u32 index = (x ^ 0x{c2:08x}U) % 5U;",
            "  struct GeneratedPair local = { values[(index + 1U) % 5U],",
            f"      values[(index + 3U) % 5U], y + 0x{c64:016x}ULL }};",
            "  values[index] += local.left;",
            "  values[(index + 2U) % 5U] ^= local.right;",
            f"  return local.wide + values[index] + ((u64)values[(index + 2U) % 5U] << {shift32}U);",
        ]
    else:
        lines = [
            f"  u32 accumulator = x ^ 0x{c1:08x}U;",
            f"  u64 wide = y + 0x{c64:016x}ULL;",
            "  u32 iteration;",
            "  for (iteration = 0U; iteration < 8U; iteration++) {",
            f"    accumulator += (p->left + iteration) * 0x{c2:08x}U;",
            "    accumulator ^= accumulator >> (iteration % 5U + 1U);",
            "    accumulator *= 33U;",
            "    wide += accumulator;",
            "    wide ^= wide >> (iteration % 13U + 1U);",
            "  }",
            "  return wide ^ (u64)accumulator ^ p->wide;",
        ]
    return "\n".join(prefix + lines + ["}", ""])


def main():
    destination = pathlib.Path(sys.argv[1])
    seed = int(sys.argv[2], 0)
    function_count = int(sys.argv[3])
    if function_count < 30 or function_count > 60 or function_count % 6 != 0:
        raise SystemExit("function count must be a multiple of six between 30 and 60")
    destination.mkdir(parents=True, exist_ok=True)
    generator = Lcg(seed)
    constants = []
    inputs = []
    for _ in range(function_count):
        c1 = generator.next32()
        c2 = generator.next32() | 1
        c64 = generator.next64()
        shift32 = generator.next32() % 31 + 1
        shift64 = generator.next32() % 63 + 1
        divisor = generator.next32() % 251 + 1
        mask = generator.next32()
        constants.append((c1, c2, c64, shift32, shift64, divisor, mask))
        x = generator.next32()
        y = generator.next64()
        pair = (generator.next32(), generator.next32(), generator.next64())
        inputs.append((x, y, pair))

    header_lines = [
        "#ifndef GENERATED_C_SMOKE_H",
        "#define GENERATED_C_SMOKE_H",
        "typedef unsigned int u32;",
        "typedef unsigned long long u64;",
        "struct GeneratedPair { u32 left; u32 right; u64 wide; };",
    ]
    for index in range(function_count):
        header_lines.append(
            f"u64 generated_{index:02d}(u32, u64, const struct GeneratedPair *);")
    header_lines.extend(["#endif", ""])
    (destination / "generated.h").write_text("\n".join(header_lines), encoding="ascii")

    operations = ['#include "generated.h"', ""]
    for index, item in enumerate(constants):
        operations.append(function_body(index, item))
    (destination / "ops.c").write_text("\n".join(operations), encoding="ascii")

    expected_values = []
    category_sums = [u64(seed ^ (0x9E3779B97F4A7C15 * (category + 1))) for category in range(6)]
    for index, (item, arguments) in enumerate(zip(constants, inputs)):
        value = evaluate(index % 6, item, arguments[0], arguments[1], arguments[2])
        expected_values.append(value)
        category = index % 6
        category_sums[category] = u64(category_sums[category] ^ value)
        category_sums[category] = u64(category_sums[category] * FNV_PRIME)
        category_sums[category] = u64(category_sums[category] + index + 1)
    total = u64(seed)
    for category, value in enumerate(category_sums):
        total = u64(total ^ u64(value + 0x100000001B3 * (category + 1)))
        total = u64(total * FNV_PRIME)

    main_lines = [
        '#include "generated.h"',
        "extern int printf(const char *, ...);",
        "",
        f"static const u32 generated_x[{function_count}] = {{",
    ]
    main_lines.extend(f"  0x{x:08x}U," for x, _, _ in inputs)
    main_lines.extend(["};", f"static const u64 generated_y[{function_count}] = {{"])
    main_lines.extend(f"  0x{y:016x}ULL," for _, y, _ in inputs)
    main_lines.extend(["};", f"static const struct GeneratedPair generated_pairs[{function_count}] = {{"])
    for _, _, (left, right, wide) in inputs:
        main_lines.append(f"  {{ 0x{left:08x}U, 0x{right:08x}U, 0x{wide:016x}ULL }},")
    main_lines.extend([
        "};",
        "",
        "int main(void)",
        "{",
        "  u64 value;",
    ])
    for category in range(6):
        initial = u64(seed ^ (0x9E3779B97F4A7C15 * (category + 1)))
        main_lines.append(f"  u64 sum{category} = 0x{initial:016x}ULL;")
    for index in range(function_count):
        category = index % 6
        main_lines.extend([
            f"  value = generated_{index:02d}(generated_x[{index}], generated_y[{index}], &generated_pairs[{index}]);",
            f"  sum{category} ^= value;",
            f"  sum{category} *= {FNV_PRIME}ULL;",
            f"  sum{category} += {index + 1}ULL;",
        ])
    main_lines.append(f"  u64 total = 0x{u64(seed):016x}ULL;")
    for category in range(6):
        main_lines.extend([
            f"  total ^= sum{category} + {0x100000001B3 * (category + 1)}ULL;",
            f"  total *= {FNV_PRIME}ULL;",
        ])
    main_lines.append(f'  printf("seed=0x%016llx functions={function_count}\\n", (u64)0x{u64(seed):016x}ULL);')
    for category in range(6):
        main_lines.append(f'  printf("category{category}=%016llx\\n", sum{category});')
    main_lines.extend([
        '  printf("total=%016llx\\n", total);',
        "  return (int)(total % 113ULL);",
        "}",
        "",
    ])
    (destination / "main.c").write_text("\n".join(main_lines), encoding="ascii")

    expected_lines = [f"seed=0x{u64(seed):016x} functions={function_count}"]
    expected_lines.extend(f"category{category}={value:016x}" for category, value in enumerate(category_sums))
    expected_lines.append(f"total={total:016x}")
    (destination / "expected.stdout").write_text("\n".join(expected_lines) + "\n", encoding="ascii")
    (destination / "expected.status").write_text(f"{total % 113}\n", encoding="ascii")
    (destination / "generation.txt").write_text(
        f"seed=0x{u64(seed):016x}\nfunction_count={function_count}\ntranslation_units=2\n",
        encoding="ascii")


if __name__ == "__main__":
    main()
PY

python3 "$work/generate.py" "$source_one" "$seed" "$function_count" ||
  fail "first source generation failed"
python3 "$work/generate.py" "$source_two" "$seed" "$function_count" ||
  fail "second source generation failed"
for generated in generated.h ops.c main.c expected.stdout expected.status generation.txt; do
  cmp -s "$source_one/$generated" "$source_two/$generated" ||
    fail "generator is not deterministic for $generated"
done

gcc_path="$(readlink -f "$gcc_bin")"
compiler_paths=("$gcc_path" "$ccomp" "$lcc")
sha256sum "${compiler_paths[@]}" > "$work/compiler-hashes-before.txt"
stat -Lc '%n %s %Y %i' "${compiler_paths[@]}" > "$work/compiler-stat-before.txt"
for compiler_path in "${compiler_paths[@]}"; do
  readlink -f "$compiler_path"
done > "$work/compiler-resolved-before.txt"
sha256sum "$config" > "$work/config.sha256"
sha256sum "$work/generate.py" "$source_one"/* > "$work/source-inputs.sha256"

{
  printf 'seed=%s\n' "$seed"
  printf 'function_count=%s\n' "$function_count"
  printf 'translation_units=2\n'
  printf 'gcc=%s\n' "$gcc_path"
  printf 'ccomp=%s\n' "$ccomp"
  printf 'lcc_requested=%s\n' "$lcc"
  printf 'lcc_resolved=%s\n' "$lcc_resolved"
  printf 'lcc_sha256=%s\n' "$actual_lcc_sha256"
  printf 'expected_lcc_sha256=%s\n' "$expected_lcc_sha256"
  printf 'lcc_hash_manifest=%s\n' "$lcc_hash_manifest"
  printf 'config=%s\n' "$config"
  printf 'runtime=%s\n' "$runtime"
  printf 'compile_timeout=%s\n' "$compile_timeout"
  printf 'runtime_timeout=%s\n' "$runtime_timeout"
  printf 'kill_after=%s\n' "$kill_after"
} > "$work/manifest.txt"
: > "$work/commands.log"

timed_status=0
timed_out=0
run_timed() {
  local label="$1" limit="$2" run_dir="$3"
  shift 3
  local stdout_file="$work/$label.stdout"
  local stderr_file="$work/$label.stderr"
  local status_file="$work/$label.status"
  local wrapper_status=0

  {
    printf '%s\t' "$label"
    printf '%q ' "$@"
    printf '\n'
  } >> "$work/commands.log"
  set +e
  timeout --kill-after="$kill_after" "$limit" bash -c '
    run_dir=$1
    shift
    cd "$run_dir" || exit 125
    exec "$@"
  ' bash "$run_dir" "$@" >"$stdout_file" 2>"$stderr_file"
  wrapper_status=$?
  set -e
  printf '%s\n' "$wrapper_status" > "$status_file"
  timed_status="$wrapper_status"
  timed_out=0
  case "$wrapper_status" in
    124|137) timed_out=1 ;;
    125|126|127) fail "timeout could not execute $label (status $wrapper_status)" ;;
  esac
}

run_required() {
  local label="$1" limit="$2" run_dir="$3"
  shift 3
  run_timed "$label" "$limit" "$run_dir" "$@"
  [ "$timed_out" -eq 0 ] || fail "$label timed out after $limit"
  [ "$timed_status" -eq 0 ] || fail "$label failed with status $timed_status"
}

printf 'compiler\tops_compile\tmain_compile\tlink\trun\tstdout_sha256\n' > "$work/receipt.tsv"
for compiler_name in gcc ccomp lcc; do
  compiler_dir="$work/$compiler_name"
  mkdir -p "$compiler_dir"
  cp "$source_one/generated.h" "$source_one/ops.c" "$source_one/main.c" "$compiler_dir/"
  case "$compiler_name" in
    gcc)
      compiler="$gcc_path"
      command_prefix=()
      link_extra=()
      warning_flags=(-Wall -Wextra -Werror -Wno-parentheses)
      ;;
    ccomp)
      compiler="$ccomp"
      command_prefix=(env "COMPCERT_CONFIG=$config")
      link_extra=("-L$runtime")
      warning_flags=()
      ;;
    lcc)
      compiler="$lcc"
      command_prefix=(env "COMPCERT_CONFIG=$config")
      link_extra=("-L$runtime")
      warning_flags=()
      ;;
  esac

  run_required "$compiler_name.ops-compile" "$compile_timeout" "$compiler_dir" \
    "${command_prefix[@]}" "$compiler" -std=c11 -O2 "${warning_flags[@]}" \
    -c ops.c -o ops.o
  ops_status="$timed_status"
  run_required "$compiler_name.main-compile" "$compile_timeout" "$compiler_dir" \
    "${command_prefix[@]}" "$compiler" -std=c11 -O2 "${warning_flags[@]}" \
    -c main.c -o main.o
  main_status="$timed_status"
  run_required "$compiler_name.link" "$compile_timeout" "$compiler_dir" \
    "${command_prefix[@]}" "$compiler" ops.o main.o -o generated.exe "${link_extra[@]}"
  link_status="$timed_status"

  run_timed "$compiler_name.run" "$runtime_timeout" "$compiler_dir" ./generated.exe
  [ "$timed_out" -eq 0 ] || fail "$compiler_name runtime timed out after $runtime_timeout"
  run_status="$timed_status"
  expected_status="$(cat "$source_one/expected.status")"
  [ "$run_status" -eq "$expected_status" ] ||
    fail "$compiler_name exit status $run_status, expected $expected_status"
  if ! cmp -s "$source_one/expected.stdout" "$work/$compiler_name.run.stdout"; then
    diff -a -u "$source_one/expected.stdout" "$work/$compiler_name.run.stdout" \
      > "$work/$compiler_name.run.diff" || true
    fail "$compiler_name stdout differs from the reference model"
  fi
  [ ! -s "$work/$compiler_name.run.stderr" ] ||
    fail "$compiler_name emitted runtime stderr"
  stdout_hash="$(sha256sum "$work/$compiler_name.run.stdout" | awk '{print $1}')"
  printf '%s\t%s\t%s\t%s\t%s\t%s\n' "$compiler_name" "$ops_status" \
    "$main_status" "$link_status" "$run_status" "$stdout_hash" >> "$work/receipt.tsv"
done

cmp -s "$work/gcc.run.stdout" "$work/ccomp.run.stdout" || fail "GCC/ccomp stdout mismatch"
cmp -s "$work/gcc.run.stdout" "$work/lcc.run.stdout" || fail "GCC/LCC stdout mismatch"
cmp -s "$work/gcc.run.status" "$work/ccomp.run.status" || fail "GCC/ccomp status mismatch"
cmp -s "$work/gcc.run.status" "$work/lcc.run.status" || fail "GCC/LCC status mismatch"

sha256sum "${compiler_paths[@]}" > "$work/compiler-hashes-after.txt"
stat -Lc '%n %s %Y %i' "${compiler_paths[@]}" > "$work/compiler-stat-after.txt"
for compiler_path in "${compiler_paths[@]}"; do
  readlink -f "$compiler_path"
done > "$work/compiler-resolved-after.txt"
cmp -s "$work/compiler-hashes-before.txt" "$work/compiler-hashes-after.txt" ||
  fail "compiler binary content changed during the run"
cmp -s "$work/compiler-stat-before.txt" "$work/compiler-stat-after.txt" ||
  fail "compiler binary identity changed during the run"
cmp -s "$work/compiler-resolved-before.txt" "$work/compiler-resolved-after.txt" ||
  fail "compiler path resolution changed during the run"

find "$work" -type f ! -name artifact-sha256.txt -print0 | sort -z | \
  xargs -0 sha256sum > "$work/artifact-sha256.txt"
cat "$work/receipt.tsv"
printf 'generated C smoke passed; seed=%s functions=%s artifacts=%s\n' \
  "$seed" "$function_count" "$work"
