#!/usr/bin/env bash
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
lcc_requested="${LCC:-$root/.lake/build/bin/lcc}"
ccomp_requested="${CCOMP:-$root/../ccomp}"
runtime_requested="${RUNTIME:-$root/../runtime}"
config_requested="${COMPCERT_CONFIG:-$root/../compcert.ini}"
artifact_root="${ARTIFACT_ROOT:-${TMPDIR:-/tmp}}"
work=""

fail() {
  printf 'parser scaling failure: %s\nartifacts: %s\n' "$*" "${work:-not created}" >&2
  exit 1
}

for command_name in python3 timeout sha256sum stat readlink cmp find sort xargs; do
  command -v "$command_name" >/dev/null 2>&1 || fail "missing command: $command_name"
done
[ -x "$lcc_requested" ] || fail "LCC is not executable: $lcc_requested"
[ -x "$ccomp_requested" ] || fail "ccomp is not executable: $ccomp_requested"
[ -d "$runtime_requested" ] || fail "runtime directory is missing: $runtime_requested"
[ -r "$config_requested" ] || fail "configuration is missing: $config_requested"
lcc="$(readlink -f "$lcc_requested")"
ccomp="$(readlink -f "$ccomp_requested")"
runtime="$(readlink -f "$runtime_requested")"
config="$(readlink -f "$config_requested")"
mkdir -p "$artifact_root"
artifact_root="$(readlink -f "$artifact_root")"
case "$artifact_root/" in
  "$root/"*) fail "ARTIFACT_ROOT/TMPDIR must be outside the repository" ;;
esac
work="$(mktemp -d "$artifact_root/lcc-parser-scaling.XXXXXX")"
printf 'parser scaling artifacts: %s\n' "$work"
cp "$root/tests/parser-scaling.sh" "$work/harness.sh"
compiler_paths=("$lcc_requested" "$ccomp_requested" "$lcc" "$ccomp")

snapshot_compilers() {
  local phase="$1" compiler_path
  sha256sum "${compiler_paths[@]}" > "$work/compiler-hashes-$phase.txt"
  stat -Lc '%n %s %y %z %i %d' "${compiler_paths[@]}" > "$work/compiler-stat-$phase.txt"
  for compiler_path in "${compiler_paths[@]}"; do
    readlink -f "$compiler_path"
  done > "$work/compiler-resolved-$phase.txt"
}

finish() {
  local status="$?" receipt
  trap - EXIT
  set +e
  snapshot_compilers after
  if [ "$?" -ne 0 ]; then
    printf '%s\n' 'compiler provenance snapshot failed' >&2
    status=1
  fi
  for receipt in hashes stat resolved; do
    if ! cmp -s "$work/compiler-$receipt-before.txt" "$work/compiler-$receipt-after.txt"; then
      printf 'compiler %s changed during the run\n' "$receipt" >&2
      status=1
    fi
  done
  printf '%s\n' "$status" > "$work/harness.status"
  find "$work" -type f ! -name artifact-sha256.txt -print0 | sort -z | \
    xargs -0 sha256sum > "$work/artifact-sha256.txt"
  if [ "$?" -ne 0 ]; then status=1; fi
  if [ -r "$work/receipt.tsv" ]; then cat "$work/receipt.tsv"; fi
  printf 'parser scaling exit=%s; artifacts=%s\n' "$status" "$work"
  exit "$status"
}

snapshot_compilers before
trap finish EXIT
sha256sum "$config" "$runtime/libcompcert.a" > "$work/external-inputs.sha256"
{
  printf 'lcc_requested=%s\nlcc_resolved=%s\n' "$lcc_requested" "$lcc"
  printf 'ccomp_requested=%s\nccomp_resolved=%s\n' "$ccomp_requested" "$ccomp"
  printf 'runtime=%s\nconfig=%s\nTMPDIR=%s\n' "$runtime" "$config" "${TMPDIR:-/tmp}"
  printf 'valid_compile_seconds=30\nvalid_run_seconds=30\nmalformed_seconds=15\n'
  printf 'timeout_signal=KILL\n'
} > "$work/manifest.txt"

python3 - "$work" <<'PY'
import json
import pathlib
import re
import sys

destination = pathlib.Path(sys.argv[1])
function_count = 1000
seed = 0x1345CA1E
mask32 = (1 << 32) - 1
state = seed
lines = ['# 1 "parser-scaling-valid.c"']
token_count = 0
function_tokens = []


def emit(*tokens):
    global token_count
    lines.append(" ".join(tokens))
    token_count += len(tokens)


def constant():
    global state
    state = (state * 1664525 + 1013904223) & mask32
    return state


def literal(value):
    return f"0x{value:08x}U"


emit("typedef", "unsigned", "int", "u32", ";")
emit("_Static_assert", "(", "sizeof", "(", "u32", ")", "==", "4", ",", '"u32 width"', ")", ";")
emit("extern", "int", "printf", "(", "const", "char", "*", ",", "...", ")", ";")
emit("static", "volatile", "u32", "initial", "=", literal(seed), ";")
value = seed
checksum = 2166136261
for index in range(function_count):
    salt = constant()
    offset = constant()
    increment = constant()
    multiplier = constant() | 1
    divisor = constant() % 251 + 1
    select_shift = index % 32
    left_shift = index % 31 + 1
    right_shift = (index * 7) % 31 + 1
    function_start = token_count
    salt_name = f"salt_{index:04d}"
    emit("static", "const", "u32", salt_name, "=", literal(salt), ";")
    emit("static", "u32", f"mix_{index:04d}", "(", "u32", "value", ")", "{")
    emit("u32", "cells", "[", "2", "]", "=", "{", "value", "^", salt_name,
         ",", "value", "+", literal(offset), "}", ";")
    emit("cells", "[", "(", "value", ">>", f"{select_shift}U", ")", "&", "1U", "]",
         "+=", literal(increment), ";")
    emit("value", "=", "cells", "[", "0", "]", "^", "cells", "[", "1", "]", ";")
    emit("value", "*=", literal(multiplier), ";")
    emit("value", "=", "(", "value", "&", "1U", ")", "?", "(", "value", "<<",
         f"{left_shift}U", ")", ":", "(", "value", ">>", f"{right_shift}U", ")", ";")
    emit("return", "value", "+", "cells", "[", "0", "]", "/", f"{divisor}U",
         "+", "cells", "[", "1", "]", "%", f"{divisor}U", ";")
    emit("}")
    function_tokens.append(token_count - function_start)
    cells = [value ^ salt, (value + offset) & mask32]
    cell_index = (value >> select_shift) & 1
    cells[cell_index] = (cells[cell_index] + increment) & mask32
    value = ((cells[0] ^ cells[1]) * multiplier) & mask32
    value = ((value << left_shift) & mask32) if value & 1 else value >> right_shift
    value = (value + cells[0] // divisor + cells[1] % divisor) & mask32
    checksum = ((checksum ^ value) * 16777619) & mask32

emit("typedef", "u32", "(", "*", "step_fn", ")", "(", "u32", ")", ";")
emit("static", "step_fn", "const", "steps", "[", str(function_count), "]", "=", "{")
for index in range(function_count):
    emit(f"mix_{index:04d}", ",")
emit("}", ";")
emit("int", "main", "(", "void", ")", "{")
emit("u32", "index", ";")
emit("u32", "value", "=", "initial", ";")
emit("u32", "checksum", "=", "2166136261U", ";")
emit("for", "(", "index", "=", "0U", ";", "index", "<", f"{function_count}U", ";", "index", "++", ")", "{")
emit("value", "=", "steps", "[", "index", "]", "(", "value", ")", ";")
emit("checksum", "=", "(", "checksum", "^", "value", ")", "*", "16777619U", ";")
emit("}")
emit("printf", "(", '"parser-scaling count=%u value=%08x checksum=%08x\\n"', ",",
     f"{function_count}U", ",", "value", ",", "checksum", ")", ";")
emit("return", "(", "int", ")", "(", "checksum", "%", "113U", ")", ";")
emit("}")

source = "\n".join(lines) + "\n"
source_bytes = source.encode("ascii")
token_pattern = re.compile(r'"(?:[^"\\]|\\.)*"|[A-Za-z_][A-Za-z_0-9]*|[0-9][A-Za-z_0-9]*|>>|<<|\+=|\*=|\+\+|==|\.\.\.|[^\s]')
counted_tokens = len(token_pattern.findall("\n".join(lines[1:])))
assert counted_tokens == token_count
assert 100000 <= token_count <= 150000, token_count
assert len(source_bytes) < 1024 * 1024, len(source_bytes)
assert max(function_tokens) < 150
bad_line = "int parser_scaling_broken = ;"
bad_location = f"parser-scaling-near-eof.c:900001:{bad_line.index(';') + 1}"
malformed = source + '# 900001 "parser-scaling-near-eof.c"\n' + bad_line + "\n"
assert len(malformed.encode("ascii")) < 1024 * 1024
assert len(source_bytes) / len(malformed.encode("ascii")) > 0.999
(destination / "valid.i").write_bytes(source_bytes)
(destination / "malformed.i").write_text(malformed, encoding="ascii")
(destination / "expected.stdout").write_text(
    f"parser-scaling count={function_count} value={value:08x} checksum={checksum:08x}\n",
    encoding="ascii")
(destination / "expected.status").write_text(f"{checksum % 113}\n", encoding="ascii")
(destination / "expected-diagnostic.txt").write_text(
    f"{bad_location}: syntax error after '=' and before ';'.\n", encoding="ascii")
(destination / "fixture.json").write_text(json.dumps({
    "generator": "LCG32: state=(state*1664525+1013904223) mod 2^32",
    "seed": f"0x{seed:08x}",
    "function_count": function_count,
    "translation_units": 1,
    "valid_tokens_excluding_directive_and_eof": token_count,
    "valid_bytes": len(source_bytes),
    "malformed_tokens_excluding_directives_and_eof": token_count + len(token_pattern.findall(bad_line)),
    "malformed_bytes": len(malformed.encode("ascii")),
    "function_and_salt_tokens_max": max(function_tokens),
    "invalid_column": bad_line.index(';') + 1,
    "invalid_location": bad_location,
    "expected_exit": checksum % 113,
}, indent=2) + "\n", encoding="ascii")
print(f"fixture: {function_count} functions, {token_count} tokens, {len(source_bytes)} bytes")
PY

sha256sum "$work/valid.i" "$work/malformed.i" "$work/harness.sh" > "$work/source-inputs.sha256"
cat > "$work/run-timed.py" <<'PY'
import json
import os
import pathlib
import signal
import subprocess
import sys
import time

prefix = pathlib.Path(sys.argv[1])
limit = int(sys.argv[2])
command = sys.argv[3:]
started = time.monotonic()
with prefix.with_suffix(".stdout").open("wb") as output, prefix.with_suffix(".stderr").open("wb") as errors:
    result = subprocess.run(
        ["timeout", "--signal=KILL", f"{limit}s", *command], stdout=output, stderr=errors)
code = result.returncode
kind = "timeout" if code in (-signal.SIGKILL, 124, 137) else "exit"
if code < 0 and kind != "timeout":
    kind = "signal"
elapsed = time.monotonic() - started
metadata = {"kind": kind, "status": code, "seconds": round(elapsed, 3),
            "limit_seconds": limit, "command": command}
prefix.with_suffix(".json").write_text(json.dumps(metadata, indent=2) + "\n", encoding="utf-8")
prefix.with_suffix(".status").write_text(f"{code}\n", encoding="ascii")
print(f"{kind}\t{code}\t{elapsed:.3f}")
PY

printf 'compiler\tstage\tkind\tstatus\tseconds\tcheck\n' > "$work/receipt.tsv"
: > "$work/commands.log"
failures=0

run_step() {
  local label="$1" limit="$2"
  shift 2
  printf '%s ' "$label" >> "$work/commands.log"
  printf '%q ' "$@" >> "$work/commands.log"
  printf '\n' >> "$work/commands.log"
  step_metadata="$(python3 "$work/run-timed.py" "$work/$label" "$limit" "$@")"
  IFS=$'\t' read -r step_kind step_status step_seconds <<< "$step_metadata"
}

record_step() {
  local compiler_name="$1" stage="$2" check="$3"
  printf '%s\t%s\t%s\t%s\t%s\t%s\n' "$compiler_name" "$stage" \
    "$step_kind" "$step_status" "$step_seconds" "$check" >> "$work/receipt.tsv"
  printf '%s %s: %s status=%s elapsed=%ss %s\n' "$compiler_name" "$stage" \
    "$step_kind" "$step_status" "$step_seconds" "$check"
  if [ "$check" != PASS ]; then failures=$((failures + 1)); fi
}

for compiler_name in ccomp lcc; do
  compiler="$ccomp"
  if [ "$compiler_name" = lcc ]; then compiler="$lcc"; fi
  run_step "$compiler_name-valid-compile" 30 env "COMPCERT_CONFIG=$config" \
    "$compiler" -std=c11 "$work/valid.i" -o "$work/$compiler_name.exe" "-L$runtime"
  check=FAIL
  if [ "$step_kind" = exit ] && [ "$step_status" -eq 0 ] && [ -x "$work/$compiler_name.exe" ]; then
    check=PASS
  fi
  record_step "$compiler_name" valid-compile "$check"
  if [ "$check" = PASS ]; then
    run_step "$compiler_name-valid-run" 30 "$work/$compiler_name.exe"
    check=FAIL
    if [ "$step_kind" = exit ] && cmp -s "$work/expected.status" "$work/$compiler_name-valid-run.status" &&
        cmp -s "$work/expected.stdout" "$work/$compiler_name-valid-run.stdout" &&
        [ ! -s "$work/$compiler_name-valid-run.stderr" ]; then
      check=PASS
    fi
    record_step "$compiler_name" valid-run "$check"
  else
    printf '%s\tvalid-run\tnot-run\t-\t0\tSKIP-COMPILE-FAILED\n' "$compiler_name" >> "$work/receipt.tsv"
  fi

  run_step "$compiler_name-malformed" 15 env "COMPCERT_CONFIG=$config" \
    "$compiler" -std=c11 -S "$work/malformed.i" -o "$work/$compiler_name-malformed.s"
  check=FAIL
  if [ "$step_kind" = exit ] && [ "$step_status" -eq 2 ] &&
      [ ! -e "$work/$compiler_name-malformed.s" ] &&
      [ ! -s "$work/$compiler_name-malformed.stdout" ]; then
    if python3 - "$work/expected-diagnostic.txt" "$work/$compiler_name-malformed.stderr" <<'PY'
import pathlib
import re
import sys

expected = pathlib.Path(sys.argv[1]).read_text(encoding="utf-8").strip()
actual = pathlib.Path(sys.argv[2]).read_text(encoding="utf-8")
lines = [line.removeprefix("ccomp: error: ") for line in actual.splitlines()]
crash = re.search(r"stack overflow|internal error|uncaught exception|segmentation fault|panic", actual, re.I)
sys.exit(0 if expected in lines and not crash else 1)
PY
    then check=PASS; fi
  fi
  record_step "$compiler_name" malformed "$check"
done

[ "$(wc -l < "$work/receipt.tsv")" -eq 7 ] || fail "incomplete stage receipts"
[ "$failures" -eq 0 ] || fail "$failures compiler stage(s) failed"
cmp -s "$work/ccomp-valid-run.stdout" "$work/lcc-valid-run.stdout" || fail "runtime outputs differ"
cmp -s "$work/ccomp-valid-run.status" "$work/lcc-valid-run.status" || fail "runtime exit statuses differ"
printf '%s\n' 'parser scaling checks passed (valid compilation and execution; located near-EOF rejection)'
