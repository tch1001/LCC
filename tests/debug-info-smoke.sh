#!/usr/bin/env bash
# End-to-end characterization of the debug information emitted by LCC.
#
# This deliberately distinguishes three increasingly strong properties:
#   1. `lcc -g -S` emits assembly that GCC can assemble;
#   2. the resulting object has parseable source line DWARF;
#   3. the DWARF contains C-level DIEs for functions, parameters, and locals.
#
# At initial characterization the driver satisfied the first two through
# `.file`/`.loc` directives, from which GNU as synthesized the compile unit and
# line table.  When the C-level DIE tree is absent, that boundary is reported
# as unsupported and must not be described as debug-info parity.
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
compiler="${LCC:-$root/.lake/build/bin/lcc}"
gcc_tool="${GCC:-gcc}"
readelf_tool="${READELF:-readelf}"
objdump_tool="${OBJDUMP:-objdump}"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
unset COMPCERT_CONFIG

fail() {
  printf 'debug-info smoke: %s\n' "$*" >&2
  exit 1
}

boundary() {
  printf 'UNSUPPORTED BOUNDARY: %s\n' "$*"
}

has_debug_info() {
  local sections="$1"
  grep -Eq '(^|[[:space:]])\.debug_info([[:space:]]|$)' "$sections"
}

has_debug_line() {
  local sections="$1"
  grep -Eq '(^|[[:space:]])\.debug_line([[:space:]]|$)' "$sections"
}

has_source_debug_sections() {
  has_debug_info "$1" && has_debug_line "$1"
}

test -x "$compiler" || fail "no executable compiler at $compiler"

printf '%s\n' \
  'static int square(int x) {' \
  '  int y = x * x;' \
  '  return y;' \
  '}' \
  'int main(void) {' \
  '  return square(7);' \
  '}' > "$work/debug-info-probe.c"

(
  cd "$work"
  "$compiler" -g -S debug-info-probe.c -o lcc-g.s
  "$compiler" -g0 -S debug-info-probe.c -o lcc-g0.s
)

test -s "$work/lcc-g.s" || fail 'lcc -g did not produce assembly'
test -s "$work/lcc-g0.s" || fail 'lcc -g0 did not produce assembly'
grep -Eq '^[[:space:]]*\.file([[:space:]]|$)' "$work/lcc-g.s" ||
  fail 'lcc -g assembly lacks a .file directive'
grep -Eq '^[[:space:]]*\.loc([[:space:]]|$)' "$work/lcc-g.s" ||
  fail 'lcc -g assembly lacks a .loc directive'
if grep -Eq '^[[:space:]]*\.(file|loc)([[:space:]]|$)' "$work/lcc-g0.s"; then
  fail 'lcc -g0 unexpectedly retained source debug directives'
fi
printf '%s\n' 'assembly directives: -g emits .file/.loc; -g0 does not'

if ! command -v "$gcc_tool" >/dev/null 2>&1; then
  boundary "GCC is unavailable; object assembly and DWARF content were not checked"
  exit 0
fi

"$gcc_tool" -c "$work/lcc-g.s" -o "$work/lcc-g.o"
"$gcc_tool" -c "$work/lcc-g0.s" -o "$work/lcc-g0.o"
"$gcc_tool" -g -O0 -c "$work/debug-info-probe.c" -o "$work/gcc-g.o"
test -s "$work/lcc-g.o" || fail 'GCC accepted lcc -g assembly without producing an object'
printf '%s\n' 'assembly acceptance: GCC assembled both LCC outputs'

inspected=0
if command -v "$readelf_tool" >/dev/null 2>&1; then
  inspected=1
  "$readelf_tool" -W -S "$work/lcc-g.o" > "$work/lcc-g.sections"
  "$readelf_tool" -W -S "$work/lcc-g0.o" > "$work/lcc-g0.sections"
  "$readelf_tool" -W -S "$work/gcc-g.o" > "$work/gcc-g.sections"

  has_source_debug_sections "$work/gcc-g.sections" ||
    fail 'GCC control object lacks .debug_info or .debug_line'
  if ! has_source_debug_sections "$work/lcc-g.sections"; then
    boundary "LCC -g is assemblable but its object lacks .debug_info or .debug_line"
    exit 1
  fi
  if has_debug_info "$work/lcc-g0.sections" || has_debug_line "$work/lcc-g0.sections"; then
    fail 'lcc -g0 object unexpectedly contains a source debug section'
  fi
  printf '%s\n' 'readelf: -g has .debug_info/.debug_line; -g0 does not'
else
  boundary "readelf is unavailable; debug section presence was not checked"
fi

if command -v "$objdump_tool" >/dev/null 2>&1; then
  inspected=1
  "$objdump_tool" --dwarf=info "$work/lcc-g.o" > "$work/lcc-g.info" 2>&1 ||
    fail 'objdump could not decode LCC .debug_info'
  "$objdump_tool" --dwarf=decodedline "$work/lcc-g.o" \
    > "$work/lcc-g.lines" 2>&1 || fail 'objdump could not decode LCC .debug_line'
  "$objdump_tool" --dwarf=info "$work/gcc-g.o" > "$work/gcc-g.info" 2>&1 ||
    fail 'objdump could not decode GCC control .debug_info'

  grep -Fq 'DW_TAG_subprogram' "$work/gcc-g.info" ||
    fail 'GCC control DWARF lacks a function DIE'
  grep -Fq 'DW_TAG_compile_unit' "$work/lcc-g.info" ||
    fail 'LCC object has sections but no decodable compile-unit DIE'
  grep -Fq 'debug-info-probe.c' "$work/lcc-g.lines" ||
    fail 'LCC line table does not identify the probe source'

  if grep -Fq 'DW_TAG_subprogram' "$work/lcc-g.info"; then
    printf '%s\n' 'objdump: LCC emits a C-level function DIE'
  elif grep -Eq 'DW_AT_producer.*GNU AS' "$work/lcc-g.info" &&
      grep -Eq 'DW_AT_language.*assembler' "$work/lcc-g.info"; then
    boundary \
      "LCC DWARF is assembler-generated line information only; no DW_TAG_subprogram, parameter, or local-variable parity"
  else
    boundary \
      "LCC DWARF has a compile unit and line table but no DW_TAG_subprogram, parameter, or local-variable parity"
  fi
else
  boundary "objdump is unavailable; DWARF semantic content was not checked"
fi

if [ "$inspected" -eq 0 ]; then
  boundary "neither readelf nor objdump is available; only GCC assembly acceptance was checked"
fi

printf '%s\n' 'debug-info smoke: available checks completed (C-level DWARF parity not claimed)'
