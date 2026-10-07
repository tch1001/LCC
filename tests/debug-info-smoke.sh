#!/usr/bin/env bash
# End-to-end GNU debug-information smoke test for LCC.
#
# The probe exercises nested lexical scopes, optimized register locations,
# one-character identifiers, and declarations/lines attributed to two virtual
# source files. It checks GNU assembly acceptance and independent DWARF parsing;
# it is not a claim of full debugger parity.
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
compiler="${LCC:-$root/.lake/build/bin/lcc}"
gcc_tool="${GCC:-gcc}"
readelf_tool="${READELF:-readelf}"
objdump_tool="${OBJDUMP:-objdump}"
gdb_tool="${GDB:-gdb}"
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
  'int f(int x) {' \
  '  int y = x + 1; /* COPY_MAIN_SOURCE */' \
  '  {' \
  '    int n = y * 2;' \
  '    if (n > 3) {' \
  '      int q = n - 1;' \
  '      y = q;' \
  '    }' \
  '  }' \
  '  return y;' \
  '}' \
  '' '' '' '' '' '' '' '' \
  'int main(void) { return f(g(2)); }' > "$work/unit-main.c"

printf '%s\n' \
  'int g(int z) {' \
  '  int k = z + 2; /* COPY_EXTRA_SOURCE */' \
  '  return k;' \
  '}' > "$work/unit-extra.c"

printf '%s\n' \
  '# 1 "unit-main.c"' \
  'int f(int x) {' \
  '  int y = x + 1; /* COPY_MAIN_SOURCE */' \
  '  {' \
  '    int n = y * 2;' \
  '    if (n > 3) {' \
  '      int q = n - 1;' \
  '      y = q;' \
  '    }' \
  '  }' \
  '  return y;' \
  '}' \
  '# 1 "unit-extra.c"' \
  'int g(int z) {' \
  '  int k = z + 2; /* COPY_EXTRA_SOURCE */' \
  '  return k;' \
  '}' \
  '# 20 "unit-main.c"' \
  'int main(void) { return f(g(2)); }' > "$work/debug-info-probe.i"

(
  cd "$work"
  "$compiler" -g -O -fno-inline -S debug-info-probe.i -o lcc-g.s
  "$compiler" -g0 -O -fno-inline -S debug-info-probe.i -o lcc-g0.s
)

test -s "$work/lcc-g.s" || fail 'lcc -g did not produce assembly'
test -s "$work/lcc-g0.s" || fail 'lcc -g0 did not produce assembly'
grep -Eq '^[[:space:]]*\.file([[:space:]]|$)' "$work/lcc-g.s" ||
  fail 'lcc -g assembly lacks a .file directive'
grep -Eq '^[[:space:]]*\.loc([[:space:]]|$)' "$work/lcc-g.s" ||
  fail 'lcc -g assembly lacks a .loc directive'
grep -Eq '^[[:space:]]*\.file[[:space:]]+1[[:space:]]+"unit-main\.c"' \
    "$work/lcc-g.s" || fail 'first-use file numbering does not start with unit-main.c'
grep -Eq '^[[:space:]]*\.file[[:space:]]+2[[:space:]]+"unit-extra\.c"' \
    "$work/lcc-g.s" || fail 'second virtual source file was not enumerated'
grep -Eq '^[[:space:]]*\.loc[[:space:]]+1[[:space:]]' "$work/lcc-g.s" ||
  fail 'assembly lacks unit-main.c locations'
grep -Eq '^[[:space:]]*\.loc[[:space:]]+2[[:space:]]' "$work/lcc-g.s" ||
  fail 'assembly lacks unit-extra.c locations'
grep -Fq 'COPY_MAIN_SOURCE' "$work/lcc-g.s" ||
  fail 'lcc -g -S did not copy source text from unit-main.c'
grep -Fq 'COPY_EXTRA_SOURCE' "$work/lcc-g.s" ||
  fail 'lcc -g -S did not copy source text from unit-extra.c'
if grep -Eq '^[[:space:]]*\.(file|loc)([[:space:]]|$)' "$work/lcc-g0.s"; then
  fail 'lcc -g0 unexpectedly retained source debug directives'
fi
if grep -Eq 'COPY_(MAIN|EXTRA)_SOURCE' "$work/lcc-g0.s"; then
  fail 'lcc -g0 -S unexpectedly copied source text'
fi
printf '%s\n' \
  'assembly source: -g copies both real files; -g0 emits no locations or source copy'

if ! command -v "$gcc_tool" >/dev/null 2>&1; then
  boundary "GCC is unavailable; object assembly and DWARF content were not checked"
  exit 0
fi

"$gcc_tool" -c "$work/lcc-g.s" -o "$work/lcc-g.o"
"$gcc_tool" -c "$work/lcc-g0.s" -o "$work/lcc-g0.o"
test -s "$work/lcc-g.o" || fail 'GCC accepted lcc -g assembly without producing an object'
printf '%s\n' 'assembly acceptance: GCC assembled both LCC outputs'

if command -v "$gdb_tool" >/dev/null 2>&1; then
  "$gcc_tool" -no-pie "$work/lcc-g.o" -o "$work/lcc-g.exe"
  (
    cd "$work"
    "$gdb_tool" -q -batch \
      -ex 'set pagination off' \
      -ex 'break unit-main.c:5' \
      -ex run \
      -ex frame \
      -ex 'info args' \
      -ex 'info locals' \
      ./lcc-g.exe
  ) > "$work/lcc-g.gdb" 2>&1 || fail 'batch GDB rejected LCC debug information'
  grep -Eq 'Breakpoint 1, f \(x=4\) at unit-main\.c:5' "$work/lcc-g.gdb" ||
    fail 'GDB did not stop in f at unit-main.c:5'
  grep -Eq '^x = 4$' "$work/lcc-g.gdb" ||
    fail 'GDB did not resolve parameter x at the breakpoint'
  grep -Eq '^y = 5$' "$work/lcc-g.gdb" ||
    fail 'GDB did not resolve optimized local y at the breakpoint'
  grep -Eq '^n = 10$' "$work/lcc-g.gdb" ||
    fail 'GDB did not resolve nested optimized local n at the breakpoint'
  printf '%s\n' 'gdb: stopped at unit-main.c:5 with named parameter and locals'
else
  boundary "GDB is unavailable; interactive file/line and local lookup were not checked"
fi

inspected=0
if command -v "$readelf_tool" >/dev/null 2>&1; then
  inspected=1
  "$readelf_tool" -W -S "$work/lcc-g.o" > "$work/lcc-g.sections"
  "$readelf_tool" -W -S "$work/lcc-g0.o" > "$work/lcc-g0.sections"
  if ! has_source_debug_sections "$work/lcc-g.sections"; then
    boundary "LCC -g is assemblable but its object lacks .debug_info or .debug_line"
    exit 1
  fi
  if has_debug_info "$work/lcc-g0.sections" || has_debug_line "$work/lcc-g0.sections"; then
    fail 'lcc -g0 object unexpectedly contains a source debug section'
  fi
  "$readelf_tool" -W --debug-dump=info "$work/lcc-g.o" \
    > "$work/lcc-g.info" 2> "$work/lcc-g.info.err" ||
      fail 'readelf rejected LCC .debug_info'
  "$readelf_tool" -W --debug-dump=decodedline "$work/lcc-g.o" \
    > "$work/lcc-g.lines" 2> "$work/lcc-g.lines.err" ||
      fail 'readelf rejected LCC .debug_line'
  "$readelf_tool" -W --debug-dump=loc "$work/lcc-g.o" \
    > "$work/lcc-g.locations" 2> "$work/lcc-g.locations.err" ||
      fail 'readelf rejected LCC optimized-variable location lists'

  grep -Fq 'DW_TAG_compile_unit' "$work/lcc-g.info" ||
    fail 'readelf found no compile-unit DIE'
  grep -Fq 'DW_TAG_subprogram' "$work/lcc-g.info" ||
    fail 'readelf found no function DIE'
  grep -Fq 'DW_TAG_formal_parameter' "$work/lcc-g.info" ||
    fail 'readelf found no parameter DIE'
  grep -Fq 'DW_TAG_variable' "$work/lcc-g.info" ||
    fail 'readelf found no local-variable DIE'
  lexical_blocks="$(grep -Fc 'DW_TAG_lexical_block' "$work/lcc-g.info")"
  [ "$lexical_blocks" -ge 2 ] ||
    fail "readelf found $lexical_blocks lexical blocks; expected nested scopes"
  location_attributes="$(grep -Fc 'DW_AT_location' "$work/lcc-g.info")"
  [ "$location_attributes" -ge 5 ] ||
    fail "readelf found $location_attributes variable locations; expected optimized locations"
  grep -Eq 'DW_AT_decl_file.*0x1([[:space:]]|$)' "$work/lcc-g.info" ||
    fail 'no DIE refers to unit-main.c file number 1'
  grep -Eq 'DW_AT_decl_file.*0x2([[:space:]]|$)' "$work/lcc-g.info" ||
    fail 'no DIE refers to unit-extra.c file number 2'
  for short_name in f x y n q g z k; do
    grep -Eq "DW_AT_name.*[[:space:]]${short_name}([[:space:]]|$)" \
        "$work/lcc-g.info" ||
      fail "short debug name '$short_name' is missing or malformed"
  done
  grep -Fq 'unit-main.c' "$work/lcc-g.lines" ||
    fail 'decoded line table does not identify unit-main.c'
  grep -Fq 'unit-extra.c' "$work/lcc-g.lines" ||
    fail 'decoded line table does not identify unit-extra.c'
  grep -Eq 'DW_OP_(reg|breg)' "$work/lcc-g.locations" ||
    fail 'optimized-variable location lists contain no register expression'
  if grep -Eq 'Error:|corrupt|invalid DWARF' \
      "$work/lcc-g.info.err" "$work/lcc-g.lines.err" "$work/lcc-g.locations.err"; then
    fail 'readelf diagnosed malformed DWARF'
  fi
  printf '%s\n' \
    'readelf: nested scopes, short names, two files, and optimized locations decode'
else
  boundary "readelf is unavailable; debug structure and location lists were not checked"
fi

if command -v "$objdump_tool" >/dev/null 2>&1; then
  inspected=1
  "$objdump_tool" --dwarf=info "$work/lcc-g.o" > "$work/lcc-g.info" 2>&1 ||
    fail 'objdump could not decode LCC .debug_info'
  "$objdump_tool" --dwarf=decodedline "$work/lcc-g.o" \
    > "$work/lcc-g.lines" 2>&1 || fail 'objdump could not decode LCC .debug_line'
  grep -Fq 'DW_TAG_compile_unit' "$work/lcc-g.info" ||
    fail 'LCC object has sections but no decodable compile-unit DIE'
  grep -Fq 'unit-main.c' "$work/lcc-g.lines" ||
    fail 'objdump line table does not identify unit-main.c'
  grep -Fq 'unit-extra.c' "$work/lcc-g.lines" ||
    fail 'objdump line table does not identify unit-extra.c'

  grep -Fq 'DW_TAG_subprogram' "$work/lcc-g.info" ||
    fail 'LCC DWARF lacks a C-level function DIE'
  grep -Fq 'DW_TAG_formal_parameter' "$work/lcc-g.info" ||
    fail 'LCC DWARF lacks a parameter DIE'
  grep -Fq 'DW_TAG_variable' "$work/lcc-g.info" ||
    fail 'LCC DWARF lacks a local-variable DIE'
  printf '%s\n' 'objdump: C-level DIEs and both virtual source files decode'
else
  boundary "objdump is unavailable; DWARF semantic content was not checked"
fi

if [ "$inspected" -eq 0 ]; then
  boundary "neither readelf nor objdump is available; only GCC assembly acceptance was checked"
fi

printf '%s\n' \
  'debug-info smoke: GNU metadata checks passed (complete debugger parity not claimed)'
