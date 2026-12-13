#!/usr/bin/env bash
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
compiler="${LCC:-$root/.lake/build/bin/lcc}"
exporter="${CLIGHTGEN:-$root/.lake/build/bin/clightgen}"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
unset COMPCERT_CONFIG

"$compiler" --list-targets > "$work/list"
test "$(wc -l < "$work/list")" -eq 39
test "$(grep -Fc 'compiler enabled' "$work/list")" -eq 1
grep -Eq '^x86_64-linux .*compiler enabled$' "$work/list"
"$compiler" --target-info riscv32-linux | grep -Eq '^rv32-linux  32-bit little-endian .*model only$'
"$compiler" --target-info powerpc64-eabi-diab | grep -Eq '^ppc64-eabi-diab  32-bit big-endian .*model only$'

cat > "$work/base.ini" <<'INI'
prepro=gcc
asm=gcc
linker=gcc
prepro_options=-m64 -E
asm_options=-m64 -c
linker_options=-m64
arch=x86
model=64
abi=standard
endianness=little
system=linux
has_runtime_lib=false
has_standard_headers=false
asm_supports_cfi=true
response_file_style=gnu
pic_supported=true
INI
sed 's/^arch=x86$/arch=riscV/' "$work/base.ini" > "$work/rv64.ini"
printf '%s\n' '-target rv64-linux' > "$work/request.args"
printf '%s\n' 'int main(void) { return 42; }' > "$work/main.c"

rejected() {
  local msg="$1" status=0
  shift
  "$@" > "$work/stdout" 2> "$work/stderr" || status=$?
  test "$status" -eq 2
  grep -Fq "$msg" "$work/stderr"
  test ! -s "$work/stdout"
}

rejected 'unknown target' "$compiler" --target-info rv64-bsd
for tool in "$compiler" "$exporter"; do
  "$tool" -conf "$work/base.ini" -target amd64-linux -version > "$work/version"
  test -s "$work/version"
  rejected 'does not match' "$tool" -conf "$work/base.ini" -target arm-linux -version
  rejected 'unknown target' "$tool" -conf "$work/base.ini" -target typo -version
  rejected 'supports only' "$tool" -conf "$work/rv64.ini" -target rv64-linux -version
  rejected 'does not match' env COMPCERT_CONFIG="$work/base.ini" "$tool" "@$work/request.args" -version
done
rejected 'does not match' env COMPCERT_CONFIG="$work/base.ini" "$compiler" \
  -target rv32-linux -S "$work/main.c" -o "$work/rejected.s"
test ! -e "$work/rejected.s"
"$compiler" -conf "$work/base.ini" -target x86_64-linux -S "$work/main.c" -o "$work/explicit.s"
"$compiler" -conf "$work/base.ini" -S "$work/main.c" -o "$work/implicit.s"
# Only the invocation comment should differ.
grep -q '^# Command line:' "$work/explicit.s"
sed '/^# Command line:/d' "$work/explicit.s" > "$work/explicit.body"
sed '/^# Command line:/d' "$work/implicit.s" > "$work/implicit.body"
cmp "$work/explicit.body" "$work/implicit.body"
printf '%s\n' 'Target selection checks passed'
