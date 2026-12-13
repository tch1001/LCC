#!/usr/bin/env bash
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
compiler="${LCC:-$root/.lake/build/bin/lcc}"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
unset COMPCERT_CONFIG

printf '%s\n' '-version' > "$work/version.args"
printf '@"%s"\n' "$work/version.args" > "$work/nested.args"
"$compiler" -version > "$work/direct.out"
"$compiler" "@$work/nested.args" > "$work/response.out"
cmp "$work/direct.out" "$work/response.out"

"$compiler" -version -help > "$work/version-first.out"
cmp "$work/direct.out" "$work/version-first.out"
"$compiler" -help -version > "$work/help-first.out"
grep -Fq 'Usage: ccomp' "$work/help-first.out"
grep -Fq 'Optimization options:' "$work/help-first.out"
grep -Fq -- '-ffloat-const-prop <n>' "$work/help-first.out"
grep -Fq 'Code generation options:' "$work/help-first.out"
grep -Fq -- '-falign-functions <n>' "$work/help-first.out"
grep -Fq 'Tracing options:' "$work/help-first.out"
grep -Fq -- '-dalloctrace' "$work/help-first.out"
grep -Fq -- '-sdump         Unsupported on x86-64' "$work/help-first.out"
grep -Fq -- '-ffpu / -fsse  Compatibility options; no effect on x86-64' \
  "$work/help-first.out"
"$compiler" -help -unknown-wave134-option > "$work/help-before-error.out"
grep -Fq 'Usage: ccomp' "$work/help-before-error.out"
"$compiler" --version -fmax-errors=not-a-number > "$work/version-before-error.out"
cmp "$work/direct.out" "$work/version-before-error.out"

mkdir -p "$work/response space"
printf '%s\n' 'int main(void) { return 0; }' > "$work/response space/quoted source.c"
printf '%s\n' \
  '-S' \
  "\"$work/response space/quoted source.c\"" \
  '-o' \
  "\"$work/response space/quoted output.s\"" > "$work/quoted.args"
"$compiler" "@$work/quoted.args"
test -s "$work/response space/quoted output.s"

expect_failure() {
  local expected="$1"
  shift
  if "$compiler" "$@" > "$work/failure.out" 2>&1; then
    printf 'unexpected success: %s\n' "$*" >&2
    exit 1
  fi
  if ! grep -Fq "$expected" "$work/failure.out"; then
    cat "$work/failure.out" >&2
    exit 1
  fi
}

expect_failure 'cannot read response file' "@$work/missing.args"
printf '@"%s"\n' "$work/cycle.args" > "$work/cycle.args"
expect_failure 'cycle in response files' "@$work/cycle.args"
expect_failure 'cannot find compcert.ini' -conf "$work/missing.ini" -version
expect_failure 'cannot find compcert.ini' -target lcc_missing_target_wave132 -version
printf '%s\n' 'arch=x86' > "$work/invalid.ini"
expect_failure 'configuration option' -conf "$work/invalid.ini" -version
expect_failure 'Unknown option `-unknown-wave134-option' -unknown-wave134-option -help
expect_failure 'no input file' -o -help
expect_failure 'argument to option `-fmax-errors' -fmax-errors=not-a-number -version
expect_failure 'Unknown option `-fdiagnostics-format=bogus' \
  -fdiagnostics-format=bogus -version
expect_failure "Invalid value 'ccompjunk'" -fdiagnostics-format=ccompjunk -version
"$compiler" -fmax-errors=-1 -version > "$work/negative-max-errors.out"
cmp "$work/direct.out" "$work/negative-max-errors.out"

mkdir -p "$work/library/include" "$work/override/include"
printf '%s\n' '#define LCC_CONFIG_PROBE 132' > "$work/library/include/lcc_config_probe.h"
printf '%s\n' '#define LCC_CONFIG_PROBE 133' > "$work/override/include/lcc_config_probe.h"
printf '%s\n' '#include <lcc_config_probe.h>' 'int probe = LCC_CONFIG_PROBE;' > "$work/probe.c"
sed "s|^stdlib_path=.*|stdlib_path=$work/library|" "${COMPCERT_ROOT:-$root/..}/compcert.ini" > "$work/custom.ini"
printf '%s\n' "-conf \"$work/custom.ini\" -E \"$work/probe.c\"" > "$work/preprocess.args"
"$compiler" "@$work/preprocess.args" > "$work/preprocess.out"
grep -Fq 'int probe = 132;' "$work/preprocess.out"
"$compiler" -conf "$work/custom.ini" -stdlib "$work/override" -E "$work/probe.c" > "$work/override.out"
grep -Fq 'int probe = 133;' "$work/override.out"

sed 's/^pic_supported=true$/pic_supported=false/' "${COMPCERT_ROOT:-$root/..}/compcert.ini" > "$work/no-pic.ini"
"$compiler" -conf "$work/no-pic.ini" -help > "$work/no-pic-help.out"
grep -Fq -- '-fpic / -fPIC  Unsupported by this configuration' "$work/no-pic-help.out"
printf '%s\n' \
  'extern int external_value;' \
  'int read_external(void) { return external_value; }' > "$work/external.c"
"$compiler" -conf "$work/no-pic.ini" -S "$work/external.c" -o "$work/no-pic-default.s" \
  2> "$work/no-pic-default.err"
test ! -s "$work/no-pic-default.err"
if grep -Fq 'GOTPCREL' "$work/no-pic-default.s"; then
  printf '%s\n' 'pic_supported=false did not disable the default PIE mode' >&2
  exit 1
fi
"$compiler" -conf "$work/no-pic.ini" -fpic -S "$work/external.c" -o "$work/no-pic-fpic.s" \
  2> "$work/no-pic-fpic.err"
grep -Fq 'option -fpic not supported on this platform, ignored' "$work/no-pic-fpic.err"
test "$(grep -Fc 'option -fpic not supported on this platform, ignored' \
  "$work/no-pic-fpic.err")" -eq 1
if grep -Fq 'GOTPCREL' "$work/no-pic-fpic.s"; then
  printf '%s\n' '-fpic changed code generation despite pic_supported=false' >&2
  exit 1
fi
"$compiler" -conf "$work/no-pic.ini" -fPIE -S "$work/external.c" -o "$work/no-pic-fpie.s" \
  2> "$work/no-pic-fpie.err"
grep -Fq 'option -fpie not supported on this platform, ignored' "$work/no-pic-fpie.err"
test "$(grep -Fc 'option -fpie not supported on this platform, ignored' \
  "$work/no-pic-fpie.err")" -eq 1
if grep -Fq 'GOTPCREL' "$work/no-pic-fpie.s"; then
  printf '%s\n' '-fPIE changed code generation despite pic_supported=false' >&2
  exit 1
fi
"$compiler" -conf "${COMPCERT_ROOT:-$root/..}/compcert.ini" -fpic -S "$work/external.c" \
  -o "$work/pic-supported.s"
grep -Fq 'GOTPCREL' "$work/pic-supported.s"

printf '%s\n' \
  'int propagated_common;' \
  'int main(void) { return propagated_common; }' > "$work/options.c"
"$compiler" -fno-common -falign-functions 32 -S "$work/options.c" -o "$work/options.s"
grep -Fq $'\t.align\t32' "$work/options.s"
if grep -Fq $'\t.comm\tpropagated_common' "$work/options.s"; then
  printf '%s\n' '-fno-common did not reach the assembly printer' >&2
  exit 1
fi
"$compiler" -Werror=wave134 -S "$work/options.c" -o "$work/warning-option.s" \
  2> "$work/warning-option.err"
grep -Fq 'Unknown warning option -Werror=wave134, ignored.' "$work/warning-option.err"
expect_failure 'Unknown warning option -Werror=wave134, ignored.' \
  -Werror -Werror=wave134 -S "$work/options.c" -o "$work/warning-error.s"
test ! -e "$work/warning-error.s"

expect_failure 'no input file'
expect_failure "ambiguous '-o' option" -S -o "$work/ambiguous.s" \
  "$work/options.c" "$work/probe.c"
printf '%s\n' 'int ignored;' > "$work/ignored.h"
expect_failure 'ignored (not in -E mode)' "$work/ignored.h"

tool_log="$work/tool.log"
cat > "$work/tool-wrapper" <<'TOOL_WRAPPER'
#!/usr/bin/env bash
set -euo pipefail

mode="$1"
shift
{
  printf 'BEGIN %s\n' "$mode"
  for argument in "$@"; do
    printf 'ARG %s\n' "$argument"
  done
  printf '%s\n' END
} >> "${TOOL_LOG:?}"

case "$mode" in
  prepro | assembler)
    exec gcc "$@"
    ;;
  linker)
    output=""
    previous=""
    for argument in "$@"; do
      if [ "$previous" = -o ]; then
        output="$argument"
        previous=""
      elif [ "$argument" = -o ]; then
        previous=-o
      fi
    done
    [ -n "$output" ]
    printf '%s\n' '#!/usr/bin/env bash' 'exit 0' > "$output"
    chmod +x "$output"
    ;;
  *)
    exit 97
    ;;
esac
TOOL_WRAPPER
chmod +x "$work/tool-wrapper"

sed \
  -e "s|^prepro=.*|prepro=$work/tool-wrapper prepro|" \
  -e "s|^asm=.*|asm=$work/tool-wrapper assembler|" \
  -e "s|^linker=.*|linker=$work/tool-wrapper linker|" \
  -e 's|^has_runtime_lib=.*|has_runtime_lib=false|' \
  -e 's|^has_standard_headers=.*|has_standard_headers=false|' \
  "${COMPCERT_ROOT:-$root/..}/compcert.ini" > "$work/tools.ini"

mkdir "$work/propagated-include"
printf '%s\n' 'int first(void) { return PROPAGATED_VALUE; }' > "$work/first.c"
printf '%s\n' 'int first(void);' 'int main(void) { return first() == 133 ? 0 : 1; }' > "$work/second.c"
: > "$work/middle.o"
: > "$tool_log"
TOOL_LOG="$tool_log" "$compiler" \
  -conf "$work/tools.ini" \
  -std=c11 -DPROPAGATED_VALUE=133 -I"$work/propagated-include" \
  -Wa,--fatal-warnings -Xassembler --noexecstack \
  "$work/first.c" "$work/middle.o" -Wl,--as-needed "$work/second.c" -lprobe \
  -o "$work/ordered.out"
test -x "$work/ordered.out"

stage_args() {
  local stage="$1"
  awk -v stage="$stage" '
    $0 == "BEGIN " stage { active = 1; next }
    $0 == "END" { active = 0; next }
    active && index($0, "ARG ") == 1 { print substr($0, 5) }
  ' "$tool_log"
}

stage_arg_count() {
  local stage="$1" expected="$2"
  stage_args "$stage" | awk -v expected="$expected" '$0 == expected { count++ } END { print count + 0 }'
}

test "$(stage_arg_count prepro -std=c11)" -eq 2
test "$(stage_arg_count prepro -DPROPAGATED_VALUE=133)" -eq 2
test "$(stage_arg_count prepro "-I$work/propagated-include")" -eq 2
test "$(stage_arg_count assembler "-I$work/propagated-include")" -eq 2
test "$(stage_arg_count assembler -Wa,--fatal-warnings)" -eq 2
test "$(stage_arg_count assembler -Xassembler)" -eq 2
test "$(stage_arg_count assembler --noexecstack)" -eq 2

mapfile -t linker_args < <(stage_args linker)
test "${#linker_args[@]}" -eq 8
test "${linker_args[0]}" = -m64
test "${linker_args[1]}" = -o
test "${linker_args[2]}" = "$work/ordered.out"
[[ "${linker_args[3]}" == *.o ]]
test "${linker_args[4]}" = "$work/middle.o"
test "${linker_args[5]}" = -Wl,--as-needed
[[ "${linker_args[6]}" == *.o ]]
test "${linker_args[7]}" = -lprobe
test "${linker_args[3]}" != "${linker_args[6]}"
test ! -e "${linker_args[3]}"
test ! -e "${linker_args[6]}"
sed 's/^arch=.*/arch=arm/' "${COMPCERT_ROOT:-$root/..}/compcert.ini" > "$work/unsupported.ini"
expect_failure 'supports only little-endian x86-64 Linux' \
  -conf "$work/unsupported.ini" -version
printf '%s\n' 'int main(void) { return 0; }' > "$work/alignment.i"
expect_failure 'requested alignment 3 is not a power of 2' \
  -falign-functions 3 -S "$work/alignment.i" -o "$work/alignment.s"
test ! -e "$work/alignment.s"
status=0
"$compiler" -unknown-wave133-option > "$work/status.out" 2>&1 || status=$?
test "$status" -eq 2
printf '%s\n' 'driver CLI checks passed'
