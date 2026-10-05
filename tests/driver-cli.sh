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

mkdir -p "$work/library/include" "$work/override/include"
printf '%s\n' '#define LCC_CONFIG_PROBE 132' > "$work/library/include/lcc_config_probe.h"
printf '%s\n' '#define LCC_CONFIG_PROBE 133' > "$work/override/include/lcc_config_probe.h"
printf '%s\n' '#include <lcc_config_probe.h>' 'int probe = LCC_CONFIG_PROBE;' > "$work/probe.c"
sed "s|^stdlib_path=.*|stdlib_path=$work/library|" "$root/../compcert.ini" > "$work/custom.ini"
printf '%s\n' "-conf \"$work/custom.ini\" -E \"$work/probe.c\"" > "$work/preprocess.args"
"$compiler" "@$work/preprocess.args" > "$work/preprocess.out"
grep -Fq 'int probe = 132;' "$work/preprocess.out"
"$compiler" -conf "$work/custom.ini" -stdlib "$work/override" -E "$work/probe.c" > "$work/override.out"
grep -Fq 'int probe = 133;' "$work/override.out"
printf '%s\n' 'driver CLI checks passed'
