#!/usr/bin/env bash
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
compiler="${CLIGHTGEN:-$root/.lake/build/bin/clightgen}"
compcert_root="${COMPCERT_ROOT:-$root/..}"
config="${COMPCERT_CONFIG:-$compcert_root/compcert.ini}"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

cat > "$work/probe.c" <<'EOF'
int g32 = -1;
long long g64 = -2LL;
int values[2];
int *before = &values[-1];

int helper(int x) {
  return x + *before + (int) g64;
}

int main(void) {
  return helper(g32);
}
EOF

COMPCERT_CONFIG="$config" "$compiler" -o "$work/generated.v" "$work/probe.c"
COMPCERT_CONFIG="$config" "$compiler" -short-idents \
  -o "$work/generated-short.v" "$work/probe.c"

grep -Fq 'Definition _t'"'"'1 : ident := 128%positive.' "$work/generated.v"
grep -Fq 'Init_int32 (Int.repr (-1))' "$work/generated.v"
grep -Fq 'Init_int64 (Int64.repr (-2))' "$work/generated.v"
grep -Fq 'Init_addrof _values (Ptrofs.repr 18446744073709551612)' \
  "$work/generated.v"
grep -Fq 'Definition prog : Clight.program :=' "$work/generated.v"
grep -Fq 'mkprogram composites global_definitions public_idents _main Logic.I.' \
  "$work/generated.v"

if grep -Eq '\((Int|Int64|Ptrofs)\.repr -[0-9]' "$work/generated.v"; then
  printf '%s\n' 'unparenthesized negative Coq literal in export' >&2
  exit 1
fi

previous=0
for name in before g32 g64 helper main values; do
  line="$(grep -n -m1 "^Definition _$name : ident :=" "$work/generated.v" | cut -d: -f1)"
  if [ "$line" -le "$previous" ]; then
    printf 'identifier definitions are not in source-name order at %s\n' "$name" >&2
    exit 1
  fi
  previous="$line"
done

grep -Eq '^Definition _main : ident := [0-9]+%positive\.$' \
  "$work/generated-short.v"
grep -Fq 'Definition _t'"'"'1 : ident :=' "$work/generated-short.v"

if [ -n "${UPSTREAM_CLIGHTGEN:-}" ]; then
  upstream_config="${UPSTREAM_COMPCERT_CONFIG:-$config}"
  COMPCERT_CONFIG="$upstream_config" "$UPSTREAM_CLIGHTGEN" \
    -o "$work/upstream.v" "$work/probe.c"
  for fragment in \
      'Init_int32 (Int.repr (-1))' \
      'Init_int64 (Int64.repr (-2))' \
      'Init_addrof _values (Ptrofs.repr 18446744073709551612)' \
      'Definition _t'"'"'1 : ident := 128%positive.'; do
    grep -Fq "$fragment" "$work/upstream.v"
    grep -Fq "$fragment" "$work/generated.v"
  done
fi

coqc=()
if [ -n "${COQC:-}" ]; then
  coqc=("$COQC")
elif command -v coqc >/dev/null 2>&1; then
  coqc=(coqc)
elif command -v rocq >/dev/null 2>&1; then
  coqc=(rocq compile)
elif command -v opam >/dev/null 2>&1; then
  opam_bin="$(opam var bin --switch=default 2>/dev/null || true)"
  if [ -x "$opam_bin/coqc" ]; then
    coqc=("$opam_bin/coqc")
  elif [ -x "$opam_bin/rocq" ]; then
    coqc=("$opam_bin/rocq" compile)
  fi
fi

if [ "${#coqc[@]}" -eq 0 ] || [ ! -f "$compcert_root/cfrontend/Clight.vo" ]; then
  printf '%s\n' 'export smoke checks passed (text only; Coq/Rocq libraries unavailable)'
  exit 0
fi

coqwork="$work/coqcheck"
mkdir -p "$coqwork"
sed \
  -e 's/From compcert Require Import Maps Errors AST Ctypes\./From compcert.lib Require Import Maps.\
From compcert.common Require Import Errors AST.\
From compcert.cfrontend Require Import Ctypes./' \
  "$compcert_root/export/Ctypesdefs.v" > "$coqwork/Ctypesdefs.v"
sed \
  -e 's/From compcert Require Import Maps Errors AST Ctypes Clight\./From compcert.lib Require Import Maps.\
From compcert.common Require Import Errors AST.\
From compcert.cfrontend Require Import Ctypes Clight./' \
  -e 's/From compcert Require Export Ctypesdefs\./From exportcheck Require Export Ctypesdefs./' \
  "$compcert_root/export/Clightdefs.v" > "$coqwork/Clightdefs.v"
sed \
  -e '2cFrom compcert.lib Require Import Coqlib Integers Floats.\
From compcert.common Require Import AST.\
From compcert.cfrontend Require Import Ctypes Cop Clight.\
From exportcheck Require Import Clightdefs.' \
  "$work/generated.v" > "$coqwork/generated_check.v"

coqflags=(
  -q
  -w -deprecated-from-Coq
  -R "$compcert_root/lib" compcert.lib
  -R "$compcert_root/common" compcert.common
  -R "$compcert_root/x86_64" compcert.x86_64
  -R "$compcert_root/x86" compcert.x86
  -R "$compcert_root/backend" compcert.backend
  -R "$compcert_root/cfrontend" compcert.cfrontend
  -R "$compcert_root/driver" compcert.driver
  -R "$compcert_root/cparser" compcert.cparser
  -R "$compcert_root/export" compcert.export
  -R "$compcert_root/flocq" Flocq
  -R "$compcert_root/MenhirLib" MenhirLib
  -Q "$coqwork" exportcheck
)

"${coqc[@]}" "${coqflags[@]}" "$coqwork/Ctypesdefs.v"
"${coqc[@]}" "${coqflags[@]}" "$coqwork/Clightdefs.v"
"${coqc[@]}" "${coqflags[@]}" "$coqwork/generated_check.v"
printf '%s\n' 'export smoke checks passed (Coq typecheck passed)'
