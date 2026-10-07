#!/usr/bin/env bash
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
compiler="${CLIGHTGEN:-$root/.lake/build/bin/clightgen}"
compcert_root="${COMPCERT_ROOT:-$root/..}"
config="${COMPCERT_CONFIG:-$compcert_root/compcert.ini}"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

cat > "$work/probe.c" <<'EOF'
struct __attribute__((aligned(16))) record {
  volatile unsigned short flags;
  signed int code : 5;
  unsigned int spare : 3;
  double weight;
};

union number {
  int integer;
  float single;
};

int g32 = -1;
long long g64 = -2LL;
float gf32 = -1.5f;
double gf64 = 3.25;
volatile int volatile_target = 7;
volatile int * const qualified_ptr = &volatile_target;
struct record composite = { 9, -3, 5, -2.5 };
union number variant = { .single = 0.75f };
int values[3] = { 11, 22, 33 };
int *before = &values[-1];
int *middle = &values[1];
struct record *composite_ptr = &composite;

double helper(float x, double y) {
  return (double) x + y + gf64;
}

int main(void) {
  return g32 + (int) g64 + *before + *middle + qualified_ptr[0]
    + composite.flags + composite.code + variant.integer
    + (int) helper(gf32, composite.weight);
}
EOF

COMPCERT_CONFIG="$config" "$compiler" -clight \
  -o "$work/generated-clight.v" "$work/probe.c"
COMPCERT_CONFIG="$config" "$compiler" -clight -short-idents \
  -o "$work/generated-clight-short.v" "$work/probe.c"
COMPCERT_CONFIG="$config" "$compiler" -csyntax \
  -o "$work/generated-csyntax.v" "$work/probe.c"
COMPCERT_CONFIG="$config" "$compiler" -csyntax -short-idents \
  -o "$work/generated-csyntax-short.v" "$work/probe.c"

grep -Fq 'Definition _t'"'"'1 : ident := 128%positive.' "$work/generated-clight.v"
grep -Fq 'Init_int32 (Int.repr (-1))' "$work/generated-clight.v"
grep -Fq 'Init_int64 (Int64.repr (-2))' "$work/generated-clight.v"
grep -Fq 'Init_addrof _values (Ptrofs.repr 18446744073709551612)' \
  "$work/generated-clight.v"
grep -Fq 'Init_addrof _values (Ptrofs.repr 4)' "$work/generated-clight.v"
grep -Fq 'Init_addrof _composite (Ptrofs.repr 0)' "$work/generated-clight.v"
grep -Fq 'Init_float32 (Float32.of_bits (Int.repr (-1077936128)))' \
  "$work/generated-clight.v"
grep -Fq 'Init_float64 (Float.of_bits (Int64.repr 4614500768194494464))' \
  "$work/generated-clight.v"
grep -Fq 'Init_float64 (Float.of_bits (Int64.repr (-4610560118520545280)))' \
  "$work/generated-clight.v"
grep -Fq '(tptr (tvolatile tint))' "$work/generated-clight.v"
grep -Fq 'gvar_readonly := true;' "$work/generated-clight.v"
grep -Fq 'gvar_volatile := true' "$work/generated-clight.v"
grep -Fq 'Member_bitfield _code I32 Signed noattr 5 false' "$work/generated-clight.v"
grep -Fq 'Member_bitfield _spare I32 Unsigned noattr 3 false' "$work/generated-clight.v"
grep -Fq 'attr_alignas := (Some 4%N)' "$work/generated-clight.v"
grep -Fq 'Definition prog : Clight.program :=' "$work/generated-clight.v"
grep -Fq 'mkprogram composites global_definitions public_idents _main Logic.I.' \
  "$work/generated-clight.v"

grep -Fq 'Definition prog : Csyntax.program :=' "$work/generated-csyntax.v"
grep -Fq 'Init_float32 (Float32.of_bits (Int.repr (-1077936128)))' \
  "$work/generated-csyntax.v"
grep -Fq 'Init_float64 (Float.of_bits (Int64.repr 4614500768194494464))' \
  "$work/generated-csyntax.v"
grep -Fq 'mkprogram composites global_definitions public_idents _main Logic.I.' \
  "$work/generated-csyntax.v"

for generated in "$work"/generated-*.v; do
  if grep -Eq '\((Int|Int64|Ptrofs)\.repr -[0-9]' "$generated"; then
    printf 'unparenthesized negative Coq literal in %s\n' "$generated" >&2
    exit 1
  fi
done

previous=0
for name in before composite composite_ptr g32 g64 gf32 gf64 helper main middle \
    qualified_ptr record values variant volatile_target; do
  line="$(grep -n -m1 "^Definition _$name : ident :=" "$work/generated-clight.v" | cut -d: -f1)"
  if [ "$line" -le "$previous" ]; then
    printf 'identifier definitions are not in source-name order at %s\n' "$name" >&2
    exit 1
  fi
  previous="$line"
done

grep -Eq '^Definition _main : ident := [0-9]+%positive\.$' \
  "$work/generated-clight-short.v"
grep -Fq 'Definition _t'"'"'1 : ident :=' "$work/generated-clight-short.v"
grep -Eq '^Definition _main : ident := [0-9]+%positive\.$' \
  "$work/generated-csyntax-short.v"

if [ -n "${UPSTREAM_CLIGHTGEN:-}" ]; then
  upstream_config="${UPSTREAM_COMPCERT_CONFIG:-$config}"
  for mode in clight csyntax; do
    for naming in canonical short; do
      naming_flag=()
      suffix=""
      if [ "$naming" = short ]; then
        naming_flag=(-short-idents)
        suffix="-short"
      fi
      COMPCERT_CONFIG="$upstream_config" "$UPSTREAM_CLIGHTGEN" "-$mode" \
        "${naming_flag[@]}" -o "$work/upstream-$mode$suffix.v" "$work/probe.c"
      for output in "$work/generated-$mode$suffix.v" \
          "$work/upstream-$mode$suffix.v"; do
        grep -Fq 'Init_float32 (Float32.of_bits (Int.repr (-1077936128)))' "$output"
        grep -Fq 'Init_float64 (Float.of_bits (Int64.repr 4614500768194494464))' "$output"
        grep -Fq 'Init_float64 (Float.of_bits (Int64.repr (-4610560118520545280)))' \
          "$output"
        grep -Fq 'Init_addrof _values (Ptrofs.repr 18446744073709551612)' "$output"
        grep -Fq 'Init_addrof _values (Ptrofs.repr 4)' "$output"
        grep -Fq '(tptr (tvolatile tint))' "$output"
        grep -Fq 'Member_bitfield _code I32 Signed noattr 5 false' "$output"
        grep -Fq 'attr_alignas := (Some 4%N)' "$output"
      done
    done
  done
  for fragment in \
      'Init_int32 (Int.repr (-1))' \
      'Init_int64 (Int64.repr (-2))' \
      'Init_addrof _values (Ptrofs.repr 18446744073709551612)' \
      'Definition _t'"'"'1 : ident := 128%positive.'; do
    grep -Fq "$fragment" "$work/upstream-clight.v"
    grep -Fq "$fragment" "$work/generated-clight.v"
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
  -e 's/From compcert Require Import Maps Errors AST Ctypes Csyntax\./From compcert.lib Require Import Maps.\
From compcert.common Require Import Errors AST.\
From compcert.cfrontend Require Import Ctypes Csyntax./' \
  -e 's/From compcert Require Export Ctypesdefs\./From exportcheck Require Export Ctypesdefs./' \
  "$compcert_root/export/Csyntaxdefs.v" > "$coqwork/Csyntaxdefs.v"

for naming in canonical short; do
  suffix=""
  if [ "$naming" = short ]; then
    suffix="-short"
  fi
  sed \
    -e '2cFrom compcert.lib Require Import Coqlib Integers Floats.\
From compcert.common Require Import AST.\
From compcert.cfrontend Require Import Ctypes Cop Clight.\
From exportcheck Require Import Clightdefs.' \
    "$work/generated-clight$suffix.v" > "$coqwork/generated_clight_$naming.v"
  sed \
    -e '2cFrom compcert.lib Require Import Coqlib Integers Floats.\
From compcert.common Require Import AST Values.\
From compcert.cfrontend Require Import Ctypes Cop Csyntax.\
From exportcheck Require Import Csyntaxdefs.' \
    "$work/generated-csyntax$suffix.v" > "$coqwork/generated_csyntax_$naming.v"
done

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
"${coqc[@]}" "${coqflags[@]}" "$coqwork/Csyntaxdefs.v"
for mode in clight csyntax; do
  for naming in canonical short; do
    "${coqc[@]}" "${coqflags[@]}" "$coqwork/generated_${mode}_${naming}.v"
  done
done
printf '%s\n' 'export smoke checks passed (four Coq typechecks passed)'
