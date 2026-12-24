#!/usr/bin/env bash
# Compares the intermediate programs of lcc-aarch64 with those of upstream
# CompCert at every place where the driver can write one: the files of
# -dparse, -dc, -dclight, -dcminor, -drtl (nine files), -dltl and -dmach,
# 15 files for a program.
#
# RTL, LTL and Mach must agree byte for byte. The four printers of the front
# end (.parsed.c, .compcert.c, .light.c, .cm) break lines with OCaml's Format
# upstream and not in LCC, on x86-64 as here, so these files must agree after
# all white space is removed.
#
# Three differences are known and counted apart. Such a program still must
# agree in everything else. Two are defects of LCC's shared front end, on
# x86-64 too ("known"): a structure or union without a name is _N with
# another N, and PrintCminor writes the cases of a switch without their
# sign. One is a defect of upstream ("floats"): its printers of initializers
# write a single-precision number as the double with the bits of its
# mantissa, 7.25f as 7.51194799047765e-317. For a program with such a file
# the numbers with a fraction in that file are not compared.
#
# The assembly file is not compared here: tests/aarch64-c-compare.sh does.
#
#   tests/aarch64-dumps.sh (linux|macos) [FILE.c ...]
#
# Default: tests/c, tests/aarch64-upstream/c and, with COMPCERT_ROOT, the
# programs of CompCert's own test directory. Needs the compilers of
# tests/aarch64-upstream/build.sh (UPSTREAM is their directory) and
# lake build lcc-aarch64. KEEP=<dir> keeps the outputs, FLAGS adds options,
# TIMEOUT is the limit for one compilation in seconds (default 300).
set -u
repo="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
system="${1:?linux or macos}"; shift
UP="${UPSTREAM:-$repo/.lake/upstream}"
CC="$UP/ccomp-$system"
LCC="${LCC:-$repo/.lake/build/bin/lcc-aarch64}"
[ -x "$CC/ccomp" ] || { echo "no $CC/ccomp" >&2; exit 2; }
[ -x "$LCC" ] || { echo "no $LCC; run lake build lcc-aarch64" >&2; exit 2; }
work="${KEEP:-$(mktemp -d)}"
[ -n "${KEEP:-}" ] || trap 'rm -rf "$work"' EXIT
mkdir -p "$work"
export CC LCC work TIMEOUT="${TIMEOUT:-300}" FLAGS="${FLAGS:-}" conf="$UP/conf/$system.ini"

# The options of CompCert's makefiles and of our own corpora.
options() {
  case "$1" in
    */test/regression/*) echo "-fall -DARCH_aarch64 -DMODEL_default" ;;
    */test/compression/*) echo "-U__GNUC__" ;;
    */test/spass/*|*/test/raytracer/*) echo "-fstruct-passing" ;;
    */aarch64-upstream/*) echo "-fstruct-passing -fpacked-structs -finline-asm" ;;
  esac
  sed -n '1s|^// FLAGS: *||p' "$1"
}

# A file of the front end without white space; at level 1 also without the
# two known differences of LCC, at level 2 without numbers with a fraction.
plain() {
  case "${2:-0}" in
    0) tr -d ' \t\n' < "$1" 2>/dev/null ;;
    *) LEVEL="$2" perl -Mbigint -0pe 's/(?<![A-Za-z0-9_\$])_\d+\b/_N/g;
         s/\bcase (\d+)LL:/"case " . ($1 >= 2**63 ? $1 - 2**64 : $1) . "LL:"/ge;
         s/\bcase (\d+):/"case " . ($1 >= 2**31 ? $1 - 2**32 : $1) . ":"/ge;
         s/(?<![\w.])-?\d+\.\d*(?:e[-+]?\d+)?/F/g if $ENV{LEVEL} == 2; s/\s+//g' "$1" 2>/dev/null ;;
  esac
}

one() {
  local n flags file f bad="" known="" floats="" files=0
  file="$(realpath "$1")"
  n="$(basename "$(dirname "$1")")-$(basename "$1" .c)"
  read -ra flags < <(echo $(options "$1") $FLAGS)
  mkdir -p "$work/$n/upstream" "$work/$n/lean"
  set -- -conf "$conf" -stdlib "$CC/runtime" -I "$CC/runtime/include" \
    ${flags[@]+"${flags[@]}"} -dparse -dc -dclight -dcminor -drtl -dltl -dmach -S "$file" -o out.s
  (cd "$work/$n/upstream" && "$CC/ccomp" "$@") > "$work/$n/upstream.log" 2>&1
  local expected=$?
  (cd "$work/$n/lean" && timeout "$TIMEOUT" "$LCC" "$@") > "$work/$n/lean.log" 2>&1
  local actual=$?
  if [ "$expected" -ne "$actual" ]; then
    echo "STATUS $n: $actual instead of $expected: $(tail -n 2 "$work/$n/lean.log" | cut -c-300 | tr '\n' ' ')"
    return
  fi
  if [ "$expected" -ne 0 ]; then echo "rejected $n"; return; fi
  for f in "$work/$n/upstream"/*; do
    f="$(basename "$f")"
    files=$((files + 1))
    case "$f" in
      *.parsed.c|*.compcert.c|*.light.c|*.cm)
        if cmp -s <(plain "$work/$n/upstream/$f") <(plain "$work/$n/lean/$f"); then :
        elif cmp -s <(plain "$work/$n/upstream/$f" 1) <(plain "$work/$n/lean/$f" 1); then
          known="$known ${f#*.}"
        elif cmp -s <(plain "$work/$n/upstream/$f" 2) <(plain "$work/$n/lean/$f" 2); then
          floats="$floats ${f#*.}"
        else bad="$bad ${f#*.}"; fi ;;
      out.s) ;;
      *) cmp -s "$work/$n/upstream/$f" "$work/$n/lean/$f" || bad="$bad ${f#*.}" ;;
    esac
  done
  for f in "$work/$n/lean"/*; do
    [ -e "$work/$n/upstream/$(basename "$f")" ] || bad="$bad +$(basename "$f")"
  done
  if [ -n "$bad" ]; then echo "DIFF $n:$bad"
  elif [ "$files" -ne 16 ]; then echo "FILES $n: $files instead of 16"
  elif [ -n "$floats" ]; then echo "floats $n:$floats"
  elif [ -n "$known" ]; then echo "known $n:$known"
  else echo "same $n"; fi
}
export -f one options plain

if [ $# -eq 0 ]; then
  set -- "$repo"/tests/c/*.c "$repo"/tests/aarch64-upstream/c/*.c
  if [ -n "${COMPCERT_ROOT:-}" ]; then
    set -- "$@" "$COMPCERT_ROOT"/test/{c,compression,raytracer,regression,spass}/*.c
  fi
fi
printf '%s\0' "$@" | xargs -0 -P "${JOBS:-4}" -I{} bash -c 'one "$1"' _ {} | sort > "$work/results"
grep -v '^same' "$work/results"
count() { grep -c "^$1" "$work/results"; }
echo "$system: $(count same) programs with the same files, $(count known) with a known difference" \
  "of LCC, $(count floats) with upstream's single-precision numbers, $(count DIFF) with a different file," \
  "$(count FILES) with another number of files, $(count STATUS) with another status," \
  "$(count rejected) rejected by both"
! grep -q '^[A-Z]' "$work/results"
