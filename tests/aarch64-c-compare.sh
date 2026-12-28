#!/usr/bin/env bash
# Compares the assembly text and the messages of lcc-aarch64 with those of
# upstream CompCert, byte for byte. Both start from the C file with the same
# command line. One difference is intended and counted apart: the prologue of
# large frames with an odd number of argument words, where upstream lets SP lose
# its alignment (docs/progress/Round3-aarch64-back.md). The assembly is compared
# also when the warnings differ (WARNINGS); MESSAGES are programs that both
# reject with different texts.
#
#   tests/aarch64-c-compare.sh (linux|macos) [FILE.c ...]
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
mkdir -p "$work/upstream" "$work/lean"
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

one() {
  local n flags file
  file="$(realpath "$1")"
  n="$(basename "$(dirname "$1")")-$(basename "$1" .c)"
  read -ra flags < <(echo $(options "$1") $FLAGS)
  set -- -conf "$conf" -stdlib "$CC/runtime" -I "$CC/runtime/include" \
    ${flags[@]+"${flags[@]}"} -S "$file" -o "$n.s"
  (cd "$work/upstream" && "$CC/ccomp" "$@") > "$work/upstream/$n.log" 2>&1
  local expected=$?
  (cd "$work/lean" && timeout "$TIMEOUT" "$LCC" "$@") > "$work/lean/$n.log" 2>&1
  local actual=$?
  if [ "$expected" -ne "$actual" ]; then
    echo "STATUS $n: $actual instead of $expected: $(tail -n 2 "$work/lean/$n.log" | cut -c-300 | tr '\n' ' ')"
  elif [ "$expected" -ne 0 ]; then
    if cmp -s "$work/upstream/$n.log" "$work/lean/$n.log"; then echo "rejected $n"; else echo "MESSAGES $n"; fi
  elif cmp -s "$work/upstream/$n.s" "$work/lean/$n.s"; then
    if cmp -s "$work/upstream/$n.log" "$work/lean/$n.log"; then echo "same $n"; else echo "WARNINGS $n"; fi
  else
    diff "$work/upstream/$n.s" "$work/lean/$n.s" > "$work/$n.diff"
    if ! grep '^[<>]' "$work/$n.diff" |
      grep -qvP '^. \t(sub\tsp, sp, #\d+|movz\tx16, #\d+, lsl #0|add\tx16, sp, #\d+|stp\tx15, x30, \[(sp|x16), #\d+\]|\.cfi_adjust_cfa_offset\t\d+)$'
    then echo "prologue $n"; return; fi
    echo "DIFF $n: $(grep -c '^[<>]' "$work/$n.diff") lines"
  fi
}
export -f one options

if [ $# -eq 0 ]; then
  set -- "$repo"/tests/c/*.c "$repo"/tests/aarch64-upstream/c/*.c
  if [ -n "${COMPCERT_ROOT:-}" ]; then
    set -- "$@" "$COMPCERT_ROOT"/test/{c,compression,raytracer,regression,spass}/*.c
  fi
fi
printf '%s\0' "$@" | xargs -0 -P "${JOBS:-4}" -I{} bash -c 'one "$1"' _ {} | sort > "$work/results"
grep -v '^same' "$work/results"
count() { grep -c "^$1" "$work/results"; }
echo "$system: $(count same) identical, $(count prologue) with another prologue, $(count DIFF) different," \
  "$(count WARNINGS) with the same assembly and other warnings, $(count STATUS) with another status," \
  "$(count rejected) rejected by both, $(count MESSAGES) rejected by both with other messages"
! grep -q '^[A-Z]' "$work/results"
