#!/usr/bin/env bash
# The measures of tests/aarch64-front-coverage.sh for any set of C files, such
# as the programs of GCC's gcc.c-torture/execute: how many of them lcc-aarch64
# compiles as upstream CompCert does, which theorem of ExpandedCompiler covers
# each, and how many have the theorems from the raw text to a process on Linux.
#
#   UPSTREAM=<dir> COMPCERT_ROOT=<compcert> CCOMP=<x86-64 ccomp> RUNTIME=<its runtime> \
#     tests/aarch64-corpus.sh FILE.c ...
#
#   compared   tests/aarch64-c-compare.sh for Linux and macOS: assembly text
#              and messages against the reference ccomp of UPSTREAM
#   expanded   aarch64-run linux -coverage on the preprocessed file
#   text       the raw text with the library tests/aarch64-elf/include/more.h
#              in front, as tests/aarch64-elf-upstream.sh makes it, through
#              tests/aarch64-executable.sh with LIBRARY=1 MALLOC=1: the
#              compilers of translateExecutable and translateAny, and the
#              files run in the emulator against a native build by gcc, for
#              which signed arithmetic wraps as in CompCert's semantics
#
# Needs lake build lcc-aarch64 aarch64-run aarch64-source. WORK is the
# directory for the outputs (default .lake/aarch64-corpus), JOBS the number of
# files at a time (default 6), LIMIT the seconds for a run (default 20).
# The status is 1 if a file is compiled to other assembly than upstream's, or
# if an executable file does something else than the native build.
set -uo pipefail
repo=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
[ $# -gt 0 ] || { echo "usage: tests/aarch64-corpus.sh FILE.c ..." >&2; exit 2; }
UP="${UPSTREAM:-$repo/.lake/upstream}"
work=${WORK:-$repo/.lake/aarch64-corpus}
bin=$repo/.lake/build/bin
export JOBS=${JOBS:-6} LIMIT=${LIMIT:-20}
for exe in lcc-aarch64 aarch64-run aarch64-source; do
  [ -x "$bin/$exe" ] || { echo "no $bin/$exe; run lake build $exe" >&2; exit 2; }
done
rm -rf "$work"
mkdir -p "$work/expanded" "$work/texts"
bad=0

# compared
for system in linux macos; do
  UPSTREAM=$UP TIMEOUT=60 "$repo/tests/aarch64-c-compare.sh" "$system" "$@" > "$work/$system.log" 2>&1
  grep -E '^(DIFF|STATUS) ' "$work/$system.log" | cut -c-200
  ! grep -q '^DIFF ' "$work/$system.log" || bad=1
  tail -n 1 "$work/$system.log"
done

# expanded
expanded() {
  local file name dir
  file=$(realpath "$1"); name=$(basename "$1" .c); dir=$work/expanded/$name
  mkdir -p "$dir"
  cd "$dir" || return
  if "$bin/lcc-aarch64" -conf "$conf" -I "$include" -S "$file" -o "$name.s" > log 2>&1 &&
     "$bin/lcc-aarch64" -conf "$conf" -I "$include" -E "$file" -o "$name.i" >> log 2>&1; then
    echo "$name: $(timeout 300 "$bin/aarch64-run" linux -coverage "$name.i" 2>&1 | tail -n 1)"
  else echo "$name: rejected"; fi
  rm -rf "$dir"
}
export -f expanded
export bin work conf="$UP/conf/linux.ini" include="$UP/ccomp-linux/runtime/include"
printf '%s\0' "$@" | xargs -0 -P "$JOBS" -I{} bash -c 'expanded "$1"' _ {} | sort > "$work/expanded.txt"
count() { grep -cE "$1" "$2"; }
echo "expanded assembly: $(count ': covered, [0-9]+ bytes of stack$' "$work/expanded.txt") with a static stack bound," \
  "$(count ': covered, no static stack bound$' "$work/expanded.txt") with the premise FitsStack," \
  "$(count ': not covered' "$work/expanded.txt") not covered," \
  "$(count ': rejected$' "$work/expanded.txt") not compiled"
grep ': not covered' "$work/expanded.txt" | sed 's/^[^:]*: not covered: //' | sort | uniq -c | sort -rn | sed 's/^/  not covered:/'

# text
includes=()
for file in "$@"; do
  name=$(basename "$file" .c)
  includes+=("$(dirname "$(realpath "$file")")")
  grep -q '\bmain\b' "$file" || continue
  {
    echo '// FLAGS: -fstruct-passing -fpacked-structs -funstructured-switch'
    echo '#ifdef START_H'
    echo '#include "more.h"'
    echo '#else'
    echo '#pragma GCC optimize ("wrapv")'
    echo '#endif'
    if tr '\n' ' ' < "$file" | grep -qE '\bmain *\( *(int|argc)'; then
      echo '#define main program_main'
      echo "#include \"$(realpath "$file")\""
      echo '#undef main'
      echo 'int main(void) { static char name[] = "program"; static char *arguments[2] = { name, 0 }; return program_main(1, arguments); }'
    else
      echo "#include \"$(realpath "$file")\""
    fi
  } > "$work/texts/$name.c"
done
INCLUDES=$(printf '%s\n' "${includes[@]}" | sort -u | tr '\n' ' ') LIBRARY=1 MALLOC=1 TIMEOUT=120 WORK="$work/text" \
  "$repo/tests/aarch64-executable.sh" "$work"/texts/*.c > "$work/text.log" 2>&1
verdicts="$work/text/verdicts"
echo "raw text: $(count ': translated [0-9]+(, with malloc)?$' "$verdicts") with the process theorem and a static stack bound," \
  "$(count ': translated [0-9]+(, with malloc)?, or a fault, margin [0-9]+$' "$verdicts") for any stack," \
  "$(count ': refused' "$verdicts") refused"
grep ': refused' "$verdicts" | sed -E 's/^[^:]*: refused: //; s/ \(status [0-9]+\)$//; s/^(Elab|C2C|C-to-C passes|functions without code): .*/\1/' |
  sort | uniq -c | sort -rn | sed 's/^/  refused:/'
grep -E ': expected |^     got |uncaught exception' "$work/text.log" | cut -c-200
grep -E '^[0-9]+ executable files agree|^with stacks of ' "$work/text.log"
grep -qE '^[0-9]+ executable files agree with gcc, [0-9]+ with x86-64 CompCert, 0 do not$' "$work/text.log" || bad=1
! grep -E '^with stacks of ' "$work/text.log" | grep -qv ', 0 programs differ$' || bad=1
exit "$bad"
