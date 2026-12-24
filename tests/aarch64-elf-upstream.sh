#!/usr/bin/env bash
# Run the programs of CompCert's own directories test/c and test/regression as
# static ELF files with tests/aarch64-elf.sh, which compares them with gcc.
#
#   CCOMP=... RUNTIME=... COMPCERT_ROOT=... tests/aarch64-elf-upstream.sh [FILE.c ...]
#
# Each program gets the library tests/aarch64-elf/include/more.h in front, and
# a `main` without parameters, which calls the program's with one argument: a
# `main` with parameters has no meaning in CompCert's semantics.
#
# With SOURCE=1 the raw texts go through tests/aarch64-executable.sh: the
# theorems speak of the C semantics of the text, not of a unit after Elab.
set -uo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
root=${COMPCERT_ROOT:?the directory with the sources of CompCert}
work=${WORK:-$repo/.lake/aarch64-elf-upstream}
mkdir -p "$work/c" "$work/Results"
cp "$root/test/c/Results/knucleotide-input.txt" "$work/Results"
[ $# -gt 0 ] || set -- "$root"/test/c/*.c "$root"/test/regression/*.c
files=()
for file in "$@"; do
  name=$(basename "$file" .c)
  grep -q '\bmain\b' "$file" || continue    # some are only for the compiler
  {
    echo '// FLAGS: -fstruct-passing -fpacked-structs -funstructured-switch -DARCH_aarch64 -DMODEL_default'
    echo '#ifdef START_H'
    echo '#include "more.h"'
    echo '#endif'
    if tr '\n' ' ' < "$file" | grep -qE '\bmain *\( *(int|argc)'; then
      echo '#define main program_main'
      echo "#include \"$(realpath "$file")\""
      echo '#undef main'
      echo 'int main(void) { static char name[] = "program"; static char *arguments[2] = { name, 0 }; return program_main(1, arguments); }'
    else
      echo "#include \"$(realpath "$file")\""
    fi
  } > "$work/c/$name.c"
  rm -f "$work/c/$name.in"
  [ "$name" != knucleotide ] || cp "$work/Results/knucleotide-input.txt" "$work/c/$name.in"
  files+=("$work/c/$name.c")
done
export REFERENCE=CompCert
if [ "${SOURCE:-0}" = 1 ]; then
  INCLUDES="$(realpath "$root/test/c") $(realpath "$root/test/regression")" LIBRARY=1 WORK=$work \
    exec "$repo/tests/aarch64-executable.sh" "${files[@]}"
fi
cd "$work" && HEAP=${HEAP:-0x1000000} WORK=$work "$repo/tests/aarch64-elf.sh" "${files[@]}"
