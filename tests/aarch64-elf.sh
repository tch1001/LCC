#!/usr/bin/env bash
# Compile C programs to static ELF files for Linux on AArch64 with
# `Executable.transf_c_executable`, without assembler, linker or C library, run
# them in Unicorn and compare with a native build by gcc.
#
#   lake build aarch64-elf && CCOMP=... RUNTIME=... tests/aarch64-elf.sh [FILE.c ...]
#
# Programs without a static bound for the stack get a megabyte. With STACKS set
# to some numbers of bytes, all programs run with stacks of these sizes too, and
# have to do the same or fault (tests/aarch64-overflow.py).
#
# The default is tests/c and tests/aarch64-elf. The small library of
# tests/aarch64-elf/include/start.h is compiled as part of each program.
set -uo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
run=${RUN:-$repo/.lake/build/bin/aarch64-elf}
work=${WORK:-$repo/.lake/aarch64-elf}
include=$repo/tests/aarch64-elf/include
[ -x "$run" ] || { echo "no $run; run lake build aarch64-elf" >&2; exit 2; }
mkdir -p "$work"
[ $# -gt 0 ] || set -- "$repo"/tests/c/*.c "$repo"/tests/aarch64-elf/*.c
ulimit -s unlimited 2>/dev/null || ulimit -s "$(ulimit -Hs)"
programs=() refused=0 unbounded=0
for file in "$@"; do
  name=$(basename "$file" .c)
  flags=$(sed -n '1s|^// FLAGS: *||p' "$file")
  rm -f "$work/$name".*
  {
    echo '#include "start.h"'
    echo "#include \"$(realpath "$file")\""
  } > "$work/$name.c"
  [ ! -f "${file%.c}.in" ] || cp "${file%.c}.in" "$work/$name.in"
  # shellcheck disable=SC2086
  gcc -E -P -undef -nostdinc -D__COMPCERT__ -D__aarch64__ -D__linux__ -D__LP64__ -D__STDC_NO_ATOMICS__ -I "$include" ${RUNTIME:+-I "$RUNTIME/include"} ${flags//-f*/} \
    -o "$work/$name.i" "$work/$name.c" || { echo "$name: preprocessor"; continue; }
  # shellcheck disable=SC2086
  if message=$("$run" ${flags//-D*/} "$work/$name.i" "$work/$name.elf" 2>&1); then
    sed 's/.*for \([0-9]*\) bytes of stack.*/\1/' <<< "$message" > "$work/$name.stack"
    sed 's/.*margin \([0-9]*\).*/\1/' <<< "$message" > "$work/$name.margin"
    programs+=("$name=$file")
    case $message in *"no static bound"*) unbounded=$((unbounded + 1)) ;; esac
  else
    refused=$((refused + 1))
    echo "$name: refused: ${message:0:300}"
  fi
done
echo "${#programs[@]} programs compiled, $unbounded of them without a static bound for the stack, $refused refused"
python3 "$repo/tests/aarch64-elf.py" "$work" "${programs[@]}"
agree=$?
[ -z "${STACKS:-}" ] || python3 "$repo/tests/aarch64-overflow.py" "$work" "$STACKS" "${programs[@]}" || agree=1
exit $agree
