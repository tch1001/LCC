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
# HEAP is the number of bytes for malloc (2 MB by default). With MALLOC=1 the
# memory comes from the `malloc` and `free` of the compiler instead, whose
# correctness is part of `Executable.executable_heap`.
#
# The default is tests/c, tests/aarch64-elf and its directory units. The small
# library of tests/aarch64-elf/include/start.h is compiled as part of each program,
# except for a directory: its C files are compiled one by one, and then linked.
set -uo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
run=${RUN:-$repo/.lake/build/bin/aarch64-elf}
work=${WORK:-$repo/.lake/aarch64-elf}
include=$repo/tests/aarch64-elf/include
[ -x "$run" ] || { echo "no $run; run lake build aarch64-elf" >&2; exit 2; }
mkdir -p "$work"
[ $# -gt 0 ] || set -- "$repo"/tests/c/*.c "$repo"/tests/aarch64-elf/*.c "$repo"/tests/aarch64-elf/units/*
ulimit -s unlimited 2>/dev/null || ulimit -s "$(ulimit -Hs)"
programs=() refused=0 unbounded=0
preprocess() {
  local out=$1
  shift
  # shellcheck disable=SC2086
  gcc -E -P -undef -nostdinc -D__COMPCERT__ -D__aarch64__ -D__linux__ -D__LP64__ -D__STDC_NO_ATOMICS__ ${HEAP:+-DHEAP=$HEAP} ${MALLOC:+-DNATIVE_HEAP} "$@" -I "$include" ${RUNTIME:+-I "$RUNTIME/include"} ${flags//-f*/} \
    -o "$out" "$work/$name.c"
}
for file in "$@"; do
  name=$(basename "$file" .c)
  rm -f "$work/$name".*
  units=()
  if [ -d "$file" ]; then
    flags=
    for unit in "$file"/*.c; do
      units+=("$work/$name.$(basename "$unit" .c).i")
      cp "$unit" "$work/$name.c"
      preprocess "${units[-1]}" -I "$file" || { echo "$unit: preprocessor"; continue 2; }
    done
  else
    flags=$(sed -n '1s|^// FLAGS: *||p' "$file")
    {
      echo '#include "start.h"'
      echo "#include \"$(realpath "$file")\""
    } > "$work/$name.c"
    units=("$work/$name.i")
    preprocess "${units[0]}" || { echo "$name: preprocessor"; continue; }
  fi
  [ ! -f "${file%.c}.in" ] || cp "${file%.c}.in" "$work/$name.in"
  # shellcheck disable=SC2086
  if message=$("$run" ${flags//-D*/} "${units[@]}" "$work/$name.elf" 2>&1); then
    sed 's/.*for \([0-9]*\) bytes of stack.*/\1/' <<< "$message" > "$work/$name.stack"
    sed 's/.*margin \([0-9]*\).*/\1/' <<< "$message" > "$work/$name.margin"
    case $message in *"with malloc"*) touch "$work/$name.heap" ;; esac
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
