#!/usr/bin/env bash
# From raw C files to static ELF files for Linux on AArch64 with
# `Source.compileExecutable`: no assembler, linker or C library, and the output
# and the exit status of the file are proved. The files run in Unicorn, and
# output and status are compared with those that the theorem gives and with a
# native build.
#
#   lake build aarch64-source && tests/aarch64-executable.sh [FILE.c ...]
#
# The default is tests/aarch64-executable. The programs in its directory `long`
# are compiled with `Source.translateExecutable`, without a run of the source,
# so that nobody knows their output before. STATIC=1 does this for all.
#
# With LIBRARY=1 the default is tests/c, and the text includes the C library of
# tests/aarch64-elf/include/start.h, such as printf and malloc, and then the
# program. No run of the source. tests/aarch64-executable.txt lists the
# programs that are accepted. Two of them convert numbers that are too large to
# int. C leaves this undefined and the processors differ, so nothing is
# compared.
#
#   JOBS=<n>         compilations in parallel (default 4)
#   INCLUDES=<dirs>  more directories for #include
#   HEAP=<bytes>     memory for malloc, a decimal number (default 2 megabytes)
#   MALLOC=1         memory from the malloc of the compiler instead, whose
#                    correctness is part of the theorem
set -uo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
export run=${RUN:-$repo/.lake/build/bin/aarch64-source}
export work=${WORK:-$repo/.lake/aarch64-executable}
CCOMP="$(realpath "${CCOMP:-$repo/../ccomp}")"
RUNTIME="$(realpath "${RUNTIME:-$repo/../runtime}")"
export CCOMP RUNTIME CCOMP_INCLUDE="$RUNTIME/include" LIBRARY=${LIBRARY:-0} STATIC=${STATIC:-0} TIMEOUT=${TIMEOUT:-900} HEAP MALLOC INCLUDES
export include=$repo/tests/aarch64-elf/include
[ -x "$run" ] || { echo "no $run; run lake build aarch64-source" >&2; exit 2; }
all=0
if [ $# -eq 0 ]; then
  if [ "$LIBRARY" = 1 ]; then all=1; set -- "$repo"/tests/c/*.c
  else set -- "$repo"/tests/aarch64-executable/{,long/}*.c; fi
fi
cd "$repo" || exit 2
mkdir -p "$work"

compile() {
  local file=$1 text name dir static= flags options=() status verdict
  name=$(basename "$file" .c)
  dir=$work/$name
  rm -rf "$dir" "$work/$name".*
  mkdir -p "$dir"
  cp "$file" "$dir/program.c"
  [ ! -f "${file%.c}.in" ] || cp "${file%.c}.in" "$work/$name.in"
  flags=$(sed -n '1s|^// FLAGS: *||p' "$file")
  if [ "$LIBRARY" = 1 ]; then
    text=$dir/start.c
    printf '#include "start.h"\n#include "program.c"\n' > "$text"
    options=(-I "$include" -I "$dir")
    for d in ${INCLUDES:-}; do options+=(-I "$d"); done
    static=--static
  else
    text=$dir/program.c
    options=(-I "$dir")
    case $STATIC$file in 0*/long/*|1*) static=--static ;; esac
  fi
  # shellcheck disable=SC2086
  timeout "$TIMEOUT" "$run" linux "$text" --elf "$work/$name.elf" $static "${options[@]}" \
    ${HEAP:+-DHEAP=$HEAP} ${MALLOC:+-DNATIVE_HEAP} $flags > "$work/$name.out" 2> "$dir/verdict"
  status=$?
  verdict=$(tail -n 1 "$dir/verdict")
  case $verdict in
    "executable "*|"translated "*)
      sed 's/^[a-z]* \([0-9]*\).*/\1/' <<< "$verdict" > "$work/$name.stack"
      [ -n "$static" ] || echo "$status" > "$work/$name.status"
      case $verdict in *margin*) echo "${verdict##*margin }" > "$work/$name.margin" ;; esac
      case $verdict in *"with malloc"*) touch "$work/$name.heap" ;; esac
      echo "$name: $verdict" ;;
    *) echo "$name: $verdict (status $status)" ;;
  esac
}
export -f compile

programs=() bad=0
printf '%s\0' "$@" | xargs -0 -P "${JOBS:-4}" -I{} bash -c 'compile "$1"' _ {} | tee "$work/verdicts"
for file in "$@"; do
  name=$(basename "$file" .c)
  if [ -f "$work/$name.stack" ]; then programs+=("$name=$file"); else bad=$((bad + 1)); fi
done
echo "${#programs[@]} programs accepted, $bad refused"
if [ "$all" = 1 ]; then
  bad=0
  diff "$repo/tests/aarch64-executable.txt" <(printf '%s\n' "${programs[@]%%=*}") ||
    { echo "tests/aarch64-executable.txt has other programs"; bad=1; }
fi
defined=()
for item in "${programs[@]}"; do
  case $LIBRARY${item%%=*} in
    147_spectralnorm|157_floatconv) echo "${item%%=*}: undefined conversion, not compared" ;;
    *) defined+=("$item") ;;
  esac
done
python3 "$repo/tests/aarch64-elf.py" "$work" "${defined[@]}" || bad=1
# Programs for any stack, with little of it.
free=()
for item in "${programs[@]}"; do
  [ ! -f "$work/${item%%=*}.margin" ] || free+=("$item")
done
[ ${#free[@]} -eq 0 ] || python3 "$repo/tests/aarch64-overflow.py" "$work" "${STACKS:-4096 65536}" "${free[@]}" || bad=1
[ "$bad" -eq 0 ]
