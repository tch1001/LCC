#!/usr/bin/env bash
# Which C programs become an executable file for Linux on AArch64 about whose
# process a theorem speaks, and by which theorem. Nothing is run: a program
# counts when the checks of the theorem's function succeed.
#
#   lake build aarch64-source aarch64-elf && tests/aarch64-coverage.sh [FILE.c ...]
#
# The default is tests/c. The text is the small C library of
# tests/aarch64-elf/include/start.h (printf and the like, with the malloc of the
# compiler) and then the program. For each program the first of these that
# accepts it:
#
#   text, static bound   Source.translateExecutable or translateHeapExecutable:
#                        from the raw text, and the call graph bounds the stack
#   text, any stack      Source.translateAny or translateHeapAny: from the raw
#                        text; the process may fault below its stack
#   text, with a run     Source.compileExecutable or compileHeapExecutable: only
#                        after an evaluation of the text
#   C, static bound      Executable.transf_c_executable or transf_c_heap, from
#   C, any stack         the CompCert C program that gcc -E, the parser and the
#                        elaborator make of the text; these three are outside
#                        the theorem. If the program has volatile global
#                        variables, the theorem speaks of the program in which
#                        they are ordinary memory (Executable.hosted).
#   refused              no file
#
# Prints one line for each program, with the reason of every refusal on the
# way, and then the numbers of each class. WORK/coverage.tsv has the lines.
#
#   JOBS=<n>     compilations in parallel (default 4)
#   TIMEOUT=<s>  seconds for one compilation (default 900)
set -uo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
export source=${SOURCE:-$repo/.lake/build/bin/aarch64-source}
export elf=${ELF:-$repo/.lake/build/bin/aarch64-elf}
export work=${WORK:-$repo/.lake/aarch64-coverage}
CCOMP="$(realpath "${CCOMP:-$repo/../ccomp}")"
RUNTIME="$(realpath "${RUNTIME:-$repo/../runtime}")"
export CCOMP RUNTIME CCOMP_INCLUDE="$RUNTIME/include" TIMEOUT=${TIMEOUT:-900}
export include=$repo/tests/aarch64-elf/include
for tool in "$source" "$elf"; do
  [ -x "$tool" ] || { echo "no $tool; run lake build aarch64-source aarch64-elf" >&2; exit 2; }
done
[ $# -gt 0 ] || set -- "$repo"/tests/c/*.c
cd "$repo" || exit 2
mkdir -p "$work"
ulimit -s unlimited 2>/dev/null || ulimit -s "$(ulimit -Hs)"

classify() {
  local file=$1 name dir flags static run message
  name=$(basename "$file" .c)
  dir=$work/$name
  rm -rf "$dir"
  mkdir -p "$dir"
  cp "$file" "$dir/program.c"
  printf '#include "start.h"\n#include "program.c"\n' > "$dir/start.c"
  flags=$(sed -n '1s|^// FLAGS: *||p' "$file")
  # shellcheck disable=SC2086
  static=$(timeout "$TIMEOUT" "$source" linux "$dir/start.c" --elf "$dir/text.elf" --static -I "$include" -I "$dir" \
    -DNATIVE_HEAP $flags 2>&1 > /dev/null | tail -n 1)
  case $static in
    "translated "*", or a fault"*) printf '%s\ttext, any stack\t%s\n' "$name" "$static"; return ;;
    "translated "*) printf '%s\ttext, static bound\t%s\n' "$name" "$static"; return ;;
  esac
  # shellcheck disable=SC2086
  run=$(timeout "$TIMEOUT" "$source" linux "$dir/start.c" --elf "$dir/run.elf" -I "$include" -I "$dir" \
    -DNATIVE_HEAP $flags 2>&1 > /dev/null | tail -n 1)
  case $run in
    "executable "*) printf '%s\ttext, with a run\t%s; without a run: %s\n' "$name" "$run" "$static"; return ;;
  esac
  # shellcheck disable=SC2086
  if ! message=$(gcc -E -P -undef -nostdinc -D__COMPCERT__ -D__aarch64__ -D__linux__ -D__LP64__ -D__STDC_NO_ATOMICS__ \
      -DNATIVE_HEAP -I "$include" -I "$RUNTIME/include" ${flags//-f*/} -o "$dir/program.i" "$dir/start.c" 2>&1); then
    printf '%s\trefused\tthe text: %s; gcc -E: %s\n' "$name" "$static" "${message:0:200}"
  elif message=$(timeout "$TIMEOUT" "$elf" ${flags//-D*/} "$dir/program.i" "$dir/c.elf" 2>&1); then
    case $message in
      *"no static bound"*) printf '%s\tC, any stack\t%s; the text: %s\n' "$name" "$message" "$static" ;;
      *) printf '%s\tC, static bound\t%s; the text: %s\n' "$name" "$message" "$static" ;;
    esac
  else
    printf '%s\trefused\t%s; the text: %s\n' "$name" "${message:0:200}" "$static"
  fi
}
export -f classify

printf '%s\0' "$@" | xargs -0 -P "${JOBS:-4}" -I{} bash -c 'classify "$1"' _ {} | sort > "$work/coverage.tsv"
cat "$work/coverage.tsv"
echo
echo "$# programs"
for class in "text, static bound" "text, any stack" "text, with a run" "C, static bound" "C, any stack" refused; do
  awk -F '\t' -v class="$class" '$2 == class { n++; if ($3 ~ /with malloc/) heap++; if ($3 ~ /volatile global/) hosted++ }
    END { printf "%3d  %s%s%s\n", n, class, heap ? " (" heap " of them with malloc)" : "",
          hosted ? " (" hosted " of them with volatile global variables as memory)" : "" }' "$work/coverage.tsv"
done
# Why the text is not accepted, and why there is no file: the pass that refuses.
echo "the text is refused by:"
awk -F '\t' '$2 ~ /^C,|^refused/ { sub(/.*the text: refused: /, "", $3); sub(/:.*/, "", $3); print "     " $3 }' \
  "$work/coverage.tsv" | sort | uniq -c
echo "no file from the C program either:"
awk -F '\t' '$2 == "refused" { sub(/; the text.*/, "", $3); print "     " $3 }' "$work/coverage.tsv" | sort | uniq -c
[ "$(wc -l < "$work/coverage.tsv")" -eq $# ]
