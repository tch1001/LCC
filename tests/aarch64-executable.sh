#!/usr/bin/env bash
# From raw C files to static ELF files for Linux on AArch64 with
# `Source.compileExecutable`: no assembler, linker or C library, and the output
# and the exit status of the file are proved. The files run in Unicorn, and
# output and status are compared with those that the theorem gives and with a
# native build.
#
#   lake build aarch64-source && tests/aarch64-executable.sh [FILE.c ...]
#
# The default is tests/aarch64-executable. The text that is compiled includes
# the file, and calls `exit` with the result of its main function.
set -uo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
run=${RUN:-$repo/.lake/build/bin/aarch64-source}
work=${WORK:-$repo/.lake/aarch64-executable}
CCOMP="$(realpath "${CCOMP:-$repo/../ccomp}")"
RUNTIME="$(realpath "${RUNTIME:-$repo/../runtime}")"
export CCOMP RUNTIME CCOMP_INCLUDE="$RUNTIME/include"
[ -x "$run" ] || { echo "no $run; run lake build aarch64-source" >&2; exit 2; }
[ $# -gt 0 ] || set -- "$repo"/tests/aarch64-executable/*.c
cd "$repo" || exit 2
programs=() bad=0
for file in "$@"; do
  name=$(basename "$file" .c)
  dir=$work/$name
  rm -rf "$dir" "$work/$name".*
  mkdir -p "$dir"
  cp "$file" "$dir/program.c"
  cat > "$dir/start.c" <<'EOF'
void exit(int status);
#define main program
#include "program.c"
#undef main
int main(void)
{
  exit(program());
  return 0;
}
EOF
  # shellcheck disable=SC2046
  timeout "${TIMEOUT:-900}" "$run" linux "$dir/start.c" --elf "$work/$name.elf" -I "$dir" \
    $(sed -n '1s|^// FLAGS: *||p' "$file") > "$work/$name.out" 2> "$dir/verdict"
  status=$?
  verdict=$(tail -n 1 "$dir/verdict")
  case $verdict in
    "executable "*)
      sed 's/^executable \([0-9]*\).*/\1/' <<< "$verdict" > "$work/$name.stack"
      echo "$status" > "$work/$name.status"
      echo "$name: $verdict"
      programs+=("$name=$file") ;;
    *) bad=$((bad + 1)); echo "$name: $verdict (status $status)" ;;
  esac
done
echo "${#programs[@]} programs accepted, $bad refused"
python3 "$repo/tests/aarch64-elf.py" "$work" "${programs[@]}" || bad=1
[ "$bad" -eq 0 ]
