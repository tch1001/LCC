#!/usr/bin/env bash
# Test of the premise about the loader (`Loaded` and `Booted` of
# LCC/X86/Binary/Calls/Loader.lean) against real processes: every program is
# compiled with lcc as PIE and as ET_EXEC, started under gdb with a random
# load bias and stopped at the first instruction of main. There the memory
# of the segments has to be what tests/binary-loaded.py computes from the
# file: tests/BinaryLoaded.lean prints what the Lean definition says, and
# the script compares. Needs gdb. Run at the repository root after building
# lcc and LCC.X86.Binary.Calls.Loader.
# usage: tests/binary-loaded.sh [NUMBER | FILE.c]...     default: all of tests/c
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
lcc=${LCC:-.lake/build/bin/lcc}
runtime=${RUNTIME:-../runtime}
command -v gdb > /dev/null || { echo "gdb is needed" >&2; exit 2; }
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

if [ $# = 0 ]; then set -- tests/c/*.c; fi
tests/lean-native.sh tests/BinaryLoaded.lean "$work/expected"
export EXPECTED="$work/expected"
images=()
for number in "$@"; do
  case $number in
    *.c) src=$number ;;
    *) src=$(ls tests/c/"$number"_*.c) ;;
  esac
  path="$work/${src##*/}"
  read -r -a flags <<< "$(sed -n 's,^// FLAGS: *,,p' "$src")"
  if ! "$lcc" -stdlib "$runtime" "${flags[@]}" -c "$src" -o "$path.o" 2> /dev/null; then
    echo "$src: not compiled"
    continue
  fi
  for model in -pie -no-pie; do
    "$lcc" -stdlib "$runtime" "$model" "$path.o" -o "$path$model"
    images+=("$path$model")
  done
done
[ ${#images[@]} != 0 ] || { echo "no image" >&2; exit 1; }
python3 -I tests/binary-loaded.py "${images[@]}"
# Control: the same comparison over all bytes has to find the loader's own data.
if python3 -I tests/binary-loaded.py --all "${images[0]}" > "$work/control"; then
  echo "control failed: no difference found over all bytes" >&2
  exit 1
fi
sed 's/^/control, all bytes: /' "$work/control"
echo "images: ${#images[@]}, all as the file says"
