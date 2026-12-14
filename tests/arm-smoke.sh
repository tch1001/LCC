#!/usr/bin/env bash
# Exercise ARM Mach codegen, expansion, GNU emission, assembly and ELF
# execution. Requires Clang/LLD 19+, Python 3, pyelftools and Unicorn 2.
set -euo pipefail
cd "$(dirname "$0")/.."
clang=${ARM_CLANG:-clang}
lld=${ARM_LLD:-ld.lld-19}
python=${ARM_PYTHON:-python3}
wrapper=()
if [[ -n ${LEAN_JOB:-} ]]; then wrapper=("$LEAN_JOB"); fi
"${wrapper[@]}" lake build LCC.ARM.LinearBackend LCC.ARM.CoreExample
dir=$(mktemp -d "$PWD/.lake/arm-smoke.XXXXXXXX")
trap 'rm -rf -- "$dir"' EXIT
export TMPDIR="$dir"
"${wrapper[@]}" lake env lean --run tests/ARMEmit.lean "$dir"
for source in "$dir"/*.s; do
  stem=${source%.s}
  name=${stem##*/}
  IFS=_ read -r arch model mode abi <<<"$name"
  target=$arch
  if [[ "$model" == armv7-m ]]; then
    if [[ "$arch" == arm ]]; then target=thumbv7m; else target=thumbebv7m; fi
  fi
  # Classic ARMv6 uses BE32 here. The Thumb2 targets use BE8, with
  # little-endian instructions and big-endian literal pools and data.
  options=()
  if [[ "$arch" == armeb && "$model" != armv6 ]]; then options+=(--be8); fi
  "$clang" --target="$target-none-eabi" -march="$model" -c "$source" -o "$stem.o"
  "$lld" "${options[@]}" --threads=1 -e main "$stem.o" -o "$stem.elf"
done
"$python" tests/arm-emulate.py "$dir"
