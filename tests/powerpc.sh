#!/usr/bin/env bash
# Run after "lake build LCC.PowerPC LCC.Driver.FrontendHook".
# Add --qemu to exercise all instruction subsets with qemu-ppc and qemu-ppc64.
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ $# -gt 1 || ( $# -eq 1 && $1 != --qemu ) ]]; then
  printf 'usage: %s [--qemu]\n' "$0" >&2
  exit 2
fi
lake env lean tests/PowerPC.lean
lake env lean --run tests/PowerPCBackend.lean | python3 tests/powerpc-execute.py --section "$@"
bash tests/powerpc-asm.sh
lake env lean --run tests/PowerPCC.lean | python3 tests/powerpc-execute.py "$@"
lake env lean --run tests/PowerPCFloat.lean | python3 tests/powerpc-execute.py --float "$@"
lake env lean --run tests/PowerPCMemory.lean | python3 tests/powerpc-execute.py --load "$@"
