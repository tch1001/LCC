#!/usr/bin/env bash
# Build a private ARM version of upstream CompCert from a copy of its sources,
# for tests/arm-upstream.py. One binary serves all targets, because the model,
# the calling convention and the byte order are in its configuration file.
#
#   COMPCERT_ROOT=... tests/arm-upstream.sh
#
# Needs OCaml, Menhir and a supported Rocq in PATH. $COMPCERT_ROOT is only read.
set -euo pipefail
root=${COMPCERT_ROOT:?set COMPCERT_ROOT to a CompCert 3.17 source tree}
out=$(cd "$(dirname "$0")/.." && pwd)/.lake/upstream
dir=$out/ccomp-armv7a-eabihf
if [ ! -x "$dir/ccomp" ]; then
  mkdir -p "$dir"
  (cd "$root" && git ls-files -z | tar --null -T - -cf -) | tar -C "$dir" -xf -
  (cd "$dir" && ./configure armv7a-eabihf && make depend && make -j"${JOBS:-4}" ccomp) >"$out/build-arm.log" 2>&1
fi
echo "built $dir/ccomp"
