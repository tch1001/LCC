#!/usr/bin/env bash
# Build private AArch64 versions of upstream CompCert from a copy of its
# sources, with a hook that dumps the Linear program when LINEAR_DUMP is set.
#
#   COMPCERT_ROOT=... tests/aarch64-upstream/build.sh [OUTPUT_DIR]
#
# Needs OCaml, Menhir and a supported Rocq in PATH. $COMPCERT_ROOT is only read.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=${COMPCERT_ROOT:?set COMPCERT_ROOT to a CompCert 3.17 source tree}
out=${1:-$here/../../.lake/upstream}
mkdir -p "$out/conf"
out=$(cd "$out" && pwd)

for system in linux macos; do
  dir=$out/ccomp-$system
  if [ ! -x "$dir/ccomp" ]; then
    mkdir -p "$dir"
    (cd "$root" && git ls-files -z 2>/dev/null | tar --null -T - -cf -) | tar -C "$dir" -xf -
    (cd "$dir" && ./configure "aarch64-$system" && make depend && make -j"${JOBS:-4}" ccomp) \
      >"$out/build-$system.log" 2>&1
  fi
  python3 "$here/generate.py" "$dir/extraction" "$dir/backend/LinearDump.ml" \
    "$here/../AArch64Compare.lean"
  sed -i 's/(time "Mach generation" Stacking.transf_program)/(time "Mach generation" (fun p -> LinearDump.program p; Stacking.transf_program p))/' \
    "$dir/extraction/Compiler.ml"
  grep -q LinearDump "$dir/extraction/Compiler.ml"
  (cd "$dir" && make -f Makefile.extr depend && make -f Makefile.extr -j"${JOBS:-4}" ccomp) \
    >"$out/hook-$system.log" 2>&1
  # The host's C library headers serve both systems: only their declarations matter.
  sed -e 's/^prepro=.*/prepro=clang/' \
    -e 's,^prepro_options=.*,prepro_options=--target=aarch64-linux-gnu -isystem /usr/include/x86_64-linux-gnu -U__GNUC__ -U__clang__ -U__clang_major__ -U__clang_minor__ -U__SIZEOF_INT128__ -E,' \
    "$dir/compcert.ini" >"$out/conf/$system.ini"
done
echo "built $out/ccomp-linux/ccomp and $out/ccomp-macos/ccomp"
