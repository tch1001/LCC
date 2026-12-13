#!/usr/bin/env bash
# Compare direct encoding against independent assembly of the GNU text path.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build LCC.PowerPC.TargetPrinter
tmp=$(mktemp -d .lake/build/ppc-asm.XXXXXX)
trap 'rm -rf "$tmp"' EXIT
lake env lean --run tests/PowerPCAsm.lean "$tmp/probe.s" "$tmp/direct.bin"
llvm-mc -triple powerpc-unknown-linux-gnu -filetype=obj "$tmp/probe.s" -o "$tmp/probe.o"
llvm-objcopy -O binary --only-section=.text "$tmp/probe.o" "$tmp/llvm.bin"
cmp "$tmp/direct.bin" "$tmp/llvm.bin"
printf 'PowerPC big-endian text matched LLVM (%s bytes)\n' "$(wc -c < "$tmp/direct.bin")"
