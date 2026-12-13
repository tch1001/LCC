#!/usr/bin/env bash
# Exercise Csyntax generation, the real compiler and object relocations.
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d .lake/x86-platforms.XXXXXX)
trap 'rm -rf "$tmp"' EXIT
runner=()
if [[ -n "${LEAN_JOB:-}" ]]; then runner=("$LEAN_JOB"); fi
"${runner[@]}" lake build LCC.X86.PlatformCompiler
"${runner[@]}" lake env lean --run tests/X86Platforms.lean "$tmp"

clang --target=x86_64-apple-darwin -c "$tmp/macos.s" -o "$tmp/macos.o"
clang --target=x86_64-unknown-freebsd -c "$tmp/bsd.s" -o "$tmp/bsd.o"
file "$tmp/macos.o" | grep 'Mach-O 64-bit x86_64'
file "$tmp/bsd.o" | grep 'ELF 64-bit.*FreeBSD'
llvm-objdump -r "$tmp/macos.o" > "$tmp/relocs"
grep 'X86_64_RELOC_GOT_LOAD.*_bias' "$tmp/relocs"
grep 'X86_64_RELOC_BRANCH.*_adjust' "$tmp/relocs"

# Linux and BSD use the same SysV ABI. For this sample all emitted text
# should also agree. Execute the Linux object against a GCC-provided caller.
cmp "$tmp/linux.s" "$tmp/bsd.s"
cat > "$tmp/helpers.c" <<'C'
int bias = 9;
int adjust(int x) { return x * 2; }
C
gcc "$tmp/linux.s" "$tmp/helpers.c" -o "$tmp/check"
status=0
"$tmp/check" || status=$?
test "$status" -eq 38
echo "x86-64 SysV Linux execution and BSD/macOS cross-assembly passed."
