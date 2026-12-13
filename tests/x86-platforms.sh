#!/usr/bin/env bash
# Exercise Csyntax generation, the real compiler and object relocations.
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d .lake/x86-platforms.XXXXXX)
trap 'rm -rf "$tmp"' EXIT
runner=()
if [[ -n "${LEAN_JOB:-}" ]]; then runner=("$LEAN_JOB"); fi
"${runner[@]}" lake build LCC.X86.PlatformSource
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

# The preprocessed source adapter accepts the ordinary frontend's LP64
# input, including pointers, long, structures, loops and indirect calls.
cat > "$tmp/test.c" <<'C'
struct pair { long left; long right; };
long plus(long a, long b) { return a + b; }
long times(long a, long b) { return a * b; }
long walk(struct pair *p, unsigned n, long (*combine)(long,long)) {
    long result = 0;
    unsigned k;
    for (k = 0; k < n; ++k)
        result += combine(p[k].left, p[k].right);
    return result;
}
struct pair elements[3] = {{3, 7}, {1, 6}, {2, 8}};
int main(void) {
    return (int)(walk(elements, 3, plus) + walk(elements, 3, times)
                 + sizeof(struct pair) + sizeof(void *));
}
C
gcc -E -P "$tmp/test.c" -o "$tmp/test.i"
compile_sysv() {
    "${runner[@]}" lake env lean --run tools/X86SysV.lean "$1" "$tmp/test.i"
}
compile_sysv amd64-linux > "$tmp/unit-linux.s"
compile_sysv x86_64-bsd > "$tmp/unit-bsd.s"
compile_sysv x86_64-macos > "$tmp/unit-macos.s"
cmp "$tmp/unit-linux.s" "$tmp/unit-bsd.s"
clang --target=x86_64-unknown-freebsd -c "$tmp/unit-bsd.s" -o "$tmp/unit-bsd.o"
clang --target=x86_64-apple-darwin -c "$tmp/unit-macos.s" -o "$tmp/unit-macos.o"
llvm-objdump -t "$tmp/unit-macos.o" | grep '_walk$'
gcc -no-pie "$tmp/unit-linux.s" -o "$tmp/unit"
gcc -no-pie "$tmp/test.c" -o "$tmp/ref"
for exe in unit ref; do
    status=0
    "$tmp/$exe" || status=$?
    test "$status" -eq 94
done
for target in x86_32-linux x86_64-cygwin; do
    status=0
    compile_sysv "$target" > "$tmp/reject.s" 2> "$tmp/reject.err" || status=$?
    test "$status" -eq 2
    test ! -s "$tmp/reject.s"
done
echo "LP64 source adapter compiled three SysV targets. Linux and GCC returned 94."
