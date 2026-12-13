#!/usr/bin/env bash
# Execute the standalone adapter's checked-main mode on IA32 and Win64.
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d .lake/x86-main.XXXXXX)
trap 'rm -rf "$tmp"' EXIT
runner=()
if [[ -n "${LEAN_JOB:-}" ]]; then runner=("$LEAN_JOB"); fi
"${runner[@]}" lake build LCC.X86.CheckedSource
"${runner[@]}" lake env lean tests/X86ScalarMain.lean
compile() { "${runner[@]}" lake env lean --run tools/X86Scalar.lean "$@"; }

cat > "$tmp/program.c" <<'C'
int twice(int x) { return x+x; }
int main(void) {
  return (int)((unsigned)((unsigned long long)4294967295u * 3u) + 45u);
}
C
gcc -E -P "$tmp/program.c" -o "$tmp/program.i"
for t in x86_32-linux x86_32-bsd x86_64-cygwin; do
    compile --checked-main "$t" "$tmp/program.i" > "$tmp/$t.s"
    compile "$t" "$tmp/program.i" > "$tmp/library.s"
    cmp "$tmp/$t.s" "$tmp/library.s"
done
clang --target=i386-unknown-freebsd -c "$tmp/x86_32-bsd.s" -o "$tmp/freebsd.o"
clang --target=x86_64-pc-cygwin -c "$tmp/x86_64-cygwin.s" -o "$tmp/cygwin.obj"

cat > "$tmp/start32.s" <<'ASM'
    .text
    .globl _start
_start:
    andl $-16, %esp
    call main
    movl %eax, %ebx
    movl $1, %eax
    int $0x80
    .section .note.GNU-stack,"",@progbits
ASM
cat > "$tmp/start64.s" <<'ASM'
    .text
    .globl _start
_start:
    andq $-16, %rsp
    subq $32, %rsp
    call main
    movl %eax, %edi
    movl $60, %eax
    syscall
    .section .note.GNU-stack,"",@progbits
ASM
gcc -m32 -nostdlib -no-pie "$tmp/start32.s" "$tmp/x86_32-linux.s" -o "$tmp/run32"
gcc -m64 -nostdlib -no-pie -Wl,-z,noexecstack "$tmp/start64.s" "$tmp/x86_64-cygwin.s" -o "$tmp/run64"
gcc "$tmp/program.c" -o "$tmp/ref"
for exe in ref run32 run64; do
    result=0
    "$tmp/$exe" || result=$?
    test "$result" -eq 42
done

echo 'int f(int x){return x;}' > "$tmp/library.i"
result=0
compile --checked-main x86_32-linux "$tmp/library.i" > "$tmp/reject.s" 2>"$tmp/reject.err" || result=$?
test "$result" -eq 2
test ! -s "$tmp/reject.s"
grep -q 'internal int main' "$tmp/reject.err"
echo "Checked-main output agrees with ordinary compilation. IA32 and Win64 harnesses and GCC returned 42."

# Reuse the same ABI harnesses for the raw-source integration checker.
if [[ "${1:-}" == "--source" ]]; then
  echo '#define BASE 40' > "$tmp/raw.c"
  echo 'int main(void) { return BASE + 2; }' >> "$tmp/raw.c"
  for t in x86_32-linux x86_32-bsd x86_64-cygwin; do
    "${runner[@]}" lake env lean --run tools/CheckSource.lean scalar "$t" "$tmp/raw.c" > "$tmp/$t.s"
  done
  clang --target=i386-unknown-freebsd -c "$tmp/x86_32-bsd.s" -o "$tmp/freebsd.o"
  clang --target=x86_64-pc-cygwin -c "$tmp/x86_64-cygwin.s" -o "$tmp/cygwin.obj"
  gcc -m32 -nostdlib -no-pie "$tmp/start32.s" "$tmp/x86_32-linux.s" -o "$tmp/raw32"
  gcc -m64 -nostdlib -no-pie -Wl,-z,noexecstack "$tmp/start64.s" "$tmp/x86_64-cygwin.s" -o "$tmp/raw64"
  for exe in raw32 raw64; do
    result=0
    "$tmp/$exe" || result=$?
    test "$result" -eq 42
  done
  echo 'Checked raw C scalar listings assembled for IA32 Linux, BSD and Win64. Both ABI harnesses returned 42.'
fi
