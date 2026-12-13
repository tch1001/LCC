#!/usr/bin/env bash
# Linux IA32 hardware and GCC ABI comparison. Does not require 32-bit libc.
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d .lake/ia32.XXXXXX)
trap 'rm -rf "$tmp"' EXIT
runner=()
if [[ -n "${LEAN_JOB:-}" ]]; then runner=("$LEAN_JOB"); fi
"${runner[@]}" lake build LCC.X86_32.LowerProof LCC.X86_32.Print
"${runner[@]}" lake env lean --run tests/X86_32Code.lean "$tmp/lcc.s"

cat > "$tmp/caller.c" <<'C'
typedef unsigned U;
typedef unsigned long long W;
extern U lcc_i(U, U, U);
extern float lcc_s(float, W, float, float);
extern double lcc_d(U, double, double, double);
extern W lcc_arg(U, double, W);
extern W lcc_const(void);

static U bits32(float x) {
    union { float f; U u; } t = {x};
    return t.u;
}
static W bits64(double x) {
    union { double d; W u; } t = {x};
    return t.u;
}

int check(void) {
    U a = 0, b = 0xffffffffu;
    for (U n = 0; n != 4096; ++n) {
        a = a * 1664525u + 1013904223u;
        b = b * 22695477u + 1;
        U c = a ^ (b << 3);
        W w = ((W)b << 32) | a;
        if (lcc_i(a,b,c) != ((a*b - (c + 0x80000001u)) ^ ((a & 0x0f0f0f0fu) | b)))
            return 1;
        float x = (float)(int)a;
        float y = (float)(b & 255u);
        float z = (float)(n + 256);
        if (bits32(lcc_s(x,w,y,z)) != bits32((x*y + 11.0f)/(z-y)))
            return 2;
        double p = (double)(int)b, q = (double)(int)a, r = (double)n + 0.5;
        if (bits64(lcc_d(c,p,q,r)) != bits64((p*q - 7.0)/(q+r)))
            return 3;
        if (lcc_arg(c,p,w) != w)
            return 4;
        if (lcc_const() != 0x80000000ffffffffULL)
            return 5;
    }
    return 0;
}
C

cat > "$tmp/start.s" <<'ASM'
    .text
    .globl _start
_start:
    andl $-16, %esp
    call check
    movl %eax, %ebx
    movl $1, %eax
    int $0x80
    .section .note.GNU-stack,"",@progbits
ASM

gcc -m32 -c "$tmp/lcc.s" -o "$tmp/lcc.o"
gcc -m32 -c "$tmp/start.s" -o "$tmp/start.o"
gcc -m32 -msse2 -mfpmath=sse -fno-pie -ffreestanding -fno-stack-protector -O2 -c "$tmp/caller.c" -o "$tmp/caller.o"
ld -m elf_i386 "$tmp/start.o" "$tmp/caller.o" "$tmp/lcc.o" -o "$tmp/test"
"$tmp/test"
echo "IA32 native differential passed for 5 functions on 4096 input vectors."
