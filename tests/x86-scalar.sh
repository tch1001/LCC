#!/usr/bin/env bash
# Compile the same parsed, layout-independent scalar functions for all six
# x86 configurations and compare the Linux binaries against GCC.
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d .lake/scalar.XXXXXX)
trap 'rm -rf "$tmp"' EXIT
runner=()
if [[ -n "${LEAN_JOB:-}" ]]; then runner=("$LEAN_JOB"); fi
"${runner[@]}" lake build LCC.X86.ScalarSource
cat > "$tmp/unit.c" <<'C'
unsigned f(unsigned x, unsigned y, unsigned z) { return x*y + (z ^ 123456u); }
double g(int n, double a, double b, double c) { return (a - b*c) / (b+1.25); }
float h(float x, long long n, float y) { return x*y - 2.25f; }
long long j(int x, double y, long long z) { return z; }
C
gcc -m32 -E -P "$tmp/unit.c" -o "$tmp/unit.i"
"${runner[@]}" lake env lean --run tests/X86Scalar.lean "$tmp"
"${runner[@]}" lake env lean --run tools/X86Scalar.lean i386-linux "$tmp/unit.i" > "$tmp/alias.s"
cmp "$tmp/alias.s" "$tmp/x86_32-linux.s"

clang --target=i386-unknown-freebsd -c "$tmp/x86_32-bsd.s" -o "$tmp/bsd32.o"
clang --target=x86_64-unknown-freebsd -c "$tmp/x86_64-bsd.s" -o "$tmp/bsd64.o"
clang --target=x86_64-apple-darwin -c "$tmp/x86_64-macos.s" -o "$tmp/darwin.o"
clang --target=x86_64-pc-cygwin -c "$tmp/x86_64-cygwin.s" -o "$tmp/cygwin.obj"
file "$tmp/bsd32.o" | grep 'ELF 32-bit.*FreeBSD'
file "$tmp/bsd64.o" | grep 'ELF 64-bit.*FreeBSD'
file "$tmp/darwin.o" | grep 'Mach-O 64-bit x86_64'
file "$tmp/cygwin.obj" | grep -i 'amd64 COFF'

cat > "$tmp/test.c" <<'C'
typedef unsigned U;
typedef unsigned long long W;
#ifdef CYGWIN_ABI
#define ABI __attribute__((ms_abi))
#else
#define ABI
#endif
extern ABI U f(U, U, U);
extern ABI double g(int, double, double, double);
extern ABI float h(float, long long, float);
extern ABI long long j(int, double, long long);
extern U gcc_f(U, U, U);
extern double gcc_g(int, double, double, double);
extern float gcc_h(float, long long, float);
extern long long gcc_j(int, double, long long);
static U bits32(float x) { union {float f; U u;} b = {x}; return b.u; }
static W bits64(double x) { union {double f; W u;} b = {x}; return b.u; }
int main(void) {
    U a = 0, b = 0xffffffffu;
    for (U n = 0; n != 2048; ++n) {
        a = a * 1664525u + 1013904223u;
        b = b * 22695477u + 1;
        long long k = (long long)(((W)a << 32) | b);
        double r = (double)n + 0.5;
        if (f(a,b,n) != gcc_f(a,b,n)) return 1;
        if (bits64(g(n,a,b,r)) != bits64(gcc_g(n,a,b,r))) return 2;
        if (bits32(h(a,k,b)) != bits32(gcc_h(a,k,b))) return 3;
        if (j(n,r,k) != gcc_j(n,r,k)) return 4;
    }
    return 0;
}
C

cat > "$tmp/start.s" <<'ASM'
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

for bits in 32 64; do
    flags=(-m"$bits" -O2 -msse2 -mfpmath=sse -ffp-contract=off -fno-pie -ffreestanding -fno-stack-protector)
    gcc "${flags[@]}" -Df=gcc_f -Dg=gcc_g -Dh=gcc_h -Dj=gcc_j -c "$tmp/unit.c" -o "$tmp/ref.o"
    gcc "${flags[@]}" -c "$tmp/test.c" -o "$tmp/test.o"
    gcc -m"$bits" -c "$tmp/x86_${bits}-linux.s" -o "$tmp/lcc.o"
    if [[ $bits == 32 ]]; then
        gcc -m32 -c "$tmp/start.s" -o "$tmp/start.o"
        ld -m elf_i386 "$tmp/start.o" "$tmp/test.o" "$tmp/lcc.o" "$tmp/ref.o" -o "$tmp/run"
    else
        gcc -no-pie "$tmp/test.o" "$tmp/lcc.o" "$tmp/ref.o" -o "$tmp/run"
    fi
    "$tmp/run"
done
gcc "${flags[@]}" -no-pie -DCYGWIN_ABI -Wl,-z,noexecstack "$tmp/test.c" "$tmp/x86_64-cygwin.s" "$tmp/ref.o" -o "$tmp/check_win"
"$tmp/check_win"
echo "Parsed C -> all six x86 object formats. Linux IA32, SysV and Win64 calling conventions agree with GCC on 2048 vectors."
