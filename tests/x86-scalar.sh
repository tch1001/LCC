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
unsigned unary(unsigned n) { return -(~n); }
int narrow(int n) { return (signed char)n + (short)n + (unsigned short)n + (unsigned char)n; }
long long widen(int x) { return x; }
unsigned long long extend(unsigned x) { return x; }
long long complement(long long x) { return ~x; }
unsigned low(unsigned long long x) { return (unsigned)x; }
double toDouble(int n, float x) { return (double)n - (double)x; }
float toFloat(int n, double x) { return (float)n + (float)x; }
unsigned long long sum64(unsigned long long a, unsigned long long b) { return a + b; }
unsigned long long diff64(unsigned long long a, unsigned long long b) { return a - b; }
unsigned long long mixed64(unsigned long long a, unsigned long long b, unsigned long long c) {
    return ((a + b) ^ (b - c)) | ((~c & a) + b);
}
unsigned long long prod64(unsigned long long a, unsigned long long b) { return a * b; }
unsigned long long neg64(unsigned long long a) { return -a; }
unsigned long long mac64(unsigned long long a, unsigned long long b, unsigned long long c) {
    return -(a*b) + ((b-c)*(c+a));
}
int signedCmp(int a, int b) {
    return (a==b) + 2*(a!=b) + 4*(a<b) + 8*(a<=b) + 16*(a>b) + 32*(a>=b);
}
int unsignedCmp(unsigned a, unsigned b) {
    return (a==b) + 2*(a!=b) + 4*(a<b) + 8*(a<=b) + 16*(a>b) + 32*(a>=b);
}
int floatCmp(float a, float b) {
    return (a==b) + 2*(a!=b) + 4*(a<b) + 8*(a<=b) + 16*(a>b) + 32*(a>=b);
}
int doubleCmp(double a, double b) {
    return (a==b) + 2*(a!=b) + 4*(a<b) + 8*(a<=b) + 16*(a>b) + 32*(a>=b);
}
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
#define DECLARE(attr, prefix) \
    extern attr U prefix##unary(U); \
    extern attr int prefix##narrow(int); \
    extern attr long long prefix##widen(int); \
    extern attr W prefix##extend(U); \
    extern attr long long prefix##complement(long long); \
    extern attr U prefix##low(W); \
    extern attr double prefix##toDouble(int,float); \
    extern attr float prefix##toFloat(int,double); \
    extern attr W prefix##sum64(W,W); \
    extern attr W prefix##diff64(W,W); \
    extern attr W prefix##mixed64(W,W,W); \
    extern attr W prefix##prod64(W,W); \
    extern attr W prefix##neg64(W); \
    extern attr W prefix##mac64(W,W,W); \
    extern attr int prefix##signedCmp(int,int); \
    extern attr int prefix##unsignedCmp(U,U); \
    extern attr int prefix##floatCmp(float,float); \
    extern attr int prefix##doubleCmp(double,double)
DECLARE(ABI,);
DECLARE(,gcc_);
static U bits32(float x) { union {float f; U u;} b = {x}; return b.u; }
static W bits64(double x) { union {double f; W u;} b = {x}; return b.u; }
static float asFloat(U x) { union {U u; float f;} b = {x}; return b.f; }
static double asDouble(W x) { union {W u; double f;} b = {x}; return b.f; }
int main(void) {
    U a = 0, b = 0xffffffffu;
    for (U n = 0; n != 2048; ++n) {
        a = a * 1664525u + 1013904223u;
        b = b * 22695477u + 1;
        long long k = (long long)(((W)a << 32) | b);
        double r = (double)n + 0.5;
        const U edges[] = {0, 1, 0x7fffffff, 0x80000000u, 0xffffffffu, 0x80u, 0x8000u, 0x1000001u};
        U e = n < sizeof(edges)/sizeof(*edges) ? edges[n] : a;
        double fraction = n == 0 ? -0.0 : (double)(int)b / 7.0;
        if (unary(e) != gcc_unary(e)) return 5;
        if (narrow(e) != gcc_narrow(e)) return 6;
        if (widen(e) != gcc_widen(e)) return 7;
        if (extend(e) != gcc_extend(e)) return 8;
        if (complement(k) != gcc_complement(k)) return 9;
        if (low(k) != gcc_low(k)) return 10;
        if (bits64(toDouble(e,fraction)) != bits64(gcc_toDouble(e,fraction))) return 11;
        if (bits32(toFloat(e,fraction)) != bits32(gcc_toFloat(e,fraction))) return 12;
        W m = (W)e << 32 | b;
        W t = ((W)b << 32 | e);
        if (n == 0) { m = ~0ull; t = 1; }
        if (n == 1) { m = 0; t = 1; }
        if (n == 2) { m = 0xffffffffull; t = 1; }
        if (n == 3) { m = (W)1 << 32; t = 1; }
        if (sum64(m,t) != gcc_sum64(m,t)) return 13;
        if (diff64(m,t) != gcc_diff64(m,t)) return 14;
        if (mixed64(m,t,k) != gcc_mixed64(m,t,k)) return 15;
        if (prod64(m,t) != gcc_prod64(m,t)) return 16;
        if (neg64(m) != gcc_neg64(m)) return 17;
        if (mac64(m,t,k) != gcc_mac64(m,t,k)) return 18;
        U y = n % 5 == 0 ? e : (n < 8 ? edges[7-n] : b);
        if (signedCmp(e,y) != gcc_signedCmp(e,y)) return 19;
        if (unsignedCmp(e,y) != gcc_unsignedCmp(e,y)) return 20;
        const U fp32[] = {0, 0x80000000u, 0x7f800000u, 0xff800000u, 0x7fc00023u, 0x7fa00001u, 1, 0x80000001u};
        const W fp64[] = {0, 0x8000000000000000ull, 0x7ff0000000000000ull, 0xfff0000000000000ull,
                          0x7ff8000000000023ull, 0x7ff0000000000001ull, 1, 0x8000000000000001ull};
        float fx = asFloat(n < 64 ? fp32[n/8] : a);
        float fy = asFloat(n < 64 ? fp32[n%8] : b);
        double dx = asDouble(n < 64 ? fp64[n/8] : m);
        double dy = asDouble(n < 64 ? fp64[n%8] : t);
        if (floatCmp(fx,fy) != gcc_floatCmp(fx,fy)) return 21;
        if (doubleCmp(dx,dy) != gcc_doubleCmp(dx,dy)) return 22;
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
    rename=()
    for function in f g h j unary narrow widen extend complement low toDouble toFloat sum64 diff64 mixed64 prod64 neg64 mac64 signedCmp unsignedCmp floatCmp doubleCmp; do
        rename+=("-D$function=gcc_$function")
    done
    gcc "${flags[@]}" "${rename[@]}" -c "$tmp/unit.c" -o "$tmp/ref.o"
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
