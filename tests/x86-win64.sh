#!/usr/bin/env bash
# Assemble Cygwin COFF, then exercise identical code on Linux via ms_abi.
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d .lake/win64.XXXXXX)
trap 'rm -rf "$tmp"' EXIT
runner=()
if [[ -n "${LEAN_JOB:-}" ]]; then runner=("$LEAN_JOB"); fi
"${runner[@]}" lake build LCC.X86.Win64Decode
"${runner[@]}" lake env lean --run tests/X86Win64.lean "$tmp/win.s"
clang --target=x86_64-pc-cygwin -c "$tmp/win.s" -o "$tmp/win.obj"
file "$tmp/win.obj" | grep -i 'amd64 COFF'

cat > "$tmp/caller.c" <<'C'
typedef unsigned U;
typedef unsigned long long W;
#define WIN __attribute__((ms_abi))
extern WIN U win_i(U, double, U, U, W, U);
extern WIN double win_d(double, W, double, double, double);
extern WIN float win_s(W, float, U, float, U, float);
extern WIN W win_reg(double, W, U);
extern WIN W win_stack(U, U, double, double, W);
static U bits32(float f) { union {float f; U u;} v = {f}; return v.u; }
static W bits64(double d) { union {double d; W u;} v = {d}; return v.u; }

int main(void) {
    U a = 0, b = 0xffffffffu;
    for (U n = 0; n != 4096; ++n) {
        a = a * 1664525u + 1013904223u;
        b = b * 22695477u + 1;
        U c = a ^ (b << 3);
        W w = ((W)b << 32) | a;
        if (win_i(a,b,b,c,w,n) != ((a-b) ^ (c*n)))
            return 1;
        double p = (double)(int)b, q = (double)(int)a, r = n + 0.5;
        if (bits64(win_d(p,w,q,r,r)) != bits64((p-q*r)/r))
            return 2;
        float x = (float)(int)a, y = (float)b, z = (float)c;
        if (bits32(win_s(w,x,n,y,b,z)) != bits32(x+(y-z)))
            return 3;
        if (win_reg(p,w,c) != w)
            return 4;
        if (win_stack(a,b,p,q,w) != w)
            return 5;
    }
    return 0;
}
C
gcc -m64 -O2 -ffp-contract=off -Wl,-z,noexecstack "$tmp/caller.c" "$tmp/win.s" -o "$tmp/win"
"$tmp/win"
echo "Cygwin cross-assembly and 5 Win64 ms_abi functions on 4096 vectors passed."
