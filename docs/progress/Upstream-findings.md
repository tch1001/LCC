# Suspected defects of CompCert 3.17

Collected by lane integration on 24 December 2026 from the notes and board
files of the round-3 lanes. Each entry was found while porting or testing,
and none was pursued beyond what is written here. **Nothing has been reported
upstream, and nothing is to be reported from this file.** The entries are
kept so that a later reader knows why LCC behaves as it does at these points.

"Reproduced" means that an unmodified CompCert 3.17 was run on the program
and showed what the entry says. The x86-64 reference is the `ccomp` of the
CompCert checkout next to this repository; the AArch64 and ARM references
are the builds that the lanes made from the same sources (`.lake/upstream`
in their worktrees). The column "LCC" says whether LCC does the same.

| # | Target | Kind | Reproduced | LCC |
| --- | --- | --- | --- | --- |
| 1 | x86-64 | wrong code (crash) | yes, by a run | the same, on purpose |
| 2 | AArch64 | code that should fault with SP checking | text yes, fault no | differs, on purpose |
| 3 | ARM hard-float | register not defined by the convention | text yes, wrong result no | the same code; its checker refuses it |
| 4 | ARM | builtin semantics and expansion disagree | text yes, wrong result no | differs, on purpose |
| 5 | ARM | assembly semantics only | no (read, and tested against an emulator) | differs |
| 6 | AArch64 | assembly semantics only | no (read) | refuses the cases |
| 7 | AArch64 | size estimate for branch relaxation | no (read) | differs |
| 8 | AArch64 | slower code | text yes | the same |
| 9 | all | wrong number in dump files | yes | differs (prints the right number) |
| 10 | all | `free` in the semantics | no (read) | the same semantics |

## 1. x86-64: a dense `switch` on a truncated 64-bit value jumps through 64 bits

Found by lane machine (`docs/progress/Round3-machine.md`, "Dense switches").

```c
int pick(long x) {
  switch ((int)x) {
  case 0: return 10; case 1: return 21; case 2: return 33; case 3: return 47;
  case 4: return 52; case 5: return 63; case 6: return 71; case 7: return 88;
  case 8: return 90; case 9: return 14; default: return 1;
  }
}
int main(void) { return pick(0x500000002L); }
```

The behaviour is defined and the value is 33. The printer of `Pjmptbl` uses
the index as a 64-bit register, `Pmovls_rr` (the truncation) prints nothing,
and the ABI leaves the upper half of a 32-bit value open, so the jump goes
through `table + 8 * 0x500000002`. The Asm semantics is right; the
difference is in the printer, outside CompCert's proof.

Reproduced on 24 December with `tests/binary/jump_upper.c`: the program
compiled by `ccomp` ends with a segmentation fault (status 139), gcc gives
33, and `ccomp -interp` gives 33. `lcc` emits the same assembly as `ccomp`
and is unchanged. The image checker of lane machine refuses such an image.

## 2. AArch64: the prologue of a large frame stores through a misaligned SP

Found by lane aarch64-back, confirmed by lane aarch64-front.

```c
int g(int, int, int, int, int, int, int, int, int);
int f(void) { char a[600]; a[0] = 1; return g(1, 2, 3, 4, 5, 6, 7, 8, 9) + a[0]; }
```

CompCert prints `mov x15, sp; sub sp, sp, #616; stp x15, x30, [sp, #0];
sub sp, sp, #8` (`aarch64/Asmexpand.ml`, `Pallocframe`, the case of a frame
whose size less the outgoing arguments exceeds 512 bytes, with an odd number
of 8-byte argument slots). At the `stp`, SP is 8 modulo 16 and is the base of
a store. With the alignment check of SP on, as Linux and macOS set it for
user code, that access should fault.

Reproduced as printed code (the first two instructions again on 24 December
with the lanes' reference build). The fault was not reproduced: neither
Unicorn nor QEMU checks the alignment, and no hardware was used. LCC emits
`sub sp, sp, #N; stp x15, x30, [sp, #8]` in this case only; this is the
"corrected prologue" of the lanes' comparison tables.

## 3. ARM hard-float: a tail call to a variadic function that returns a double

Found by lane arm (`docs/progress/Round3-arm.md`, "A defect of CompCert 3.17
on armhf").

```c
double vf(int n, ...);
double f(void) { return vf(1, 2); }
double g(void) { return f() + 1.0; }
```

The Tailcall pass turns the call in `f` into a jump, since the result types
are equal. A variadic function returns a double in R0 and R1 even under the
hard-float convention, and the expansion adds the copy to D0 after a call but
not after a tail call. So `f` ends in `b vf`, and `g` reads D0, which the
convention does not define there.

Reproduced as printed code on 24 December (`f` ends in `b vf` with the
`armv7a-eabihf` build). No wrong result was observed: compilers usually
compute the value in D0 before moving it to R0 and R1. CompCert's proof ends
before the expansion, so its theorem is not contradicted. `lcc-arm` prints
the same code with `-fallback`; its verified path refuses the function
(`OneStack.checkInstr` requires equal result registers at a tail call).

## 4. ARM: `__builtin_bswap16` is expanded to `rev16`

Found by lane arm.

```c
unsigned short b(unsigned short x) { return __builtin_bswap16(x); }
```

The semantics of the builtin takes its argument modulo 2^16, so the value for
0x10000 is 0. `rev16` swaps the bytes of both halfwords and gives 0x01000000
for that argument. A caller written in C passes an `unsigned short`, which is
below 2^16, so no wrong result follows from C; but nothing at the level of
Mach says so, and the simulation of the expansion is false as stated.

Reproduced as printed code (`rev16 r0, r0` on 24 December). No wrong result.
`lcc-arm` uses `rev` and a shift; this is the one known difference of its
object files from CompCert's (30 of 2880 pairs).

## 5. ARM: the flags of `cmn` in `arm/Asm.v`

Found by lane arm, by comparing the semantics of each instruction with an
emulator (`tests/arm-semantics.py`).

`Asm.v` gives `cmn a, b` the flags of `cmp a, -b`. The processor sets the
carry differently when `b` is 0, and the overflow flag differently when `b`
is 0x80000000. CompCert never emits `cmn` with these constants (both are
immediates of `cmp`), so no program is miscompiled; only the semantics is
wrong for them. Not reproduced as a program. LCC's `Pcmn` has the flags of
the addition, and its proof carries the reason why the two cases do not
occur.

## 6. AArch64: the flags of `CMN` in `aarch64/Asm.v`

Found by lane aarch64-back, read off the sources.

`Pcmn`, `Pcmnext` and `Pcmnimm` get the flags of a comparison with the
negated second operand. The instruction adds. The two differ when the second
operand is 0 (carry) and when it is the smallest integer (overflow).
`Asmgen.v` never emits the first two, and `Pcmnimm` only with a constant that
is neither, so no program is miscompiled. Not reproduced. LCC's machine-code
layer refuses the three cases instead of giving them a meaning.

## 7. AArch64: `Ploadsymbol` counts 2 bytes in branch relaxation

Found by lane aarch64-back, read off the sources; checked again against
`aarch64/Asmexpand.ml` on 24 December.

`BInfo.instr_size` returns byte counts (4 for an instruction, 8 for
`Pfmovimmd`, `12 + 4 * n` for a jump table) and 2 for `Ploadsymbol`, which
the printer writes as two instructions, 8 bytes. The distances used to decide
whether a conditional branch needs relaxation are therefore 6 bytes too
short for each symbol load in between. In a very large function a branch
could be left in its short form although its target is out of range, which
the assembler would then reject. Not reproduced, and no wrong code can
follow. LCC counts 8.

## 8. AArch64: 64-bit division by a constant is not strength-reduced

Found by lane aarch64-front.

```c
long f(long x) { return x / 10; }
```

CompCert for AArch64 emits `movz x1, #10; sdiv x0, x0, x1`, where the `int`
version, and the `long` version for x86-64, multiply by a magic number.
`backend/SelectDiv.vp` asks `is_longconst`, which `aarch64/SelectLong.vp`
does not define, so `SplitLong.is_longconst` answers, and that one only knows
constants made of two 32-bit halves. The code is correct, only slower.
Reproduced as printed code (`sdiv` on 24 December). `lcc-aarch64` emits the
same.

## 9. Dump files print a single-precision initializer as a wrong number

Found by lane aarch64-front.

```c
float x = 7.25f;
```

With `-dc`, `-dclight` or `-dcminor` CompCert writes
`float x = 7.51194799047765e-317;`. `cfrontend/PrintCsyntax.ml` and
`backend/PrintCminor.ml` convert the `Init_float32` value with the conversion
for doubles. Only the dump files are affected, not the code. Reproduced on
24 December with the x86-64 `ccomp -dc`. LCC prints `7.25`.

## 10. `free` in the semantics accepts more than a real `free`

Noted by lanes elab, c2c and aarch64-back.

CompCert's `extcall_free_sem` reads the size from the word before the
pointer and frees that range if the permissions allow it. It is therefore
defined for a pointer into the middle of a block if the word before it looks
like a size, where C leaves the call undefined and an allocator may do
anything. This is a property of the semantics, not of generated code, and no
program was looked for. LCC's `EF_free` is the same. The lanes' theorems
about images that call `free` carry the premise that `free` gets the start of
a block for this reason.

## Not defects

- `cparser/Machine.ml` marks the structure passing of its AArch64
  configurations with `(* Wrong *)` itself. LCC has the same values.
- Variadic function definitions have no meaning in CompCert's semantics
  beyond the named parameters, and `va_start` is outside the verified part.
  The lanes' theorems refuse such units.
