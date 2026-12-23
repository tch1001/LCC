# Round 3: AArch64 below unexpanded assembly

Branch `round3/aarch64-back`. Everything is in `LCC/AArch64` and additive.

## What exists

- `Expand.lean`: `Asmexpand.ml` and the branch relaxation of `Asmexpandaux.ml` for AAPCS64
  and Apple: frames, variadic register save areas, `va_start`, block copies, volatile
  accesses, inline builtins, annotations. Each source instruction is kept next to its
  expansion (`List Group`), which is what the proofs need.
- `TargetPrinter.lean`, `PrintAsm.lean`: the printer, ELF and macOS.

These are translations of OCaml code. So far they are tested, not proved.

## Comparison with upstream (tests)

An AArch64 CompCert 3.17 can be built from a private copy of the sources with the installed
opam switch: `COMPCERT_ROOT=... tests/aarch64-upstream/build.sh` (into `.lake/upstream`,
about five minutes). The script adds a hook that dumps the Linear program given to Stacking.
`tests/aarch64-compare.sh linux|macos [FILES]` starts from that dump, runs the Lean
Stacking, Asmgen, expansion, relaxation and printer, and compares the `.s` files byte for
byte (header line included).

| inputs | Linux | macOS |
|---|---|---|
| `tests/c` (84) | 84 identical | 83 identical, 1 corrected prologue |
| `tests/aarch64-upstream/c` (4) | 3 identical, 1 corrected prologue | 2 identical, 2 corrected prologues |
| CompCert `test/{c,regression,raytracer,compression}` (158) | 153 identical, 5 rejected by upstream | the same |

The rejected files are for other targets or use other targets' register names. The new C
files cover frames from 16 bytes to 17 MB, stack arguments of all sizes, variadic calls and
definitions, copies of 1 to 1000 bytes, volatile accesses, jump tables and relaxed branches.

`tests/aarch64-run.py` assembles and links the same output with clang and lld (ELF and
Mach-O) and runs it in Unicorn 2.1.2 against clang-compiled references.

## Deviations from upstream

- **Upstream bug, corrected.** For a frame with `size - link > 512` and an odd number of
  8-byte stack argument slots, upstream prints `sub sp, sp, #824; stp x15, x30, [sp, #0];
  sub sp, sp, #8`. The STP addresses memory through a stack pointer that is 8 modulo 16,
  which faults when SP alignment checking is enabled (the usual setting on Linux and
  macOS). `allocate` emits `sub sp, sp, #832; stp x15, x30, [sp, #8]` in that case only.
  Unicorn does not model the check, so the fault itself was not reproduced here.
- `Ploadsymbol` counts as 8 bytes for relaxation; upstream counts 2 although it prints two
  instructions.
- Frames that Asmgen cannot produce, unknown builtins and `va_start` outside a variadic
  function are errors.
- Not ported: `-g` (line numbers, DWARF) and AIS annotations; the printer reports an error.

There are no parallel moves of arguments in upstream's AArch64 expansion: that is
`fixup_arguments` of the ARM port. The scratch-register choice for block copies and the
move after `__builtin_annot_intval` are the only related cases, and both are ported.

`LCC/Backend/Asmexpandaux.lean` (shared, not instantiated by x86-64) has the test in
`Branch_relaxation.relaxation_fuel` inverted compared with upstream. It is not used here
and was left alone.
