# Round 3: AArch64 from C to assembly

Branch `round3/aarch64-front`. The verified AArch64 compiler now starts at
CompCert C and has every pass of `driver/Compiler.v`. Everything is in
`LCC/AArch64`; the x86-64 compiler and its theorems are unchanged.

## What is proved

For the Linux (AAPCS64) and Apple ABIs, with the theorem names of CompCert:

| theorem | statement |
|---|---|
| `Compiler.transf_c_program_correct` (`LCC/AArch64/Compiler.lean`) | if `transf_c_program syms p = .ok tp`, every behavior of the assembly program `tp` is one that the C semantics `Csem.semantics p` allows (backward simulation) |
| `Compiler.separate_transf_c_program_correct` | units compiled one by one link, and the result is correct for the linked C program |
| `ExpandedCompiler.transf_c_program_correct` (`ExpandedCompiler.lean`) | the same down to expanded assembly in a stack of `N` bytes, when the static checks of lane aarch64-back succeed |
| `ExpandedCompiler.compile_correct` | the same for programs without a static stack bound, with the premise `FitsStack` |
| `ExpandedCompiler.transf_c_units_correct`, `separate_compile_correct` (`ExpandedLink.lean`) | separate compilation to expanded assembly; the stack bound is checked, or assumed, for the linked program |
| `Complements.*` (`Complements.lean`) | `driver/Complements.v` for both assembly languages: preservation and refinement of behaviors, specifications, initial traces, and preservation in both directions for the evaluation order of the compiler |

The passes compose from the back. Each language on the way is an entry point
with the same theorems, so they can be used alone:

| module | from | passes in front of the next module |
|---|---|---|
| `Compiler` | CompCert C | SimplExpr, SimplLocals, Cshmgen, Cminorgen |
| `CminorBackend` | Cminor | Selection |
| `SelBackend` | CminorSel | RTLgen |
| `OptBackend` | RTL | Tailcall, Inlining, Renumber, Constprop, Renumber, CSE, Deadcode, Unusedglob, with upstream's options and order |
| `RtlBackend` | RTL | Allocation |
| `LtlBackend` | LTL | Tunneling, Linearize, CleanupLabels, Debugvar |
| `LinearBackend` | Linear | Stacking, Asmgen (round 2) |

Each has `lower` (to Linear) with `lower_sound`, `compile` (to Asm) with
`compile_forward` and `compile_backward`, and `separate_correct`. Until
Allocation a pass commutes with linking, so `separate_correct` gives the
compilation of the linked program. Inlining and Unusedglob look at the whole
unit; from there on it says that the compiled units link and that the result
simulates the linked source.

Semantic proofs: all passes above, for every input on which they succeed.
Translation validation with a proved validator: Allocation (any answer of the
allocator), Linearize (any block order), and the stack bound of
`ExpandedCompiler`. The heuristics (inlining, if-conversion, branch
prediction, fresh names, register allocation) are parameters of the theorems.

Premises that remain:

* `ExternalCalls`: a semantics for external functions and inline assembly that
  satisfies CompCert's `extcall_properties`, as in `Events.v`;
* `Asm.Relocation`: how the linker splits a symbol address in high and low part,
  as in `Asm.v`;
* `syms`, the symbol placement (`SelectOp.symbol_is_relocatable` and alignment);
* `Cstrategy.StrategyDecisions` in `Compiler` and `ExpandedCompiler`: excluded
  middle for two predicates of Cstrategy.v, as for x86-64. `Complements` takes
  it from Lean's library instead;
* all units use the same ABI.

The theorems use the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Specialised copies

CompCert has one copy of `backend/*.v` and `cfrontend/*.v` and compiles it
against the `Archi`, `Op`, `Machregs`, `Conventions1` and `Builtins1` of the
configured architecture. LCC/Backend and LCC/Cfrontend are that copy, fixed to
x86-64. There were two ways to get the AArch64 one.

* **Parameterise the shared passes** over an architecture class. This changes
  the definitions behind `LCC.Compiler.transf_c_program_correct`, 100,000 lines
  of proofs that rely on case analysis over the concrete `Operation`, `Mreg`
  and `Addressing` types, and the compiled code of the production driver. The
  rule that the production compiler and its theorem stay as they are excludes it.
* **Specialised copies**, as CompCert's configure step makes them. This is
  what is done here, by a script instead of by hand.

`tools/specialise.py aarch64` writes `LCC/AArch64/<Module>.lean` from the
x86-64 source: namespace, imports, the ABI argument of `loc_arguments`, and the
edits listed with their reasons in `tools/specialise_aarch64.py`. Each edit
must match an exact number of times. `--check` fails if a committed file
differs from the output, so the copies cannot drift from the source unnoticed.
The script is not trusted: the results are ordinary Lean files and the kernel
checks every proof again.

Written by hand, from `aarch64/*.v` and `*.vp`: `SelectOp`, `SelectLong`,
`SelectDiv`, `ValueAOp`, `NeedOp`, `ConstpropOp`, `CombineOp` with their
proofs, `Conventions` and `OpCompat`, the builtins and `Cparser/Machine.lean`.

What a third target reuses:

* the script, with a `tools/specialise_<target>.py`. The generated modules ask
  for the hand-written ones above, under the same names;
* `LCC/Target/VerifiedPass.lean`: a `VerifiedPass` is a relation between
  programs with a proof that it commutes with linking and gives a forward
  simulation, a `SoundTranslation` a function whose result simulates the
  source also after linking. `bind`, `optional` and `ofPass` compose them;
  backward simulation, behavior preservation and separate compilation follow
  once for all compositions;
* `LCC/Target/Evaluator.lean`: a bounded evaluator for the silent programs of
  any small-step semantics, whose result is proved to be the only behavior.

A 32-bit target cannot use the shared `Values` and `Events`, which fix 64-bit
pointers; see the note of the arm lane.

A name that is missing in `LCC.AArch64` may silently resolve to the x86-64 one.
`tests/AArch64Boundary.lean` therefore follows every definition that the
statements depend on, and every definition that the executable compiler runs,
and fails if one belongs to x86-64, apart from the data model (equal by `rfl`)
and the default NaNs of `Float.neg` and `Float.abs` (proved unused). It found
two such leaks: the builtin table of x86-64 in the first generated RTL
modules, and x86-64 NaNs in constant initializers (`double x = 0.0/0.0;`).

## The compiler

`lake build lcc-aarch64` builds a driver with the command line of `ccomp`
(`AArch64Main.lean`, `Pipeline.lean`): `-c`, `-S`, `-E`, linking, warnings,
code generation options, `-interp`, and a `compcert.ini` with `arch=aarch64`,
for Linux or macOS. Not verified: the C front end up to CompCert C
(preprocessing, parser, `Elab`, `C2C`; copies for the target's data model,
builtins and structure passing), the printer and the external tools. Not
available: `-g`, the dump options. The interpreter executes `Cexec.do_step`,
which is proved sound and complete for `Csem` as in Cexec.v (copied with its
proof); its external functions and output are not verified.

Three defects of the shared code were found on the way. The AArch64 copies
have the fixes, as listed edits; the x86-64 sources still have the defects:

* `Elab.lean`: a call of an undeclared function is replaced by the function's
  name. As a statement it disappears without an error.
* `ExtendedAsm.lean`: `%[name]` in an asm statement is not replaced.
* `Interp.lean`, `InterpRuntime.lean`: `printf` in the interpreter counts and
  prints the bytes from 128 on as two bytes each, in UTF-8.

`Val.sign_ext` and `zero_ext` with a width of 0 or less give 0 in LCC, where
CompCert's `sign_ext` behaves as for width 1. The smart constructors never
produce such widths.

## Tests

All of them compile C or RTL programs and run or compare the results.

* `tests/aarch64-c-compare.sh linux|macos`: assembly text and messages of
  `lcc-aarch64` against upstream `ccomp` built for AArch64, byte for byte, with
  the same command line from the C file, on tests/c, tests/aarch64-upstream/c
  and CompCert's own test directory (c, compression, raytracer, regression,
  spass).
* `tests/aarch64-c.sh`: tests/c, compiled and executed in the semantics of
  `Asm.v` for both ABIs (`tests/AArch64C.lean`), against native binaries.
* `tests/aarch64-interp.sh linux|macos`: `-interp` against upstream, output,
  messages and status.
* `tests/aarch64-run.py` (lane aarch64-back): the assembly text, assembled,
  linked and executed in an AArch64 CPU emulator.
* `tests/AArch64Rtl.lean`, `tests/AArch64Ltl.lean`: programs written in RTL and
  LTL, executed before and after each part of the pipeline by the verified
  evaluators, and compared with an independent interpreter for the generated
  assembly. The allocation validator must refuse seven kinds of changed
  allocations.
* `tests/AArch64Boundary.lean`: dependencies and axioms, see above.

Results of 2026-12-24:

| test | Linux | macOS |
|---|---|---|
| comparison with upstream, 300 C files | 295 identical, 1 corrected prologue, 4 rejected by both | 293 identical, 3 corrected prologues, 4 rejected by both |
| the same with `-O0`, `-Os` and 6 other sets of options | no other difference | no other difference |
| emulator, 91 programs | all agree with a reference | all agree with a reference |
| `-interp`, 187 programs | 146 agree, 41 undefined for both | the same |
| execution in `Asm.v`, 80 programs | 72 pass, 8 skipped | the same |

The corrected prologue is lane aarch64-back's deliberate deviation. Left out:
12 programs for which upstream's interpreter takes more than 5 seconds; 4 with
more than 150 million instructions in the semantics of `Asm.v`, which run in
the emulator. Skipped there: 4 programs that use `va_start`, which has no
semantics before expansion, and 4 whose behavior is undefined according to
`ccomp -interp`.

`aarch64-run linux -coverage FILE.i` tells whether `ExpandedCompiler` accepts a
program: of 190 C files (tests/c, CompCert's c, compression, raytracer and
spass) 161 are covered and 117 of these have a static stack bound. The others
use builtins without an expansion proof, mostly block copies.

Commands (Lean ones through `lean-job`):

    python3 tools/specialise.py aarch64 --check
    lake build LCC.AArch64 lcc-aarch64 aarch64-run
    lake env lean tests/AArch64Boundary.lean        # also Rtl, Ltl, Stacking
    UPSTREAM=<dir> COMPCERT_ROOT=<compcert> tests/aarch64-c-compare.sh linux
    CCOMP=<x86-64 ccomp> RUNTIME=<its runtime> tests/aarch64-c.sh
