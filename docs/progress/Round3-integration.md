# Round 3, lane integration

Branch `round3/integration`. Started 24 December 2026 at the tip of
`round3/c2c`. The lane merges the seven lanes of round 3, runs the gates,
compares the production theorem with the base of round 2, fixes defects of
LCC that CompCert does not have, and audits the statements of the headline
theorems (`docs/progress/Round3-audit.md`).

Everything below was run or read on this branch. Where a number comes from a
lane's note and was not rerun here, the text says so.

## 1. Merges

| Merge | Time | Lane tips | Conflicts |
| --- | --- | --- | --- |
| first | 24 Dec, 16:20 | typed e0ab996, elab 19af9d4, c2c f6f2ad1, machine b823fd7, aarch64-front 1ab34b9, aarch64-back ef34fad, arm 056d21b | `lakefile.toml`, `tools/specialise.py` |
| second | 24 Dec, 17:36 | elab 8bad480, c2c bc85170, machine 8db9b85, aarch64-front 042123a, aarch64-back 35744fa, arm 6720f39; typed 45fd79e taken back, see below | none in the text |
| third | 29 Dec, 01:00 | elab a54b29a, c2c 4bcc9bf, machine 3073c60 (inside elab's tip), aarch64-front 4bfddee, aarch64-back 6b70491 (inside aarch64-front's tip), arm 47cd732; typed stays at e0ab996, see below | `lakefile.toml` |
| fourth | 29 Dec, 01:21 | elab 73e1145, c2c 5015943, machine cfaaab7, aarch64-front 8870291, aarch64-back 0587a8e; arm 47cd732 and typed e0ab996 as before | none |

First merge. Both conflicts were additions on both sides and are resolved as
the union: `lakefile.toml` keeps every executable (`lcc`, `clightgen`,
`lcc-aarch64`, `aarch64-run`, `aarch64-source`, `aarch64-elf`, `lcc-arm`),
and `tools/specialise.py` keeps the functions of both the AArch64 lanes and
lane arm. `tools/specialise.py aarch64 --check` and `arm_upper --check` pass.

Second merge. Git reported no conflict, but the tree did not build:

- Lane typed's commit 45fd79e ("Counting statements: updates as a third kind
  of access in the logs") changes the source semantics of objects
  (`ObjectSemantics.lean`: two updates of the same range no longer clash).
  Lane c2c's `LCC/Cfrontend/C2CObjectReach.lean` (`Reach.both`) proves the
  simulation for the old condition and fails with the new one (two `tauto`
  calls, lines 251 and 259). No lane has merged 45fd79e yet. The merge of
  lane typed is reverted on this branch (`git revert -m 1`); it comes back
  when lane c2c has followed.
- After a merge of lanes typed and elab, the AArch64 copies of their modules
  are out of date. `tools/specialise.py aarch64` regenerates them; this is
  part of each merge here.

Third merge. One conflict, `lakefile.toml`: lane arm's `lcc-arm` and lane
aarch64-front's new `aarch64-process` were added at the same place; both are
kept. The AArch64 copies of six modules of lane c2c
(`LCC/AArch64/Cfrontend/C2CObject{Den, Memory, Move, Reach, Slot,
Value}.lean`) were out of date and are regenerated; both generator checks
pass. Lane typed's 45fd79e and its two later commits (tip 4d26d03) are still
out: lane c2c wrote on the board at 00:55 on 29 December that its order proof
needs three more steps for them (3 to 4 hours), that two of the facts it
needs are false for typed's tip as it stands, and asked to keep them out of
the merged branch until then. So the merged branch has the source semantics
of objects of typed e0ab996, the one that every other lane has built on.

The tree of the third merge did not build or pass at once either. Three
things were corrected here:

- `LCC/AArch64/Cfrontend/C2CObjectReach.lean` did not build (ambiguous
  namespace): lane c2c's two new modules `C2CObjectUpdate` and
  `C2CObjectPoke` were not in the list of `tools/specialise_aarch64.py`, so
  the AArch64 copies imported the x86-64 modules. Both are in the list now
  and have copies (commit 5b55d24).
- `tests/Round3Audit.lean` declared `startable`, `segment_unique` and
  `started_exists` for ARM, which lane arm has since moved into
  `LCC/ARM/Machine/Elf.lean` as offered; the test refers to them there.
- `tests/integration/CandidateBreakdown.lean`, a test from before round 3,
  did not elaborate since lane elab gave `Preprocess.readSource` the file as
  an argument and `Preprocess.State` a third field. It follows the two
  changes now (two lines; what it checks is the same).

Fourth merge, twenty minutes after the third, for one reason: the third had
lane machine's first form of the premise `Loaded` (commit 638020d), which the
lane itself found to be false of every real process and corrected in 773ecd3
(audit, entry 6). No conflict, no copy out of date, and the tree built at
once (6084 jobs).

Housekeeping: `.gitignore` has `__pycache__/`, `*.pyc` and `/platform.info`.
No Python cache was tracked on any lane. `platform.info` (written by Csmith)
was tracked by a commit of lane typed and is untracked now.

Five modules were imported by no other module, so no target built them:
`LCC.AArch64.Cparser.ElabScalarCheck`, `ElabScalarExprProof`,
`ElabScalarStmtProof`, `ElabScalarProof` and `LCC.ARM.Upper.Determinism`.
They build, and the root `LCC` imports them now.

## 2. The production theorem against fd4977a

The five principal theorems are `LCC.Compiler.transf_c_program_correct`,
`LCC.Compiler.separate_transf_c_program_correct`,
`LCC.Complements.transf_c_program_preservation`,
`LCC.Complements.transf_c_program_is_refinement` and
`LCC.CompilerTrace.transf_c_program_outcome`.

**Result.** Their statements mention no declaration that changed since
fd4977a, and the one definition on the way that changed, the Mach semantics,
is equal to the old one at the default instance. Evidence:
`tests/MachOrigin.lean` (run with `lake env lean`; no output but the axioms).

1. *Files.* The proof closure of the five theorems has 157 local modules
   (`tools/check-proof-boundary.sh`). Of these, four differ from fd4977a:
   `LCC/Backend/Mach.lean`, `LCC/Backend/Stackingproof.lean`,
   `LCC/X86/Asmgenproof1.lean`, `LCC/X86/Stacklayout.lean`. None was added,
   removed or renamed. `LCC/Driver/Compiler.lean`, `Complements.lean`,
   `CompilerTrace.lean`, `LCC/Cfrontend/Csem.lean` and `LCC/X86/Asm.lean` are
   unchanged.
2. *Statements.* `#statement_closure` in the test collects every constant
   that the five statements reach through types and definitions: 9,419
   constants. From `LCC.Backend.Mach` there are 29, all syntax (`Function`,
   `Instruction` with constructors and fields, `code`, `fundef`, `label`,
   `program`); from `Stackingproof` and `Asmgenproof1` none; from
   `Stacklayout` two (`fe_ofs_arg`, `make_env`, both unchanged). None of the
   12 declarations that changed is among them: `Origin`, `Origin.null`,
   `Origin.null_sp`, `parent_sp`, `return_slot`, `slot_intact`,
   `args_below`, `has_signature`, `Step`, `semantics`, `wf_step`,
   `Stacklayout.outgoing_below`. The statements speak about `Csem.semantics`
   and `Asm.semantics`; the Mach semantics is inside the proof only.
3. *The Mach semantics.* `Mach.lean` now has a class `Origin` (the stack
   pointer of the caller of `main`, a function applied to saved return
   addresses, and a flag `strict`), with the default instance `Origin.null`
   (`sp := Vnullptr`, `saved := fun _ v => v`, `strict := False`). Four rules
   of `Step` have extra premises of the form `Origin.strict → …`. The test
   has the text of `parent_sp`, `Step` and `semantics` of fd4977a in a
   namespace `Old` and proves

       Old.parent_sp_eq : @Mach.parent_sp Origin.null s = Old.parent_sp s
       Old.step_iff     : @Mach.Step _ Origin.null rao ge s t s' ↔ Old.Step rao ge s t s'
       Old.semantics_eq : @Mach.semantics _ Origin.null rao p = Old.semantics rao p

   and `example : (inferInstance : Origin) = Origin.null := rfl`. Axioms:
   `propext`, `Classical.choice`, `Quot.sound`.

### Every other change to a file that existed at fd4977a

67 files that existed at fd4977a differ at the first merge (`git diff
--name-status fd4977a`, status `M`; none deleted or renamed).

| Files | Change | Reason (from the commits) |
| --- | --- | --- |
| `LCC/Backend/Mach.lean` | class `Origin`; `parent_sp`, `return_slot`, `slot_intact`, `args_below`, `has_signature`; premises `Origin.strict → …` on `exec_Mcall`, `exec_Mtailcall`, `exec_Mreturn`, `exec_function_external` | lane c2c: Mach for any outermost stack pointer and saved return addresses, needed by the proof of the expanded x86-64 code (9700929, 7677d63, b171f79) |
| `LCC/Backend/Stackingproof.lean` | generic over `[Mach.Origin]`; new `encoded`, `frame_get_slot`, `retaddr`, `return_slot_footprint`, `args_below_retaddr`; supplies the new premises | the same |
| `LCC/X86/Asmgenproof1.lean` | patterns with one more `_` for the new premises | the same |
| `LCC/X86/Stacklayout.lean` | new theorem `outgoing_below` | lane c2c, static expansion proof (0e03c5f) |
| `LCC/Cparser/Preprocess.lean`, `PreprocessProof.lean`, `LCC/Cparser/Preprocess/{Boundary, Complete, Directives, DirectivesProof, Expression, ExpressionProof, MacroComplete, Macros, MacrosProof, Physical, PhysicalProof, ScanComplete, Tokens, Unique}.lean` (16 files) | the model of the preprocessor: macros of any form in the environment, `__FILE__`, `__LINE__`, `#line`, conditions with the range of `intmax_t`, rescanning as C defines it, the headers of the system | lanes elab and aarch64-front, for raw text under the real headers (0b79f3f, f01b109, 892a09a, e8945d1, 318d9d4, 5b6ac12, 5d350e5, a54fa33) |
| `LCC/Driver/Integration/CandidateAudit.lean` | `readSource env.file source` | follows the new argument of `readSource` |
| `LCC/Driver/Integration/Expanded.lean` | `AsmexpandProof.fastCheck` for `check`, with `fastCheck_eq` | lane c2c: a faster checker that is proved equal (9b347a1) |
| `LCC/AArch64.lean` and 12 files under `LCC/AArch64/` (`Asm`, `AsmAux`, `AsmSimulation`, `Asmgen`, `Conventions`, `EvalInject`, `EvalInjectCond`, `LinearLink`, `Lineartyping`, `Mach`, `StackingFrames`, `Stackingproof`) | the entry stack pointer of Mach as a parameter, the validator of register allocation for AArch64, a faster interpreter, alignment in the linker, start-up code | lanes aarch64-back and aarch64-front (2010312, 6e74704, da85f67, 3e09dae, b8ed86f) |
| 24 files under `LCC/ARM/` (`AccessProof`, `AddressProof`, `Asm`, `AsmEval`, `AsmSemantics`, `Asmgenproof`, `BranchProof`, `ConditionProof`, `CoreSimulation`, `ExpandBuiltins`, `Fixup`, `FixupExecution`, `FrameProof`, `LinearSemantics`, `MachSemantics`, `OperationSimulation`, `PrintAsm`, `PrintAsmProof`, `SelectProof`, `Simulation`, `Smallstep`, `StackingSlots`, `Stackingproof`, `TargetPrinter`) | the return address of `main` as a parameter, values that the physical convention does not keep, the flags of `cmn`, constant pools and short Thumb forms in the printer, verified expansion of builtins | lane arm (c7e820e, d557e3a, 56d16f4, 1176a9e, ce2453c, f64c710, 0fffab8) |
| `tests/AArch64.lean`, `tests/AArch64Stacking.lean`, `tests/ARM.lean`, `tests/Preprocess.lean`, `tests/PreprocessExpression.lean` | follow the changes above; new cases for the preprocessor | lanes |
| `LCC.lean`, `lakefile.toml`, `.gitignore` | new modules and executables | all lanes |

Outside the proof closure, the closure of the executable `lcc` (334 modules)
contains the same four changed files, and that of `clightgen` (218 modules)
only `Stacklayout.lean`.

Since the first merge this lane changed further files that existed at
fd4977a, all for the defects of section 4: `LCC/Backend/Regalloc.lean`,
`LCC/Cparser/{Elab, ExtendedAsm, PackedStructs, Transform,
TransformDriverProof, Unblock}.lean`, `LCC/Driver/{FrontendHook, Interp,
InterpRuntime}.lean`. None is in the proof closure of the five theorems
(`FrontendHook` and `Regalloc` are on the list of run-time modules that
`check-proof-boundary.sh` excludes from it).

## 3. Gates

Each line was run on this branch through `lean-job`, with the reference
compiler, runtime and configuration of the original tree. "Second" is the
tree of the second merge (commit 83c84de, 24 December), "third" that of the
third (fb72279, 29 December, 01:19), "fourth" that of the fourth (7185535,
29 December, 01:33).

| Gate | Second merge | Third merge | Fourth merge |
| --- | --- | --- | --- |
| Build of `LCC`, of every executable (`lcc`, `clightgen`, `lcc-aarch64`, `lcc-arm`, `aarch64-run`, `aarch64-source`, `aarch64-elf`; from the third merge also `aarch64-process`) and of six modules that no target imports | 6063 jobs, exit 0 | 6082 jobs, exit 0 | 6084 jobs, exit 0 |
| `tools/check-proof-boundary.sh` | pass: closure of 157 modules, the five theorems on `propext`, `Classical.choice`, `Quot.sound` | pass, 157 modules | pass, 157 modules |
| `tools/check-lcc-axioms.sh`: library modules, declarations, theorems among them | pass: 1783; 297,811; 154,617 | pass: 1795; 298,932; 155,274 | pass: 1797; 299,009; 155,333 |
| the same, executables Standalone, Compiler, Exporter | 189, 55, 39 declarations | the same | the same |
| `tests/run.sh`: assembly byte-identical, differing; runs equal | 84, 0; 84 | 84, 0; 84 | 84, 0; 84 |
| `tests/upstream-regression.sh` (CompCert's `test/regression`) | 94 passed, 0 failed | 94, 0 | 94, 0 |
| `tests/interpreter-regression.sh` | 45 passed, 0 failed | 45, 0 | 45, 0 |
| `tests/fresh-identifiers.sh` | 5 of 5 | 5 of 5 | 5 of 5 |
| `tests/frontend-defects.sh` | 3 of 3 | 4 of 4 (with `octal`, section 4) | 4 of 4 |
| `tests/MachOrigin.lean`, `tests/RegallocOrder.lean` | both elaborate | both elaborate | both elaborate |
| `tests/Round3Audit.lean` (section 5) | elaborates, 29 theorems on the three axioms | the same after one change (section 1) | elaborates, 36 theorems on the three axioms |
| `tools/specialise.py aarch64 --check`, `arm_upper --check` | both exit 0 | both exit 0 | both exit 0 |
| `tests/binary-loaded.sh` (lane machine; the premise about the loader against real processes) | not there yet | not run | 168 images as the file says; the control differs |
| `tools/check-post-parity.sh` | **fails**, see below | not run to the end | first full run: 237 Lean test files pass, then a fault of the gate itself; second run: see below |

`tools/check-post-parity.sh` on the second merge. It failed in three places,
one after the other:

1. `unclassified Lean file: AArch64Main.lean`. The script had no case for the
   roots of `lcc-aarch64` and `lcc-arm`. Corrected here (commit e022b89): the
   two files are scanned like the other sources and the two executables are
   built by the gate. The gate's own audit of the axioms of executables still
   covers `lcc` and `clightgen` only; `tools/check-lcc-axioms.sh` gives "no
   theorems inspected" for `AArch64Main`, so that loop was not extended.
2. Then its scan for forbidden proof escapes stopped at
   `LCC/Driver/PreprocessEnv.lean:61: partial def collect` (lane elab; it
   reads the headers from disk). It was the only match in all sources. Lane
   elab has made the function total; the third merge has no `partial def`
   there.
3. In a scratch copy that skipped that file, the gate built 3647 jobs and ran
   its Lean tests: 190 passed, then `tests/integration/CandidateBreakdown.lean`
   failed to elaborate (`Preprocess.State.mk` has three fields now and
   `Preprocess.readSource` a new argument; the test is from before round 3
   and was not updated by the lane that changed them). Of the 51 tests after
   it, 25 were run one by one and pass; 26 were not run. The test follows the
   two changes since the third merge (section 1).

On the fourth merge the gate was run in full, twice.

4. First run (16 minutes): the scan and the builds pass, 237 Lean test files
   pass, and then the gate took `tools/arm_upper/Cshmgenproof.lean` for a
   test file. The seven files of `tools/arm_upper` are pieces of proof text
   that lane arm's generator puts into the modules under `LCC/ARM/Upper`;
   they are not modules. Corrected here (commit a425660): they are scanned
   as sources and not run.
5. Second run, with that correction: not ended when this was committed.

## 4. Defects of LCC that CompCert does not have

Defects 1 to 7 are fixed in the x86-64 sources in commit 261788d, defect 8 in
5f1473c; the AArch64 and ARM copies are regenerated from them.

| # | Defect | Smallest sign | Fix | Regression test |
| --- | --- | --- | --- | --- |
| 1 | `-fstruct-passing`: the pass numbered its temporaries from 1 again, so `_res` could be a variable of the program | 32 calls of a function that returns a structure, and a global `_res`: gcc 1, ccomp 1, lcc 11 | `FrontendHook.transformWithDebug` hands the counter of fresh identifiers from Unblock to PackedStructs to StructPassing | `tests/fresh-identifiers.sh`: `result`, `argument`, `both` |
| 2 | `-fpacked-structs`: the same, and the counter started at 0 in every function (found here; in no lane's note) | 200 uses of `r += (g.a += 1)` on a byte-swapped field and a global `t`: ccomp 5, lcc 93 | `PackedStructs.programWithGensym` | the same script: `packed`, `both` |
| 3 | Order of evaluation in `Regalloc` (twin registers of a split 64-bit value, split builtin arguments) | other registers than CompCert on 32-bit targets; not reached on x86-64 | right to left, as OCaml | `tests/RegallocOrder.lean`, on the ARM copy |
| 4 | Order of evaluation in `PackedStructs` and `Transform.stmt` (found here) | `-dc` names the temporaries `t__1`, `t__2` in the other order; same code | right to left, as OCaml | `tests/fresh-identifiers.sh`: `order` |
| 5 | `Elab`: a call of a function without a declaration was replaced by the name of the function (reported by lane aarch64-front) | `int g = 3; int main(void) { h(4); return g; } int h(int x) { g = g + x; return 0; }`: ccomp 7, lcc 3 | `pure` for `return` | `tests/frontend-defects.sh`: `call` |
| 6 | `ExtendedAsm`: `%[name]` was not replaced (lane aarch64-front) | `__asm__("movl %[src], %[dst]" : [dst] "=r" (w) : [src] "r" (v))`: the assembler refuses lcc's output | recognise `[` | the same script: `operand` |
| 7 | `Interp`: `printf` printed and counted each byte from 128 on as two (lane aarch64-front) | `printf("caf\xc3\xa9 \xff\x80|\n")`: ccomp writes 10 bytes and returns 10, lcc wrote 14 and returned 14 | characters of the output are bytes | the same script: `bytes` |
| 8 | `Interp`: the zero of `%#o` was written in front of digits that the precision had already begun with a zero, and `%#.0o` of 0 wrote nothing (found by the audit, which compares the console model of the raw-text theorems with glibc; the model uses the same function) | `printf("%#.3o", 5)`: glibc and `ccomp -interp` write `005`, lcc wrote `0005` | the zero is added only when the digits do not begin with one | the same script: `octal` (16 conversions) |

Results on the fixed compiler: `tests/fresh-identifiers.sh` 5 of 5 (value,
assembly and `-dc` output equal to ccomp), `tests/frontend-defects.sh` 3 of
3 on the second merge (the fourth program, `octal`, came with the third
merge; its result is in section 3), `tests/RegallocOrder.lean` passes, `tests/run.sh` 84 of 84 byte-identical
with all runs matching. On the compiler before the fix the first script
failed in `result` (lcc 179), `packed` (lcc 37) and `both` (lcc 98), and the
second in all three programs.

Two tests of other lanes expected the old behaviour and follow the fix:
`tests/ElabObjectResults.lean` asserted that the check of the driver's
output refuses the program `clash`; it now asserts that it passes. A
`#guard` in `LCC/Driver/Interp.lean` expected `printf` to count the one
character U+00E9 as two bytes; it now expects one, and two for the two
bytes of the UTF-8 form.

Not changed, because CompCert 3.17 does the same: the jump table of a dense
`switch` indexed with 64 bits after a truncation (`tests/binary/jump_upper.c`
ends with a segmentation fault with both compilers). See
`docs/progress/Upstream-findings.md` for this and nine other suspected
defects of CompCert, collected from the lanes' notes. Nothing is reported
upstream.

`LCC/Cparser/Parse.lean` has a second composition of the same passes
(`transform_program`) that no executable calls. It still starts each pass
with a fresh counter. It was left alone; the driver does not use it.

## 5. Audit of the statements

`docs/progress/Round3-audit.md` has the method, one entry per group of
headline theorems, and what was not reached. The verdicts:

| # | Theorems | Verdict |
| --- | --- | --- |
| 1 | x86-64, raw text to expanded Asm: `translateText_correct` (`LCC/Driver/Integration/ObjectText.lean:37`), `translateRaw_correct` (:113), `translateHeap_correct` (`HeapText.lean:60`) | holds with caveats |
| 2 | x86-64, raw text to the bytes of the image: `translateImage_correct` (`ObjectText.lean:165`), `translateImageRaw_correct` (:208), `HeapImage.lean:88`, `:116`, `:146`, the `_performs` forms (`TextPerforms.lean:34`, `:43`, `:54`) | holds with caveats; overstated if read as a statement about the whole process |
| 3 | AArch64, the compiler theorems: `LCC/AArch64/Compiler.lean:83`, `:90`, `ExpandedCompiler.lean:29`, `:38`, `ExpandedLink.lean:147`, `:165` | holds as summarised |
| 4 | AArch64, the process: `process_exact` (`Process.lean:328`), `process_linux` (`ProcessOverflow.lean:401`), `compileExecutable_correct` (`SourceExecutable.lean:186`), `translateExecutable_correct` (:206), `translateAny_linux` (`AnyStack.lean:201`), `translateHeapAny_linux` (:212) | holds with caveats |
| 5 | 32-bit ARM: `build_backward` (`LCC/ARM/ExpandedC.lean:70`), `executable_correct` (`Machine/Executable.lean:48`), `hosted_correct` (`HostedExecutable.lean:140`) | holds with caveats |
| 6 | x86-64, raw text to a loaded file (new with the third and fourth merge): `translateImageRaw_starts` (`LCC/Driver/Integration/TextStarts.lean:41`), `translateHeapImageStatic_starts` (:54), `translateHeapImageWith_starts` (:72), `translateWriterImage_starts` (:97), on `Booted` and `Starts` of `LCC/X86/Binary/Calls/Loader.lean` (:171, :396) | holds with caveats; it narrows the second caveat of entry 2 and leaves the first |

No headline theorem is false and none has a premise that cannot hold: for
each, `tests/Round3Audit.lean` has a closed instance or a proof that the
premise has a witness, and `#print axioms` gives the three standard axioms
for all 41 theorems it names (`started_exists` for ARM needs two of them).
One premise was found that no real process met: the first form of lane
machine's `Loaded`, in the third merge only; the lane found and corrected
it itself (entry 6). The caveats that a reader of the summaries
would not expect:

- **x86-64, the library.** The source side of the raw-text theorems runs the
  program with a model of `printf`, `puts`, `putchar`, `malloc` and `free`,
  and the theorem is about the bytes of the program and what the functions
  of the library are assumed to do (`Obeys`). `tests/round3-audit.sh library`
  shows where glibc does something else: `%hhd` and `%hd` (the model ignores
  the length, as CompCert's interpreter does: `300 70000` against `44 4464`),
  buffering when the output is not a terminal and the program also calls
  `write`, a full device (the model's `write` always succeeds), and until
  5f1473c the octal form of section 4. On the fourth merge 38 of 42 format
  lines agree, the two with `h` lengths differ, two have no value.
- **x86-64, the start.** The image theorems begin at the entry of `main` with
  the globals as the file has them. Code that runs before `main` is outside:
  `13_globals_init` linked with a constructor that changes a global is
  accepted by the checker and exits with 54 instead of 68 (`start`). With
  entry 6 this is a premise on the process (`Booted`) that a test can
  check: lane machine's `tests/binary-loaded.py` finds the changed byte.
- **x86-64, "a library exists".** The `_performs` and `_starts` theorems have
  no premise about the C library because they conclude that obeying
  functions *exist*. That shows the contract is not empty. For glibc the
  premise `Obeys` is still what one assumes.
- **x86-64, what the checker reads.** It finds the program through the symbol
  table and checks those bytes only. Of 1,023 changed copies of 8 accepted
  images (`tests/audit-mutants.sh`), none that was changed inside the program
  and accepted runs differently. The 36 accepted copies that run differently
  were all changed outside of it: the entry address, the rights of the
  writable segment, the tables of the dynamic linker and the start-up code,
  none of which the checker reads.
- **AArch64.** The corpus is compiled together with the lane's own small C
  library on `putchar` (`start.h`), not with glibc; the theorem is about that
  file. The process theorems are about the lane's model of Linux (`Linux`,
  `AnyStack.lean:192`); `Runs` has a witness for the files tried.
- **ARM.** The front end down to CompCert C is not verified for ARM. The
  driver's `-static` writes the file of `hosted_correct` (with `putchar` and
  `getchar`), not that of `executable_correct`. `Elf.Started` had no proof
  that it can hold; `tests/Round3Audit.lean` has one (`started_exists`).

## 6. The 84 programs of `tests/c`

Counted by the lanes' scripts on the tree of the fourth merge; the numbers
are the files, not estimates. Where the count of the second merge was
different, the text says why.

x86-64, from the unchanged C file under the system headers to the bytes
(`tests/integration/text-coverage.sh` with the checker compiled from the
tree, `BUDGET=1000000`):

| Reach | Case | Files | Which |
| --- | --- | --- | --- |
| To the bytes of both images (`-pie` and `-no-pie`) | every run | 36 | 01 02 03 04 05 06 07 11 13 14 15 16 17 18 20 21 23 24 25 26 29 32 33 34 35 40 42 43 48 52 56 59 73 74 83 84 |
| | after one run of the expanded Asm by the checker | 15 | 09 10 12 27 30 31 36 53 55 70 71 77 78 79 81 |
| | every run, or the stack overflows | 2 | 08 28 |
| | every run; the value of the text was not seen within 4 minutes | 1 | 41 |
| To the expanded Asm only | the check did not end within 4 minutes | 6 | 38 39 44 45 46 47 |
| | the image is refused | 1 | 49 |
| The checks pass, but no theorem has a case | the text has no value under the model of the library | 9 | 19 37 50 54 57 60 62 69 72 |
| Refused | variable arguments 22 51 65 75 76; volatile or other declarations 61 63 80; `main` 68 82 67; one each in the passes, the conversion and the driver 58 64 66 | 14 | 22 51 58 61 63 64 65 66 67 68 75 76 80 82 |

So 54 of 84 reach the bytes with a text that has a value, 7 more the
expanded Asm, 9 pass every check but have no value, 14 are refused.

Two things about this count.

- *The 61 of the second merge was too high as a count of theorems.* The
  script of 24 December put a file under "to the bytes" when its images were
  accepted, whether or not the evaluator gave the text a value. Lane elab
  has changed the script to count texts without a value apart, because the
  theorems are about texts that return. Five of the 61 are such texts (19
  37 60 69 72). They have no value with thirty times the budget either, and
  the checker of the second merge says the same of them, so this is the
  count that was wrong, not a program that stopped being accepted. By
  today's rule the second merge had 56.
- *Seven checks are slow.* With `LIMIT=240` as on 24 December, the checks of
  38 39 44 45 46 47 did not end and that of 41 did not get to the value. On
  the second merge all seven ended within that time (38, 41 and 47 reached
  the bytes; 39 44 45 46 had their image refused). A second run of
  the seven with a limit of 25 minutes was stopped here after 13 minutes,
  when none of the first four (38 39 41 44) had ended and one of them held
  9 GB of memory. So the check of these programs is at least three times
  slower than on the second merge. The cause was not looked for; it is a
  question for lanes elab and machine, whose checkers these are.


AArch64 (`tests/aarch64-coverage.sh`; `LIBRARY=1 MALLOC=1
tests/aarch64-executable.sh`), the same on the second and the fourth merge:

| Reach | Files |
| --- | --- |
| From the text, with a static bound on the stack | 61 |
| From the text, for any stack (2 of them with `malloc`) | 10 |
| From the C program only, static bound (3 with volatile globals as memory) | 8 |
| From the C program only, any stack | 1 |
| Refused (a builtin without an expansion proof) | 4 |

Of the 71 executable files written from the text, 67 print what the gcc
build prints and exit alike, 2 agree with x86-64 CompCert, 2 (47, 57) have
an undefined conversion and are not compared, none differs. With stacks of
4096 and 65536 bytes: 18 runs with the same result, 2 with a first part of
the output and a fault.

32-bit ARM (`tests/arm-static.py -target armv7a-eabihf tests/c/*.c`). The
executable files are run by the script's own loader on the Unicorn emulator
and compared with the same source compiled by clang:

| Result | Second merge | Fourth merge |
| --- | --- | --- |
| Pass | 28 | 63 |
| Pass, stack not checked | 2 | 3 |
| Pass, with `tests/arm-static/libc.c` as one more file | | 3 |
| Pass, volatile global variables as ordinary memory | | 3 |
| Refused: needs `printf` | 44 | |
| Refused: needs `write`, `strlen`, `malloc`, `qsort` or `exit` | 5 | 1 |
| Refused: variable arguments (5), or instructions outside the verified set (3) | 5 | 8 |
| No reference, or undefined | | 3 |

The difference is lane arm's: since 24 December the test compiles a
`printf` written in C over `putchar` together with the program, as the
AArch64 lanes do. The theorem of the files without volatile variables is
`hosted_correct` (audit, entry 5); the library that is compiled with the
program is part of the program it speaks about. Lane arm's note has the
theorem of each mode.

## 7. Open, and the next step

- Lane typed's 45fd79e, bc2a7d8 and 4d26d03 are not merged; they wait for
  lane c2c's three steps (board, 29 December 00:55). To take them: revert
  commit 36ddb11 and merge `round3/typed`, then regenerate the AArch64
  copies.
- The audit did not reach lane elab's `Answers.until` (programs that end in
  `exit`) and lane arm's first state for volatile variables, and it read
  but did not test lane aarch64-back's theorems whose only premise is that
  the compiler wrote the file, all new on 29 December; see "Not reached" in
  the audit.
- Commits of the lanes after 01:21 on 29 December are not merged.
- The library caveats of the x86-64 raw-text theorems are properties of the
  statements, not defects: `%h` lengths follow CompCert's interpreter, and a
  model of `write` that can fail would need an environment to say when.
