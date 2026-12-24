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

See the table in section 6; it is filled from the logs of the runs.

## 4. Defects of LCC that CompCert does not have

All fixed in the x86-64 sources in commit 261788d; the AArch64 and ARM copies
are regenerated from them.

| # | Defect | Smallest sign | Fix | Regression test |
| --- | --- | --- | --- | --- |
| 1 | `-fstruct-passing`: the pass numbered its temporaries from 1 again, so `_res` could be a variable of the program | 32 calls of a function that returns a structure, and a global `_res`: gcc 1, ccomp 1, lcc 11 | `FrontendHook.transformWithDebug` hands the counter of fresh identifiers from Unblock to PackedStructs to StructPassing | `tests/fresh-identifiers.sh`: `result`, `argument`, `both` |
| 2 | `-fpacked-structs`: the same, and the counter started at 0 in every function (found here; in no lane's note) | 200 uses of `r += (g.a += 1)` on a byte-swapped field and a global `t`: ccomp 5, lcc 93 | `PackedStructs.programWithGensym` | the same script: `packed`, `both` |
| 3 | Order of evaluation in `Regalloc` (twin registers of a split 64-bit value, split builtin arguments) | other registers than CompCert on 32-bit targets; not reached on x86-64 | right to left, as OCaml | `tests/RegallocOrder.lean`, on the ARM copy |
| 4 | Order of evaluation in `PackedStructs` and `Transform.stmt` (found here) | `-dc` names the temporaries `t__1`, `t__2` in the other order; same code | right to left, as OCaml | `tests/fresh-identifiers.sh`: `order` |
| 5 | `Elab`: a call of a function without a declaration was replaced by the name of the function (reported by lane aarch64-front) | `int g = 3; int main(void) { h(4); return g; } int h(int x) { g = g + x; return 0; }`: ccomp 7, lcc 3 | `pure` for `return` | `tests/frontend-defects.sh`: `call` |
| 6 | `ExtendedAsm`: `%[name]` was not replaced (lane aarch64-front) | `__asm__("movl %[src], %[dst]" : [dst] "=r" (w) : [src] "r" (v))`: the assembler refuses lcc's output | recognise `[` | the same script: `operand` |
| 7 | `Interp`: `printf` printed and counted each byte from 128 on as two (lane aarch64-front) | `printf("caf\xc3\xa9 \xff\x80|\n")`: ccomp writes 10 bytes and returns 10, lcc wrote 14 and returned 14 | characters of the output are bytes | the same script: `bytes` |

Results on the fixed compiler: `tests/fresh-identifiers.sh` 5 of 5 (value,
assembly and `-dc` output equal to ccomp), `tests/frontend-defects.sh` 3 of
3, `tests/RegallocOrder.lean` passes, `tests/run.sh` 84 of 84 byte-identical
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
