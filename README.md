# LCC — Lean C Compiler

A port of [CompCert](https://compcert.org) — the formally verified C compiler
— from Coq/Rocq to **Lean 4**. The reference CompCert checkout lives one
directory up (`~/lcc`, AbsInt/CompCert master @ `a354849`); this project ports
it file by file, in dependency order, keeping CompCert's names and structure so
the two developments can be compared side by side.

**End goal:** restate and prove CompCert's top-level correctness theorem in Lean —

```
transf_c_program p = OK tp →
backward_simulation (Csem.semantics p) (Asm.semantics tp)
```

(`driver/Compiler.v:446`) — i.e. every observable behavior of the compiled
program is an acceptable behavior of the C source.

## Status

Wave134 (2026-10-08) completes with nineteen explicitly GPT-5.6 Sol workers.
Candidate `7b3f15a5c94d213274b18f6a2fb82dd273d2074b` passes all **11 engineering
acceptance gates** in one clean-commit run for **x86-64 Linux, standard ABI**.
The receipt covers the 2,233-job build, all 28 regression suites, 84/84 corpus
programs, 94/94 upstream cases, 84/84 debug cases, 168 canonical exports, and
twelve real Coq typechecks. The five principal theorem axiom sets remain
standard. Independent verification checks exact suite completion and all
10,160 artifact hashes; the earlier skipped-suite receipt is explicitly invalid.

This is a working, installed compiler accepted for the bounded engineering
scope in `docs/production-readiness.md`, not an all-platform or arbitrary-GCC-ABI
replacement or a public-distribution authorization. Exact candidate hashes,
installation paths, receipts, and trust boundaries are recorded in
`docs/progress/Wave134-Integration.md`. Documentation-only successor commits
do not change the identity of that validated candidate.

Wave133 (2026-10-07): all 25 GPT-5.6 Sol workers finished. The full library
and both executables build (2,133 jobs). Interpreter, debug, export, driver,
pipeline and harness smoke checks pass; export output also passes actual Coq
typechecking. The expanded corpus matches CompCert's stdout and exit status
on 71 of 72 programs; `48_vm` still times out during register allocation.
The full matrix precedes the final debug-counter and multi-input interpreter
fixes; targeted suites pass again after those fixes. See
`docs/progress/Wave133-Integration.md` for exact artifacts and limits.

Over 330,000 lines of Lean (47k of them the generated parser tables) and
more than 6,000 theorem/lemma declarations, with **zero `sorry`, zero
custom axioms, zero `native_decide`/`bv_decide`**. The library root and
executable targets are checked at integration checkpoints; see `PROGRESS.md`
for the current wave's build state. The compiler-correctness chain and Flocq real-number
theory are present. The root also exposes the Export serializers, Clight
normalizer, driver-planning API, and executable frontend/export adapters.
Both `lcc` and `clightgen` build and have executable smoke tests. The broader
all-target port remains in progress. The accepted x86-64 executable path reaches
preprocessing, parsing, verified compilation, assembly emission, assembly, and
linking, with the scoped corpus and regressions passing. Debug state passes through Cleanup,
Unblock, C2C and debug-aware assembly expansion into GNU DWARF emission.
The executable interpreter supports explicitly bounded First/Random/All modes
with quiet/default/full reduction traces. Allocation tracing and pragma
reservations are wired. Loaded PIC configuration and large-literal performance
are fixed with focused regressions. The full debug corpus now passes 84/84,
and diagnostics color passes real terminal/pipe checks. The scoped clean-candidate
engineering gate now passes. The lexer and pre-parser quadratic paths and
parser stream-tail closure growth are fixed; the formerly failing floating-point
case now passes. Independent readiness review
preserves the checker and now includes a rejected-oracle regression.
Canonical export now emits both modes for all
84 corpus sources; twelve representative generated modules typecheck in Coq.

The interpreter requires explicit limits, for example
`lcc -interp -quiet -interp-fuel 10000 -interp-string-limit 4096 input.c`.
Fuel counts transitions, or frontier levels with `-all`; string limits bound
individual interpreted C-string reads. `-trace` renders reduction states.
`-timings` reports frontend, backend and assembly CPU times; setting
`LCC_PROFILE_PASSES=1` additionally emits flushed pass/subphase diagnostics.

Historical validation (Wave 132): the full library plus both executables builds
successfully; 65 of 66 corpus programs match CompCert's output and exit status.
The VM case exceeds a 180-second compilation limit. See
`docs/progress/Wave132-Corpus.md` for the complete receipt and remaining work.

| Lean module | CompCert source | Contents |
|---|---|---|
| `LCC.Lib.Positive` | Coq stdlib `BinPos` | `Pos` binary positives (map keys, identifiers) |
| `LCC.Lib.Coqlib` | `lib/Coqlib.v` | `list_forall2`, `list_norepet`, `list_disjoint`, `align`/`floor`, `Plt`/`Ple` |
| `LCC.Lib.Maps`, `Intv`, `IntvSets`, `Heaps`, `FSetAVLplus` | corresponding `lib/*.v` | `PTree`/`PMap`/`IMap`/`ZMap`, proof-carrying interval sets, ordered heaps, and generic finite ordered sets |
| `LCC.Lib.Iteration`, `Wfsimpl`, `Postorder`, `Parmov` | corresponding `lib/*.v` | Well-founded/bounded iteration, graph postorder numbering, and a terminating verified parallel-move scheduler |
| `LCC.Lib.Integers` | `lib/Integers.v` | `I32`+`I64` over `BitVec`: algebra, testbit theory, extensions, shifts/rotates, power-of-two laws, and 64↔32 word bridges |
| `LCC.Common.Errors` | `common/Errors.v` | Error monad `Res` (+`LawfulMonad`), `bind_inversion`, `mmap` |
| `LCC.Flocq.Binary` | `flocq/IEEE754/Binary.v` | Payload-carrying `BinaryFloat` kernel, `Bopp`/`Babs`/`Bcompare` + lemmas, `Beq_dec` |
| `LCC.Flocq.Bits`, `LCC.Lib.Floats` | `flocq/IEEE754/Bits.v`, `lib/Floats.v` | Bit-level binary32/64 encoding, round trips, NaN normalization, word reconstruction, comparisons, and the current floating-point kernel |
| `LCC.Common.AST`, `Values`, `Memdata` | corresponding `common/*.v` | Program syntax, runtime values and operations, memory values, chunks, encoding, decoding, and injection relations |
| `LCC.Common.Memory` | `common/Memory.v` | Executable CompCert block memory plus load/store/alloc/free/drop theory, extensions, injections, composition, neutral injections, and unchanged regions |
| `LCC.Common.Globalenvs`, `Events` | corresponding `common/*.v` | Global environments and initialization; external-call/event semantics including volatile operations, malloc, annotations, builtins, finite and infinite traces |
| `LCC.Common.Smallstep`, `Behaviors` | corresponding `common/*.v` | Transition closures, divergence/reactivity, simulations, program behaviors, existence, and preservation |
| `LCC.Common.Linking` | `common/Linking.v` | Linkers, program matching, transformation link instances, language/pass composition, and link-list composition |
| `LCC.Common.Separation`, `Determinism`, `Subtyping` | corresponding `common/*.v` | Separation assertions and frame rules, deterministic-world behavior uniqueness, and executable subtyping solver |
| `LCC.Backend.Registers`, `Lattice`, `Kildall`, `Liveness` | corresponding `backend/lib/*.v` | Register maps/sets, finite-set semilattice, forward/backward worklist solvers, and executable RTL liveness analysis |
| `LCC.Backend.Cminor`, `CminorSel`, `Cminortyping` | corresponding `backend/*.v` | Complete Cminor/CminorSel syntax and semantics, lifting/binding infrastructure, big-step soundness, executable typing, and subject reduction |
| `LCC.X86.Op`, `SelectOp`, `SplitLong`, `SelectLong`, `SelectDiv`, `CBuiltins` | corresponding `x86/backend/*.v`, `x86/CBuiltins.ml` | x86-64 operation semantics, smart constructors, division selection, and processor-dependent builtin declarations |
| `LCC.X86.Machregs`, `Conventions1`; `LCC.Backend.Locations`, `Conventions` | corresponding `x86/backend/*.v` | Machine registers, locations/locmaps, ELF64 calling convention, argument layout, and tail-call feasibility |
| `LCC.Backend.RTL`, `RTLgen` | corresponding `backend/*.v` | Complete RTL language/semantics/analyses and executable proof-carrying CminorSel-to-RTL CFG generation |
| `LCC.Backend.Renumber`, `Tailcall`, `Inlining`, `Unusedglob` | corresponding `backend/*.v` | Executable CFG renumbering, tail-call optimization, bounded inlining, and unused-global elimination |
| `LCC.Backend.Inliningaux`, `Machregsnames`, `Fileinfo` | corresponding `backend/*.ml` | Explicit-state OCaml inlining heuristics, x86 register-name lookup, and pure GNU/Diab file-line directive rendering |
| `LCC.Backend.PrintAST`, `AisAnnot` | `common/PrintAST.ml`, `backend/AisAnnot.ml` | Pure AST/builtin pretty-print helpers and explicit-state AIS annotation parsing/rendering/validation |
| `LCC.Backend.PrintAsm` | `backend/PrintAsm.ml` | Explicit-state x86 assembly program/function/global rendering with pure string output and debug hook boundary |
| `LCC.Backend.*proof` | corresponding backend correctness files | Forward simulations for RTL generation, renumbering, tail calls, inlining, constant propagation, CSE, dead-code and unused-global elimination, allocation, tunneling, linearization, label cleanup, debugging, and stacking |
| `LCC.X86.*proof`, `Asm`, `Asmgen` | corresponding x86/backend files | Smart-constructor correctness, complete x86 assembly semantics and generation, plus the Mach-to-Asm simulation through `transf_program_correct` |
| `LCC.Cfrontend.Ctypes`, `Cop`, `Csyntax`, `Csem`, `Cstrategy`, `Cexec`, `Ctyping` | corresponding `cfrontend/*.v` | C type/layout and operator theory, nondeterministic/strategy/executable semantics, big-step soundness, and source typing/preservation |
| `LCC.Cfrontend.Initializers*`, `Clight*`, `Csharpminor`, `Cshmgen`, `Cminorgen*` | corresponding frontend files | Initializer translation, Clight/Csharpminor languages, executable lowering passes, and completed Cminor-generation correctness |
| `LCC.Driver.Compiler`, `Complements` | `driver/Compiler.v`, `driver/Complements.v` | Full executable whole-compiler pipeline, relational pass composition, `transf_c_program_match`, the top-level theorems `transf_c_program_correct` / `separate_transf_c_program_correct`, and the behaviour-level `transf_c_program_preservation` |
| `LCC.Export.ExportBase`, `ExportCtypes`, `ExportCsyntax`, `ExportClight`, `Clightnorm`, `ExportDriver` | `export/*.ml` / export interfaces | Root-exported pure Coq-source serializers for CompCert's C types, Csyntax, and Clight trees, explicit-state Clight normalization, and IO-free export option/output planning; the imports do not provide runtime parser, preprocessor, or file-output integration |
| `LCC.Debug.Debug`, `DebugInformation`, `DwarfTypes`, `DebugTypes`, `DwarfUtil`, `Dwarfgen`, `DwarfPrinter`, `DebugInformationAdapter`, `PrintAsmAdapter`, `DebugToAsm` | `debug/Debug.ml`, `DebugInformation.ml`, `DwarfTypes.mli`, `DebugTypes.mli`, `DwarfUtil.ml`, `Dwarfgen.ml`, `DwarfPrinter.ml` | Explicit-state debug collection, DWARF/source-debug models, entry traversal/generation, target-parameterized emission, collector-to-generator adaptation, and end-to-end assembly-printer hookup |
| `LCC.Flocq.Reals.*` | `flocq/Core/*.v`, `Calc/*.v`, `Prop/Round_odd.v` | The real-valued Flocq theory over Mathlib's `ℝ`: Raux, Defs, Round_pred, Float_prop, Generic_fmt, FLT (incl. FIX/FLX), Digits, Ulp, Round_NE, Bracket, Operations, CalcRound/CalcDiv/CalcSqrt, Round_odd |
| `LCC.Flocq.Reals.BSN`, `BSN_Arith`, `BSN_DivSqrt`, `BSN_Compare` | `flocq/IEEE754/BinarySingleNaN.v` (+ `Binary.v`) | `B2R`, `generic_format_B2R`, `binary_round_aux_correct`, `binary_normalize_correct`, and `Bplus/Bminus/Bmult/Bdiv/Bsqrt/Bfma/Bcompare_correct` against the computable kernel |
| `LCC.Lib.IEEE754_extra*` | `lib/IEEE754_extra.v` | Kernel half (Mathlib-free) plus the real-valued half: `integer_representable`, `BofZ_*`, `ZofB_*`, `Bconv_*`, `Bexact_inverse_correct`, `Bparse_correct`, `BofZ_round_odd` — 100 % of the file |
| `LCC.MenhirLib.*` | `MenhirLib/*.v` | Alphabet, FSetAVL, Grammar, Automaton, the safety/completeness validators with soundness, the LR(1) interpreter with `parse_correct`/`parse_complete`/`unambiguity` |
| `LCC.Cparser.Cabs`, `Parser*`, `ExtendedAsm` | `cparser/Cabs.v`, `cparser/Parser.v`, `cparser/ExtendedAsm.ml` | C abstract syntax, generated LR(1) parser, and explicit-hook GCC extended-asm lowering |
| `LCC.Export.Ctypesdefs`, `Csyntaxdefs`, `Clightdefs` | `export/*.v` | Generated-program type helpers, program constructors, and scoped identifier notations |

Design notes live in `docs/`; the per-wave engineering notes in
`docs/progress/`; the handover protocol in `PROGRESS.md`.

### Coverage: CompCert `.v` files with no same-named Lean module

| `.v` | where it went |
|---|---|
| `common/Memtype.v` | merged into `LCC/Common/Memory.lean` |
| `backend/Asmgenproof0.v` | merged into `LCC/X86/Asmgenproof.lean` |
| `x86_64/Archi.v` | `Archi` namespace in `LCC/Common/AST.lean` (+ `Lib/Floats.lean`); TODO(archi) to split out |
| `x86/extractionMachdep.v` | extraction directives only — nothing to port |
| `flocq/Core/Core.v` | re-export file — nothing to port |
| `flocq/Core/FIX.v`, `FLX.v` | inside `LCC/Flocq/Reals/FLT.lean` |
| `flocq/Core/FTZ.v`, `Calc/Plus.v`, `Prop/{Div_sqrt,Mult,Plus}_error.v`, `Double_rounding.v` | unused by CompCert and by the Flocq files it uses — not ported |
| `flocq/Calc/Div.v`, `Sqrt.v` | `LCC/Flocq/Reals/CalcDiv.lean`, `CalcSqrt.lean` |
| `flocq/IEEE754/BinarySingleNaN.v` | `LCC/Flocq/Reals/BSN*.lean` (the computable kernel is `LCC/Flocq/Binary.lean` + `Round.lean`) |
| `flocq/Prop/Relative.v` | its one use (`relative_error_FLT_ex` in `Bsqrt_correct_aux`) was replaced by a direct bound — not ported |
| `flocq/Prop/Sterbenz.v` | its one use (`ZofB_minus`) has a private `sterbenz_aux` in `IEEE754_extra_reals2.lean` — not ported as a file |

## Building

```sh
bash tools/build.sh
```

The wrapper checks the large generated parser-validator proofs one module at
a time before building `LCC`, `lcc`, and `clightgen`. Ordinary unrestricted
parallel rebuilding of those proofs can exhaust memory: individual retained
checks have reached about 22 GiB resident memory in this run, before host
overhead. The wrapper defaults to two Lean threads and a 40 GiB per-process
virtual-memory cap; that cap is not a total host-memory guarantee. See
`tools/build.sh --help` for overrides. The pinned toolchain is in
`lean-toolchain`. Scheduling and resource bounds do not replace proof checking.

One external dependency: **Mathlib** (tag `v4.32.1`, matching the pinned
toolchain), allowed by user decision on 2026-08-23 after the flocq-reals work
genuinely needed a real-number layer. Ground rules: Mathlib supplies the ℝ
substrate (analysis, ordered fields, `Int.log`) for `LCC/Flocq/Reals/`; its own
floating-point theory (`Mathlib.Data.FP.Basic`) stays unused (see
docs/flocq-strategy.md §2.1); existing modules do not retroactively grow
Mathlib imports without need — `by_contra`/`push_neg`-style conveniences are
not a reason.

## Porting roadmap (dependency order)

1. **`lib/`** — Coqlib, Maps (PTree/PMap), Integers, Floats, Iteration, Lattice, Ordered, UnionFind
2. **`common/`** — AST, Values, Memdata, Memory, Globalenvs, Events, Smallstep, Behaviors, Determinism, Linking
3. **One pass end-to-end** — completed for Cminorgen, RTLgen, and the backend optimization passes
4. **Frontend** (Csem → Clight → C#minor → Cminor) and **backend** (RTL → … → Asm) passes — continue closing parser elaboration, C2C, and register-allocation gaps
5. **Driver** — finish executable pass composition and audit the full `transf_c_program_correct` chain against the completed frontend/backend
6. **Flocq reals + verified parser** — done (2026-08/09): Flocq's real-valued theory over Mathlib, `IEEE754_extra.v` complete, MenhirLib + the generated C parser kernel-checked
7. Extraction analogue: LCC is *written in* Lean, so the compiler executes directly (`lake exe`) — no extraction step needed, but the unverified glue (lexer/pre-parser feeding `translation_unit_file`, assembler output) still needs building

Resolved design questions (history in `docs/`):
- **Floating point**: computable kernel first, then Flocq's real theory over Mathlib (allowed by user decision 2026-08-23; `docs/flocq-strategy.md`, `docs/progress/Flocq-*.md`)
- **Parser**: MenhirLib ported in full; the generated automaton is validated by kernel reduction, one process per validator conjunct (`docs/progress/Parser-translation.md`)
- **License**: CompCert is dual-licensed (INRIA non-commercial / AbsInt commercial); most of `lib/` and `common/` carry LGPL/dual headers — resolve before any public release

## Conventions

- One Lean module per CompCert `.v` file, same name where possible; every
  def/theorem carries a doc comment naming its Coq counterpart.
- CompCert's tactic proofs are re-proved with Lean tactics (`omega`, `simp`,
  `grind`, `decide`, `fun_induction`) — proof *scripts* are not translated
  mechanically, only statements are.
- `sorry` is forbidden; unported theorems are dropped with a `-- TODO` marker
  rather than stated unproven.
