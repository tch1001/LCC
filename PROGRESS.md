# LCC Porting Progress & Handover

**Purpose:** living handover document. Any agent (or fresh Claude session) must be
able to resume the port from this file alone. Updated and committed after every
wave. If you are a fresh session: read this file, README.md, and
`~/.claude/projects/-home-degen2/memory/lcc-lean-c-compiler.md`, then continue
the protocol below.

## The mission (user mandate, 2026-07-28)

Port ALL of CompCert (Coq checkout at `~/lcc`, x86_64 target) to Lean 4 in this
repo, fully automated: run waves of 3–5 parallel subagents on disjoint files,
verify + integrate + **git commit after every wave**, update this file, launch
the next wave. Continue until the whole compiler + proofs are ported (final
target: `transf_c_program_correct` in Lean) or the user interrupts. Speed is
the priority; the 15-agent-per-wave guideline may be exceeded when tasks are
genuinely disjoint.

## Protocol per wave

1. When wave agents finish: `~/.elan/bin/lake build` (full), fix small
   integration issues directly (bigger breakage → dedicated fix-agent).
2. Audit: `grep -rn "sorry\|^axiom\|native_decide\|bv_decide" LCC/` must stay
   empty, and `#print axioms LCC.Compiler.transf_c_program_correct` must list
   only `propext, Classical.choice, Quot.sound`.
3. Update the status table below + README table; `git add -A && git commit`
   (message: wave summary; keep the Co-Authored-By/Claude-Session trailer
   convention from `git log`).
4. Launch next wave from the queue below (adjust from agent reports — agents
   discover corrections, e.g. missing deps; fold their reported TODOs into the
   queue). Every agent prompt must include the boilerplate below.
5. Schedule a fallback wakeup (~30 min) in case notifications are lost.

## Agent prompt boilerplate (include in every spawn)

- Project: /home/degen2/lcc/lean-c-compiler, Lean 4.32.1, lake. Coq source of
  truth: /home/degen2/lcc. Mathlib (v4.32.1) is a dependency since 2026-08-23
  (user decision) and may be imported by `LCC/Flocq/Reals/*` and other
  reals-side files; the computable kernel files (`LCC/Flocq/Binary.lean`,
  `Round.lean`, `Bits.lean`, `Lib/IEEE754_extra.lean`, `Lib/Floats.lean`) and the
  compiler proper stay Mathlib-free.
- Style: namespace LCC, CompCert names kept, every def/theorem doc-commented
  with its .v counterpart, Coq Z→Lean Int. Read 2–3 existing modules first.
- NO `sorry`, NO axioms, NO `native_decide`, NO `bv_decide`: fully prove or drop
  with `-- TODO(<topic>)` comment. Acceptance test is `#print axioms` on the
  main theorems: only `[propext, Classical.choice, Quot.sound]`.
- Build own module: `~/.elan/bin/lake build LCC.<Module>`; on lake lock
  contention (parallel agents) sleep a few seconds and retry. Iterate to green.
- Edit ONLY your assigned file(s) + your import line in LCC.lean (re-read
  LCC.lean immediately before editing; preserve other agents' lines).
- **On completion, write `docs/progress/<Module>.md`**: what's ported/proved,
  what's TODO with reasons, gotchas for the next agent on this file. (Distinct
  file per agent — never edit a shared progress file.)
- Do not git commit (the orchestrator commits).

## Status (2026-08-19 — final frontend/driver integration checkpoint)

The tree now contains more than 200,000 Lean lines and 4,800 named
theorem/lemma/remark declarations.  The forbidden-declaration scan remains
empty on the current checkpoint set.  The frontend proof modules
(`SimplExprproof`, `SimplLocalsproof`, `Cshmgenproof`) are at EOF and imported
via `LCC.lean`, and `LCC.Driver.Compiler` now includes:
`transf_c_program_match`, `transf_c_program_correct`, and
`separate_transf_c_program_correct`.
This checkpoint is package-and-commit ready.

Completed and imported:

- the common semantic foundation (memory, global environments, events,
  linking, small-step simulations, behaviors, determinism, separation);
- all executable backend IRs and passes from Cminor/CminorSel through x86 Asm;
- the backend correctness chain through RTLgen, optimization, allocation,
  linearization/stacking, and Mach-to-Asm generation;
- the x86 smart-constructor stack and its proof modules;
- frontend C types/operators/syntax, Csem/Cstrategy/Cexec, Clight/Csharpminor,
  initializers, SimplExpr/SimplLocals/Cshmgen/Cminorgen, Ctyping, and the
  completed Cminorgen proof;
- `Driver.Compiler` executable whole-program pipeline plus generic optional
  pass/link/simulation infrastructure.

Current frontier:

1. No active proof-module frontier remains.
2. Pre-experiment hardening: final aggregate/hygiene checks and commit packaging.

Exact next integration sequence:

1. rerun full aggregate checks on this committed checkpoint;
2. run the final hygiene sweep (`git diff --check`, `sorry/axiom/unsafe` scan);
3. add and commit this checkpoint; then push to the configured remote branch for experimentation.

## Gotchas (accumulated)

- `Empty` and `Float32` clash with core Lean names → `.Empty` dot-patterns,
  `Float32'`.
- This CompCert revision (a354849): `xtype` not `rettype`; size_chunk/align_chunk
  are in Memdata.v not AST.v; MemoryChunk includes Mbool.
- Archi stub (`Archi.ptr64 := true`, `Ptrofs := BitVec 64`) lives in AST.lean
  with TODO(archi) — replace with real LCC/Archi.lean when porting x86 Op.
- Proof-pattern that crushes trie/case-explosion goals:
  `induction i generalizing m <;> cases m <;> simp_all [defs]`; also
  `fun_induction`, bit-level `BitVec.eq_of_getLsbD_eq` + `omega`.
- Coq's `Z.div` is floor-div; Lean `Int./` is Euclidean — equal for positive
  divisors (Coqlib.lean documents this).
- lake builds by parallel agents contend on a lock — sleep/retry loops work.

## Usage-outage recovery

Everything needed to resume is in: this file, README.md, docs/progress/*.md,
in-file `-- TODO` comments, and git history (commit after every wave — check
`git log` and `git status` for a possibly-uncommitted in-flight wave).

## Audit 2026-08-23 — the sorry/axiom scan was not sufficient

An independent check of the 2026-08-19 checkpoint confirmed the good news: `#print
axioms LCC.Compiler.transf_c_program_correct` shows **no `sorryAx`**. The top-level
theorems are genuinely proved, and the `*Oracle` / `*Heuristic` typeclasses are
`Type`-valued data (faithful stand-ins for CompCert's OCaml-realized `Parameter`s),
not propositional assumptions smuggled past the grep.

But the protocol's step-2 gate — `grep -rn "sorry\|^axiom"` — **cannot see
`native_decide` or `bv_decide`**, and 25 such axioms reach the top-level theorem:

| Site | Count | Reaches top theorem |
|---|---|---|
| `LCC/X86/ConstpropOpproof.lean` (float ×2 lemmas) | 10 | yes |
| `LCC/Common/Globalenvs.lean` (`store_zeros_read_as_zero`, 1 site) | 11 axioms | yes |
| `LCC/X86/SplitLongproof.lean` | 6 | not observed |
| `LCC/X86/{SelectOp,SelectLong,SelectDiv}proof.lean` | 1 each | yes |
| `LCC/Backend/Constpropproof.lean` | 1 | yes |

These trust native compiler evaluation rather than the kernel — a materially larger
TCB than CompCert's Coq proof, which uses no such escape. **Amend the step-2 gate to:**

    grep -rn "sorry\|^axiom\|native_decide\|bv_decide" LCC/

and treat `#print axioms LCC.Compiler.transf_c_program_correct` as the real
acceptance test: it should list only `propext, Classical.choice, Quot.sound`.

Also found missing, despite the "complete" checkpoint: `driver/Complements.v` (11
results, incl. `transf_c_program_preservation` — the behaviour-level statement of
correctness) and `lib/IEEE754_extra.v`. Confirmed NOT missing, merely merged
elsewhere: `Archi` (into `Common/AST.lean`), `Asmgenproof0` (into
`X86/Asmgenproof.lean`), `Memtype` (into `Common/Memory.lean`).

### Wave 2026-08-23 — COMPLETE (5/5 landed)

**All 25 native-evaluation axioms are gone.** Verified independently by the
orchestrator, not merely reported by agents:

    'LCC.Compiler.transf_c_program_correct' depends on axioms:
      [propext, Classical.choice, Quot.sound]
    'LCC.Compiler.separate_transf_c_program_correct' depends on axioms:
      [propext, Classical.choice, Quot.sound]
    'LCC.Complements.transf_c_program_preservation' depends on axioms:
      [propext, Classical.choice, Quot.sound]

Those three are Lean's standard axioms. `LCC/Driver/Compiler.lean` was NOT touched
by this wave, so the footprint got clean by fixing proofs, not by restating goals.
Full build green (144 jobs); repo-wide scan for
`sorry|axiom|native_decide|bv_decide` is empty.

Landed:
- `Globalenvs.store_zeros_read_as_zero` — 11 axioms. Coq closes these 11 chunk
  cases by plain conversion; the port had reached for the native evaluator where
  a kernel `rfl` sufficed.
- `ConstpropOpproof` — 10 axioms. **Root cause worth remembering:** `Pos.ofNat2`
  (`LCC/Flocq/Bits.lean`) is defined by well-founded recursion, so it compiles to
  `WellFounded.fix` and the kernel cannot reduce `Pos.ofNat2 (2^52)` — `whnf`
  sticks on the opaque `Acc.rec`. Plain `decide` does not merely get slow there,
  it fails. Fix: represent mantissas as structural shifts so no big literal ever
  enters a proof term. Any future big-literal float goal hits this same wall.
- 9 `bv_decide` sites across `SplitLongproof` + three `Select*proof` — replaced by
  a real reconstruction of CompCert's `Z_one_bits` summation argument as induction
  on prefix length over `BitVec`.
- `Constpropproof.transf_ros_correct` — 1 axiom; `I64.eq_true` already existed.
- **`LCC/Driver/Complements.lean` (NEW)** — all 11 results proved, none dropped,
  statements faithful to `driver/Complements.v`, oracles taken as section
  `variable [...]` binders (NOT locally-declared instances, which would have
  pinned the result to a degenerate compiler).
- **`LCC/Lib/IEEE754_extra.lean` (NEW)** — honest partial: 21 CompCert decls fully
  proved; `Bexact_inverse_correct` partial; **51 dropped**, grouped under 9
  `-- TODO(flocq-reals)` comments. A raw TODO count therefore understates the
  remaining work ~5x.

### Wave 2026-08-23b — cleanup wave COMPLETE (3/4; MenhirLib agent died on session limit, relaunching)
- Behaviors sections rehomed: Complements.lean 1053 -> 338 lines; bigstep lemmas now
  stated against Smallstep.BigstepSemantics as Behaviors.v does (more faithful).
- one_bits consolidation: foldr_bits_all + helpers public in Integers.lean;
  I32.one_bits_decomp / I64.one_bits'_decomp close the old TODO; three Select*proof
  files are one-line applications. Left on the table: SelectLong.lean:283 private
  one_bits' can be re-pointed at I64.one_bits'.
- Float dedupe: FloatConv's binary_round_aux_exact/shr_fexp_exact de-privatised
  (note: they live in namespace Float32' — consider rehoming); ConstpropOpproof
  duplicates deleted; Floats.from_parsed/exact_inverse defined via
  Bparse/Bexact_inverse (IEEE754_extra now in the root import graph);
  SelectDiv.exact_inverse re-pointed at the shared def.
- POLICY CHANGE (user, 2026-08-23): Mathlib is now ALLOWED. Being integrated at tag
  v4.32.1 (matches pinned toolchain). The real-number layer for flocq-reals TODOs
  builds on Mathlib's reals; Mathlib's own FP theory remains unusable for our purposes.
- Parser plan: Parser.v (40,866 lines) is generated data whose proofs are two
  VM-checked validator booleans + two applications of parse_correct/parse_complete.
  Lean has no VM-checked kernel cast, so either the validators must stay kernel-
  reduction-friendly or we accept exactly two quarantined native_decides there.
  Decide when the interpreter wave lands.

### Wave 2026-08-24 — parser foundations + reals substrate COMPLETE
(Both agents died once at a session limit and were resumed from their partial
files; salvage worked — brief the resumption with exact per-file state.)

- **MenhirLib foundations** (7 files, all green, zero drops): Alphabet, FSetAVL
  (genuinely required — Coq's Validator_complete instantiates FSetAVL/FMapAVL;
  bare-AVL, soundness-only, kernel-fast), Grammar, Automaton, Validator_classes,
  Validator_safe, Validator_complete, plus Cparser/Cabs (string:=String,
  char_code:=Nat, loc:={filename,lineno}; `attribute'` for the keyword clash).
  Coq derives validators via IsValidator typeclass search + Hint Extern; Lean
  writes is_safe/is_complete out with the derivation's computational shape and
  proves soundness directly (mapping table in Validator_*.lean headers).
  KERNEL-REDUCIBILITY VERIFIED: zero WellFounded/termination_by in the tree;
  toy automata validate end-to-end by `rfl` (orchestrator reproduced).
  safe_is_validator / complete_is_validator: [propext, Quot.sound].
- **Flocq/Reals substrate** (7 files over Mathlib ℝ, all green): Zaux (needed
  slice), Raux 130/168, Defs 12/12, Round_pred 29/78 (DN/UP/N core),
  Float_prop 32/36, Generic_fmt COMPLETE minus 4 (incl. full monotonicity
  family, all five round_*_pt theorems, Znearest theory, Inclusion section),
  FLT/FLX/FIX 42/65 (minus ulp/succ/pred/NE, queued). Every drop has a
  TODO(flocq-reals). Docs: docs/progress/Flocq-Reals-substrate.md has the
  per-file tables, the Mathlib mapping contract, and the B2R-wave briefing.
- export/ defs landed earlier in the wave (commit 7086cf2).
- Full build: 1,155 jobs green (Mathlib now in the closure). Top-level
  theorems unchanged: [propext, Classical.choice, Quot.sound].

### B2R-wave risks (from the substrate agent, keep in the next briefs)
1. mag 0 = 1 here vs unspecified in Coq — reorganize Binary.v proofs that
   destruct mag before the x ≠ 0 hypothesis; do not transcribe.
2. The Zdigits bridge (generic radix vs kernel's Pos.digits2) crosses the
   canonical_mantissa ↔ canonical equivalence; Digits.v port is the
   schedule risk — do it FIRST in the next wave.
3. unfold-round/F2R proofs are defeq-brittle across Mathlib bumps — use the
   helper lemmas (round_eq_fexp, Znearest_eq_DN/mid/UP, ...).

### Queue for the next wave
1. Move the four behaviour sections (`BACKWARD_SIMULATIONS`, `ATOMIC`,
   `INF_SEQ_DECOMP`, `BIGSTEP_BEHAVIORS`) out of `Complements.lean` into
   `LCC/Common/Behaviors.lean` — they were missing from it entirely and are not
   Complements-specific. Mechanical move.
2. Lift `foldr_bits_all` + 3 helpers into `LCC/Lib/Integers.lean` (currently
   duplicated privately in three `Select*proof` files); closes the existing
   `TODO: one_bits_decomp` at `Integers.lean:1586` and collapses each
   `one_bits*_decomp` to one `exact`.
3. De-privatise `binary_round_aux_exact` / `shr_fexp_exact` in
   `LCC/Flocq/FloatConv.lean`; delete the duplicates in `ConstpropOpproof.lean`.
4. Close `Floats.lean:519,735` (`from_parsed`, `exact_inverse`) with the new
   `Bparse` / `Bexact_inverse`; `X86/SelectDiv.lean:291` duplicates the latter.
5. Decide the `flocq-reals` question: 51 IEEE754_extra decls and the `B2R`
   conjuncts of `Bexact_inverse_correct` need a real-number layer. Options are a
   quarantined axiom set per `docs/flocq-strategy.md`, or relaxing the no-Mathlib
   policy for this corner. **User decision — do not pick unilaterally.**

Gotchas recorded this wave: `cases` fails on the coinductive `Forever*` predicates
unless `step`/`ge` are free variables (use the `foreverSilent_inv` helpers);
`by_contra`/`push_neg` are Mathlib — use `Classical.byContradiction`.

### Waves 2026-08-29/30 — Flocq reals + MenhirLib complete (all committed)
Per-wave detail is in docs/progress/*.md (file named in parentheses):
- Flocq Digits + kernel digit bridge `Zdigits2_Zdigits` (Flocq-Digits.md).
- Flocq Ulp 100% and Round_NE 100%, incl. the Rnd_NG half of Round_pred
  (Flocq-Ulp-RoundNE.md).
- Flocq Calc layer complete: Bracket, Operations, CalcRound, CalcDiv, CalcSqrt
  (Flocq-Calc.md; the file also lists the bridges promised to the B2R wave).
- MenhirLib complete: Interpreter, Interpreter_correct, Interpreter_complete,
  Main incl. `parse_complete` + `unambiguity` (MenhirLib-interpreter.md,
  MenhirLib-complete.md).
- B2R wave 1: `LCC/Flocq/Reals/BSN.lean` — SF2R/B2R, generic_format_B2R,
  shr_truncate, binary_round_aux_correct, binary_round_correct,
  binary_normalize_correct, BofZ_correct (Flocq-BSN.md §4 = frontier).
- Coverage note: `flocq/Prop/*` (Sterbenz, Relative, …) are only used by
  Flocq-internal proofs that LCC re-derives differently; FIX/FLX live in
  FLT.lean; Calc/Div,Sqrt are CalcDiv/CalcSqrt; BinarySingleNaN is BSN.lean.

### Wave 2026-08-30/09-04 — the generated C parser (Parser-translation.md)
`tools/translate_parser.py` translates the 40,866-line menhir-generated
`cparser/Parser.v` into `LCC/Cparser/Parser_tables1..7.lean` (47k lines, all
green in <1 min total) and `LCC/Cparser/Parser.lean` (automaton, 13 validator
conjuncts each closed by `decide +kernel` — ordinary kernel reduction, no
axioms — `translation_unit_file` + correctness/completeness theorems).
Representation change that made it feasible: `noninitstate := Fin 664`, all
state-keyed tables as balanced `if n < k` trees, state sets as bitmasks
(rationale + measurements in the doc). Cabs.lean `Tenum` fixed to Coq's
left-nested product. The agent died before building Parser.lean; the
orchestrator is running that build now (2026-09-04) — expected ~10–15 min,
~16 GB peak. `Parser.v` is the last `.v` file of cparser/; the lexer and
Elab are OCaml (unverified) in CompCert too.

### Wave 2026-09-04/05 — COMPLETE: BSN arithmetic, IEEE754_extra reals, Round_odd, verified C parser
All landed, full build green (1,723 jobs), repo scan for
`sorry|axiom|native_decide|bv_decide` empty, and (orchestrator-verified)
`transf_c_program_correct`, `separate_transf_c_program_correct`,
`transf_c_program_preservation` at `[propext, Classical.choice, Quot.sound]`.

- `LCC/Flocq/Reals/BSN_Arith.lean` (956 ln): shr_limit, Bmult_correct(_aux),
  Fplus_naive_correct, sign_plus_overflow, Bplus_correct, Bminus_correct,
  Bplus/Bmult_commut. Nothing dropped. (Flocq-BSN-Arith.md)
- `BSN_DivSqrt.lean` (520 ln): Bdiv_correct(_aux), Bsqrt_correct(_aux); the
  shared SF2B-transport lemmas (is_nan/is_finite/Bsign/B2SF_SF2B,
  B2R_build_nan, B2SF_of_is_nan) live HERE — Arith and Compare import it.
  Coq's use of Prop/Relative.v was replaced by a direct bound. (…-DivSqrt.md)
- `BSN_Compare.lean` (734 ln): B2R_Bopp/Babs, Bcompare_correct, Beqb/Bltb/
  Bleb_correct, Bfma_correct, Bone, Bmax_float, Bnormfr_mantissa. Unported
  on purpose (CompCert never uses them): Bnearbyint, Btrunc, Bldexp, Bfrexp,
  Bulp, Bsucc, Bpred. (…-Compare.md)
- `LCC/Lib/IEEE754_extra_reals.lean` (1,110 ln, 38 decls) +
  `IEEE754_extra_reals2.lean` (655 ln, 9 CompCert decls): every dropped
  IEEE754_extra declaration except the Round_odd family. (IEEE754_extra-reals*.md)
- `LCC/Flocq/Reals/Round_odd.lean` (907 ln, all 40 decls of Prop/Round_odd.v)
  + `LCC/Lib/IEEE754_extra_odd.lean` (round_odd_flt/fix, Zrnd_odd_int' — the
  prime because Flocq's own Zrnd_odd_int is a different lemma — and
  BofZ_round_odd). **IEEE754_extra.v is now 100 % ported.** (Flocq-Round_odd.md)
- **The verified C parser is built.** Parser-translation.md has the full
  story: the single-module design was OOM-killed at 58 GB; now one module per
  validator conjunct (`Parser_v_*.lean`), and `is_non_terminal_closed` alone
  needed a further state-range split (16 chunks, `Validator_complete_split.lean`
  provides the `forallb_items`/`&&` factoring and the glue theorem). Per-chunk
  cost 1.3–1.8 min, 13–19 GB. `parser_safe`/`translation_unit_file_correct`:
  `[propext, Quot.sound]`; `parser_complete`/`_complete`: standard three.
  `import LCC.Cparser.Parser` is in LCC.lean. Emitter: `tools/translate_parser.py`.
  **Never build the parser closure with default `lake` parallelism** — two
  heavy modules at a time is the limit on 62 GB (drivers in the doc).
- In flight at commit time: `LCC/Lib/Floats_reals.lean` (real-valued half of
  lib/Floats.v; agent fixing 5 build errors; NOT wired into LCC.lean yet).

Wave lessons: (1) agents die at session limits mid-file — always build the
orphaned file yourself first; twice the file was already green or one fix
away. (2) Sibling agents duplicate helper lemmas (SF2B transport, B2R_of_is_nan)
and only the root build catches it — dedupe toward one owner file.
(3) `decide +kernel` memory is per-process, not per-declaration: split modules.

### Follow-ups 2026-09-05 (commits 350b80b, c55b6a3, 0fb21cc)
- Cleanup: FloatConv's generic rounding lemmas rehomed to `LCC.Flocq`;
  `SelectLong` uses `I64.one_bits'`; X86 proof files lost their private
  copies (cleanup-2026-09-05.md). README rewritten: status, module table,
  coverage audit of every `.v` without a same-named `.lean`.
- Flocq substrate markers closed (+71 decls; Flocq-Reals-markers.md). Two
  precise markers remain: `Rnd_NG_unique`, and 11 FLX/FLT ulp/succ/pred
  exact-shift lemmas that need Ulp above FLT.
- `LCC/Lib/Floats_reals.lean` green and wired (53 public theorems;
  Floats-reals.md). 5 `TODO(floats-wave4)` items need `IEEE754_extra_odd`
  — agent in flight at commit time.
- Full build 1,724 jobs; standard axioms throughout.

### 2026-09-05 wrap-up (commits b3882ae, 91cd19a, and this one)
- Archi module (`LCC/X86/Archi.lean`), stray "move to" markers closed;
  `FLT_ulp.lean` closes the last substrate markers; the 17 discharged
  IEEE754_extra TODOs are now `PORTED(...)` pointers.
- `Floats_reals.lean` complete: all 47 real-valued lib/Floats.v theorems
  proved (58 public theorems incl. aliases), round-to-odd family via
  `IEEE754_extra_odd`. Needs `Mathlib.Data.Int.Bitwise` (core has no Int
  bitwise ops). Gotchas in Floats-reals.md §4 (`exponentiation.threshold`
  for `2^1024` in norm_num; `BitVec.toNat_add_of_lt` avoids the kernel
  deep-recursion trap).
- **`grep -rn "TODO(" LCC/` is EMPTY.** Full build 1,733 jobs; standard
  axioms on the top-level theorems and every spot-checked new declaration.

### State of the port (2026-09-05)
Every `.v` of CompCert's x86_64 build that has proof content is ported
(README "Coverage" table explains the remaining basename mismatches), with
Flocq's real theory and the verified parser included. What is NOT Lean:
the OCaml parts of CompCert (lexer/pre-parser, Elab, C2C, the assembler
printer, the driver) — CompCert does not verify them either.

## Phase 2 (user decision 2026-09-06): port CompCert's OCaml so LCC runs end to end

The user wants "literally a C compiler at the end of the day": everything
CompCert does in OCaml (because Coq extracts to OCaml) gets written in Lean,
so `lake exe lcc file.c` works. This is UNVERIFIED GLUE, exactly as in
CompCert; the verified core is untouched. ~30k lines of OCaml, ~18k on the
critical path. File headers say "Port of <X>.ml (OCaml, unverified in
CompCert too)". Glue rules: pure Lean, `partial def` OK, no sorry/axiom/
native_decide/bv_decide, OCaml names kept, doc-comment ↔ OCaml counterpart,
mutable OCaml state → StateM/Except, one docs/progress/<X>.md per file group.

Pipeline (CompCert `driver/Frontend.ml`, `cparser/Parse.ml`, `driver/Driver.ml`):
`gcc -E` → Lexer (Lexer.mll) → pre-parser (pre_parser.mly, classifies
identifiers) → verified `translation_unit_file` → Elab (Cabs → C AST) →
Unblock → [SwitchNorm] → [PackedStructs] → [StructPassing] → Rename →
C2C (C AST → Csyntax) → verified `transf_c_program` (oracles: Regalloc,
RTLgenaux, Selectionaux, Linearizeaux, Inliningaux, …) → Asmexpand →
PrintAsm/TargetPrinter → `as`/`ld`.

### Wave OC-1 — IN FLIGHT (7 agents, disjoint new files)
1. `LCC/Cparser/Lexer.lean` ← Lexer.mll (interface: `LCC/Cparser/Pretoken.lean`,
   written by the orchestrator: `PreToken = tok Parser.token | name id loc`).
2. `LCC/Cparser/Preparser.lean` ← pre_parser.mly + Lexer.mll's context machinery;
   `classify : List PreToken → Except String (List Parser.token)`.
3. `LCC/Cparser/{C,Diagnostics,Machine,Env,Cutil,Ceval}.lean` ← C.mli, Diagnostics,
   Machine, Env, Cutil, Ceval (foundation for Elab/C2C).
4. `LCC/Backend/{XTL,Splitting,IRC,Regalloc}.lean` + `instance RegallocOracle`.
5. `LCC/Backend/{RTLgenaux,Selectionaux,Linearizeaux,Inliningaux}.lean`,
   `LCC/Common/{Switchaux,Sections}.lean`, `LCC/X86/{CBuiltins,Machregsaux}.lean`,
   `LCC/Driver/Clflags.lean` + the instances of every oracle typeclass.
6. `LCC/Backend/Asmexpandaux.lean`, `LCC/X86/Asmexpand.lean`.
7. `LCC/Backend/{PrintAsmaux,PrintAsm}.lean`, `LCC/X86/{PrintOp,TargetPrinter}.lean`.

### Wave OC-2 (after OC-1; depends on 3)
- `Elab.lean` ← Elab.ml (3,360 lines; may need 2 agents by section: declarations/
  types vs expressions/statements, agreed interface first).
- Transformations: Unblock, SwitchNorm, PackedStructs, StructPassing, Rename,
  Cleanup, Cflow, Checks, Transform (cparser/*.ml).
- `LCC/Cfrontend/C2C.lean` ← C2C.ml (1,574) + CPragmas.

### Wave OC-3 — driver and end-to-end
- `LCC/Driver/{Driver,Frontend,Driveraux,Commandline,Configuration,Assembler,Linker}.lean`,
  `Main.lean`, `[[lean_exe]] lcc` in lakefile; `gcc -E`/`as`/`ld` via `IO.Process`.
- Differential testing against CompCert: **`~/lcc/ccomp` (CompCert 3.17) is built**
  (2026-09-06, `eval $(opam env --switch=default --set-switch) && make -j16 all`;
  rebuild the same way if needed). Use `ccomp -S`, and `-dparse -dc -dclight
  -dcminor -drtl -dltl -dmach -dasm` dumps, as stage-by-stage oracles for the
  Lean pipeline on `~/lcc/test/`.
- Optional later: Interp.ml (reference interpreter), debug/ (DWARF), export/ (clightgen),
  the Print* dumps for `-dclight` etc.

### Queue for the next wave (user decisions, do not pick unilaterally)
1. Unverified glue in Lean so `lake exe` can run end to end: a C lexer +
   pre-parser feeding `translation_unit_file`, an Elab (Cabs → Csyntax)
   pass, and an Asm printer. Large (Elab.ml alone is ~3k lines of OCaml);
   not part of the proof port.
2. Hygiene: 74 pre-existing linter warnings (unused simp args etc.) in
   `Flocq/Reals/*`, `IEEE754_extra_reals`, `Cparser/*`.
3. Parser build cost: `is_goto_past_state` (28 GB) and the 16 ntc chunks
   dominate; a `Nat`-keyed item map instead of AVL-with-`Comparable`
   could cut both, if ever needed.
