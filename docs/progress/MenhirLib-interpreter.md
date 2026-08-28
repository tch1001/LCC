# MenhirLib interpreter wave (Interpreter → Interpreter_correct → Main)

Wave: menhir-interp3 (two previous attempts died at usage limits with no
files written; this wave works file-by-file, each built green before the
next).  Prerequisite: the foundations wave
(`docs/progress/MenhirLib-foundations.md`), all green.

## Files and status

| Lean file | Coq source | Status |
|---|---|---|
| `LCC/MenhirLib/Interpreter.lean` | `MenhirLib/Interpreter.v` | green, complete |
| `LCC/MenhirLib/Interpreter_correct.lean` | `MenhirLib/Interpreter_correct.v` | green, complete |
| `LCC/MenhirLib/Main.lean` | `MenhirLib/Main.v` | green (`parse_complete`/`unambiguity` deferred with `TODO(menhir-complete)`) |

No `sorry`/`axiom`/`native_decide`/`bv_decide`; axioms of everything are
just `propext`/`Quot.sound` (checked with `#print axioms`).  Smoke test
in `Main.lean` `Tests` section (toy grammar `S → ε`): the safety
validator and a full `parse` run are closed by `rfl` (kernel), and
`#eval toyParseResult` prints `"Parsed"` (compiler); a scratch check
also `rfl`-reduced `parse` at fuel 50, proving `parse_fix` compiled to
*structural* (not `WellFounded`) recursion.

## Design decisions in `Interpreter.lean` (all doc-commented in-file)

- **Buffer = `Nat → token` stream wrapper** (`structure Buffer (G) where
  buf : Nat → G.token`).  Coq's `CoInductive buffer` cannot be an
  inductive with a thunked tail in Lean — `Buf_cons : token → (Unit →
  Buffer) → Buffer` is *uninhabited* (inductives are well-founded and
  the type has no base case).  The function representation is total and
  faithful; `head`/`tail`/`cons` satisfy `tail_cons`/`head_cons` by
  `rfl` and the coinductive eta `cons_head_tail` by `funext` + structure
  eta.  `app_buf` is structural on the list; `++` overloads via an
  `HAppend (List G.token) (Buffer G) (Buffer G)` instance.
- **No `Decidable`/`reprove`/`cast` machinery.**  Lean's kernel has
  definitional proof irrelevance, so core `cast` over a `Prop` equality
  reduces whenever the two sides are defeq, and compiled code erases
  proofs.  Coq's whole "reprove by decidability" apparatus is dropped;
  every Coq `cast`/`eq_rect` becomes core `cast (congrArg
  G.symbol_semantic_type e) v`.
- **`thunkP` kept** (`True → P`, forced with `Hp True.intro`) purely for
  signature parallelism with Coq.
- **`reduce_step` factored through `reduce_step_cont`** (the
  goto-or-accept part after the `pop`).  Coq keeps it inline behind
  `return` annotations; the factoring means every lemma about the goto
  match can treat the popped stack `stk0` and popped value `sem` as
  plain variables.  Interpreter_complete should state its `reduce_step`
  lemmas against `reduce_step_cont` the same way.
- **`pop_spec_ok` split** into `pop_spec_of_pop_eq` (induction on the
  symbol list) and `pop_eq_of_pop_spec` (induction on the derivation),
  then glued into the Coq-named iff.  This avoids inverting `PopSpec`
  (whose `action sem` index makes `cases` fight `existT`-style
  unification — Coq needs `subst_existT` there for the same reason).
- `noninitstate_type` and `stack` are `abbrev`s so semantic values and
  `List` operations typecheck definitionally.
- `StepResult`/`ParseResult` are `Fail_sr_full`/`Fail_pr_full`-style
  (post-error-reporting Menhir); Coq's `Fail_sr`/`Fail_pr` notations
  have no Lean counterpart — write `.Fail_sr_full _ _` in matches.

## Kernel-reducibility

`pop` is structural on `symbols_to_pop`, `app_buf` on the token list,
`parse_fix` on the fuel `log_n_steps` (the base-2 log of the step
count).  No `WellFounded.fix` / `termination_by` anywhere.  All casts
go through `Prop` equalities, which the kernel reduces by proof
irrelevance.

## Gotchas hit in this wave (for Interpreter_complete)

- **Section variables used only in proof bodies are not auto-included**
  in Lean 4 — `include hsafe in` is required on each lemma whose
  *proof* (not statement) uses `hsafe` (`safe_reduce_ok`,
  `reduce_step_stack_invariant_preserved`, …).  `include ... in` must
  come *before* the doc comment, and doc comments cannot precede
  `variable` commands at all.
- **Tactic `match` on a scrutinee with dependent hypotheses fails**
  (motive errors); use `cases ... with` + `obtain ⟨st, sem⟩ := cell`
  instead — `cases` auto-reverts dependents.
- **Beta-unreduced `implb` obligations**: the `prefix_pred_cons`
  side-goal shows `(fun cell => singleton_state_pred …) ⟨s.val, …⟩ x`
  unreduced, so `cases hx : singleton_state_pred … x` fails to abstract
  it.  `exact implb_refl _` closes it by defeq instead
  (`implb_refl : implb b b = true`, in Interpreter.lean).
- **`StepResult.noConfusion h` hits universe metavariables** (the
  family is parametrized by `Automaton G : Type 1`); `injection h`
  closes distinct-constructor equalities cleanly.
- After `rw [hact] at h` where `h`'s type is a match on the rewritten
  scrutinee, plain `exact h` / `have h2 := h t` works — the elaborator
  whnf-iota-reduces hypothesis types during unification (the
  foundations-wave gotcha about `rw ... at` only bites when the *next
  tactic is another `rw`* on a hidden occurrence).
- `pop`'s cons-case cast reduces with `simp only [pop, cast_eq] at h`
  once the head-symbol equality has been `subst`ed (then the cast proof
  has type `α = α` and `cast_eq` fires).

## Design decisions in `Interpreter_correct.lean` / `Main.lean`

- The `match`es Coq inlines in the invariant statements are named
  (`sr_reduce_invariant`, `sr_invariant`, with `sr_invariant_mono` for
  the input-equation transport); `parse_correct` and
  `Main.parse_correct` keep Coq's inline-`match` statement shape.
- Parse-tree casts along head-symbol equalities (Coq's
  `generalize (Non_terminal_pt prod ptl); rewrite ->EQ`) go through
  `castPt e pt := e ▸ pt` plus `pt_sem_castPt : pt_sem (castPt e pt) =
  cast (congrArg G.symbol_semantic_type e) (pt_sem pt)` (proved by
  `cases e; rfl`).  Two casts differing only in the `Eq` proof are
  closed by `rfl` (definitional proof irrelevance).
- `Main.parse_complete`/`unambiguity` deferred; the exact statement
  shape to add is spelled out in a comment in `Main.lean`, so the next
  wave only appends two theorems.  Coq's `cofix buf_end := tok::buf_end`
  for `unambiguity` is `⟨fun _ => tok⟩` in the stream representation.

## Gotchas hit in `Interpreter_correct` (for Interpreter_complete)

- **`pt_sem`/`ptl_sem` applied to constructors do NOT reduce
  definitionally** during unification (the mutual def's equations are
  not unfolded by `rfl`-elaboration): `ptl_sem .Nil_ptl act = act`
  needs `simp only [ptl_sem]`, and after building
  `Cons_stack_whss … (castPt e (.Non_terminal_pt prod ptl))`, rewrite
  with `pt_sem_castPt` **then** `simp only [pt_sem]` before `exact`.
- **Naming the `pop` result without writing `rcases` on the goal
  term**: `pop_spec_of_pop_eq A (Hp := <the exact thunk from
  reduce_step's body>) (action := G.prod_action prod) rfl` — the `rfl`
  is accepted because Lean's structure eta solves
  `(?stk', ?res) =?= pop …`, and any `Hp` thunk is definitionally
  interchangeable (thunkP is a Prop ⇒ proof irrelevance), so `exact`
  bridges the lemma instance to `reduce_step`'s own thunks.
- `rcases hpf : e with ⟨sr, hsr⟩` **already rewrites the goal's
  occurrences of `e`** — a following `rw [hpf] at ⊢` fails with "no
  occurrence"; only rewrite the saved hypotheses (`rw [hpf] at ih1`).
- `congrArg (fun b => word ++ b) …` fails to elaborate (the
  heterogeneous `HAppend (List token) (Buffer G) (Buffer G)` leaves
  `b`'s type undetermined); annotate the binder:
  `fun b : Buffer G => word ++ b`.
- Buffer eta in the shift case: `word ++ buffer = (word ++ [buffer.head])
  ++ buffer.tail` is `rw [← app_buf_assoc]` + `congrArg`
  of `Buffer.cons_head_tail`.
- `revert h; generalize <reduce_step …> = r; cases r` is the robust
  way to destruct a `StepResult` appearing in both a derived invariant
  and the goal (writing the scrutinee term explicitly once; the
  matcher-typed hypothesis whnf-reduces under `rintro ⟨…, rfl, …⟩`).

## Import lines for `LCC.lean` (NOT applied; orchestrator applies)

    import LCC.MenhirLib.Interpreter
    import LCC.MenhirLib.Interpreter_correct
    import LCC.MenhirLib.Main

(`Main` imports `Interpreter_correct` and `Validator_complete`;
`Interpreter` imports `Automaton` and `Validator_safe`.)

## Next steps

`Interpreter_complete.v` (824 lines) is the remaining MenhirLib file;
it should state its `reduce_step` lemmas against `reduce_step_cont`
(see above) and can then fill the two `TODO(menhir-complete)` theorems
in `Main.lean` without reshaping anything.  After that: the generated
`cparser/Parser.v` instantiation, whose `safe_validator`/`complete_validator`
facts should close by `rfl` exactly like `Main.Tests.toy_safe`.
