# MenhirLib completeness wave (Interpreter_complete → Main)

Wave: menhir-complete3 (three previous attempts died at usage limits in
the read-everything phase, writing nothing; this wave writes
incrementally, keeping `LCC/MenhirLib/Interpreter_complete.lean` green
at every step).  Prerequisites: interpreter wave
(`docs/progress/MenhirLib-interpreter.md`), all green.

## Status

- [x] Milestone 1: preamble, validator-fact projections (`hcomp.1`…),
  `nullable_correct(_list)`, `nullable_word_rev`, `first_word_set_app`,
  `first_correct(_list)`, `ptl_stack_compat`,
  `pop_stack_compat_pop_spec`, `PtZipper`/`PtlZipper`/`PtDot`,
  `ptlz_sem`/`ptz_sem`/`ptd_sem`, `ptlz_buffer`/`ptz_buffer`/
  `ptd_buffer`, `ptlz_prod`/`ptlz_future`/`ptlz_lookahead`,
  `ptz_stack_compat`/`ptlz_stack_compat`/`ptd_stack_compat`,
  `ptz_stack_compat_cons_state_has_future`, `ptlz_future_ptlz_prod`,
  `ptlz_future_first`.  GREEN.
- [x] Milestone 2: `ptl_isnotnil` (+ 4 inversion lemmas),
  `build_pt_dot_from_pt(_rec)`, `build_pt_dot_from_ptl`,
  `next_ptd(_aux)`, `next_ptd_iter`, `ptlz_cost`/`ptz_cost`/`ptd_cost`,
  all sem/buffer/cost lemmas, `next_ptd_cost`, `next_ptd_iter_cost`.
  GREEN.
- [x] Milestone 3: `non_terminal_future` (Coq's inline assert, stated
  over a variable `nt`), stack-compat build lemmas
  (`ptd_stack_compat_build_from_pt(_rec)`, `..._from_ptl`).  GREEN.
- [x] Milestone 4: `next_ptd_aux_some/none` (the two goto cases of
  Coq's `reduce_step_next_ptd`, over a variable `nt`),
  `reduce_step_cont_irrel`, `reduce_step_cont_next_ptd`,
  `reduce_step_next_ptd`, `step_eq_default/shift/reduce_look`,
  `step_next_ptd`, `parse_fix_next_ptd_iter`, `parse_complete`.
  GREEN — `#print axioms parse_complete` = `[propext, Quot.sound]`.
- [x] Milestone 5: `Main.parse_complete`, `Main.unambiguity`
  (`Nonempty G.token` for Coq's `inhabited token`; constant buffer
  `⟨fun _ => tok⟩`), smoke test in `Main.Tests`: new `toyCA` (= `toyA`
  plus the single LR(1) item `S → . [EOF]` — `toyA` has no items and
  items are read only by the completeness validator),
  `toyCA_safe`/`toyCA_complete` close by `rfl` (kernel), the parse of
  the empty word equals `.Parsed_pr (pt_sem toyTree) toyBuffer` both
  by `rfl` and re-derived through `Main.parse_complete`, and
  `Main.unambiguity` instantiates on the toy grammar.  GREEN.

All axioms: `propext`, `Quot.sound` only (checked for
`Interpreter_complete.parse_complete`, `Main.parse_complete`,
`Main.unambiguity`, `Main.Tests.toyCA_complete`; `omega` in
`Main.unambiguity` was replaced by constructive `Nat` lemmas to keep
`Classical.choice` out).

## Import line for `LCC.lean` (NOT applied; orchestrator applies)

    import LCC.MenhirLib.Interpreter_complete

(insert between `Interpreter_correct` and `Main`; `Main` now imports
`Interpreter_complete`, so the line is technically redundant but keeps
the one-line-per-file convention of the existing block at
`LCC.lean:160-169`.)

## Design decisions so far

- Zipper types take `A init full_word` as inductive parameters (Coq
  section variables); `buffer_end` is only a parameter of the
  functions that need it (`ptz_buffer`, `ptlz_lookahead`,
  `*_stack_compat`, `ptd_buffer`).
- Coq's `next_ptd` convoy `match ptz ... end (Non_terminal_pt _ ptl)`
  will be factored as `next_ptd_aux` with *variable* indices
  (planned), like `reduce_step_cont` in the interpreter wave.
- `first_word_set_app`/`first_correct_list` are stated with
  `nullable_word A l` / `l.reverse` instead of Coq's
  `nullable_word (rev l)` / `rev'`; `nullable_word_rev` bridges.
- `ptl_isnotnil` returns `Option (PLift (NonNil symbs))` — Lean's
  `Option` is `Type`-valued, so Coq's `option (match symbs with … end)`
  needs `PLift`.
- `build_pt_dot_from_pt_rec`'s Cons-of-Cons equation reconstructs the
  scrutinee (`.Cons_ptl ptl' pt'`) because Lean has no `x@pat`
  aliases; the mutual defs therefore compile by WF recursion (sizeOf),
  which is fine — they only occur in proofs, never computed.
- `simp only [f]` for the small non-recursive matchers (`ptd_sem`,
  `ptd_cost`, `next_ptd`, …) DELTA-unfolds them even on opaque
  arguments, wrecking atom matching; the working style is: `rcases
  h : <aux call>`, `have hval : … := by simp only [defs, h]`,
  `rw [hval]`, then `show <the whnf-reduced branch>` (accepted by
  defeq — match-on-constructor whnf) and finish with `omega`/`exact`.
- `split` (not `rcases h : ptl_isnotnil ptl` + `simp [h]`) is the way
  to case the `match ptl_isnotnil ptl with` inside a goal — simp does
  not rewrite the scrutinee of the *dependent* matcher there.
- `ptl_stack_compat`'s cons case destructures the stack cell in the
  match pattern (`⟨st, sem⟩ :: stk`), not with projections — Coq's
  `existT _ _ sem :: stk` — otherwise hypotheses come out as
  `⟨st, sem⟩.snd = …` and `rw`/`subst` fail syntactically.

## Gotchas hit (in addition to the interpreter-wave list)

- Equation-style mutual theorems over `ParseTree`/`ParseTreeList`:
  recursive references inside the `mutual` block must NOT be passed
  the section variable `A` (it is still a variable there); calls
  after the block must pass it.
- In `first_correct` the hypothesis `word = t :: q` must come AFTER
  the tree argument, else the equation compiler fails to unify the
  pattern metavariables (`ParseTree ?m …` vs `ParseTree G ?m ?m`)
  because `?word := [tok]` would reference the not-yet-bound pattern
  variable `tok` (scope/occurs failure).  Same reorder as Coq's
  `destruct 1`.
- `if (b : Bool) then … else …` after `cases h : b` with `b = false`:
  `simp only [Bool.false_eq_true, if_false]` (plain `if_false` does
  not fire on the un-normalized `false = true` condition).
- `ptl_stack_compat A stk0 .Nil_ptl stk` does not whnf to
  `stk0 = stk` for `have`-ascription; `simp only [ptl_stack_compat]
  at h` first.
