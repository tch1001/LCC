/-
  LCC — Lean C Compiler
  Port of MenhirLib `Interpreter_correct.v` — soundness of the LR(1)
  interpreter: whenever `parse` returns `Parsed_pr sem buffer_new`, the
  consumed input is a word that admits a parse tree whose semantic
  value is `sem`.

  Conventions and deviations:
  - Coq's functor `Make(A)(Inter)` becomes the namespace
    `Interpreter_correct` with `variable {G : Grammar} (A : Automaton G)`
    (the `Inter` argument is just the `Interpreter` namespace).
  - The `match`es that Coq inlines in the statements of
    `reduce_step_invariant` / `step_invariant` / `parse_fix_invariant`
    are named here (`sr_reduce_invariant`, `sr_invariant`): with the
    `StepResult` scrutinee behind a definition, the succ case of
    `parse_fix_invariant` can thread the invariant through
    `sr_invariant_mono` instead of re-destructing dependent matches.
    `parse_correct` itself is stated with the inline `match`, exactly
    as in Coq.
  - Casting parse trees along head-symbol equalities (Coq:
    `generalize (Non_terminal_pt prod ptl); rewrite ->EQ`) is done with
    `castPt`/`pt_sem_castPt` (proved by `cases e`), the standard Lean
    replacement for rewriting under a dependent type.

  Coq source: MenhirLib/Interpreter_correct.v.
-/
import LCC.MenhirLib.Interpreter

namespace LCC.MenhirLib

namespace Interpreter_correct

open Validator_safe Interpreter

/-- Cast a parse tree along an equality of head symbols (the Lean
    counterpart of Coq's `rewrite ->EQ` on a generalized tree). -/
def castPt {G : Grammar} {s1 s2 : G.symbol} (e : s1 = s2)
    {word : List G.token} (pt : ParseTree G s1 word) : ParseTree G s2 word :=
  e ▸ pt

/-- Semantics of a cast tree: the semantic value is cast along the
    corresponding equality of semantic types. -/
theorem pt_sem_castPt {G : Grammar} {s1 s2 : G.symbol} (e : s1 = s2)
    {word : List G.token} (pt : ParseTree G s1 word) :
    pt_sem (castPt e pt) = cast (congrArg G.symbol_semantic_type e) (pt_sem pt) := by
  cases e; rfl

variable {G : Grammar} (A : Automaton G)

/-- `Interpreter_correct.word_has_stack_semantics`: the word is a
    concatenation of words whose parse trees have the semantic values
    stored in the stack. -/
inductive WordHasStackSemantics : List G.token → stack A → Prop where
  /-- `Nil_stack_whss`. -/
  | Nil_stack_whss : WordHasStackSemantics [] []
  /-- `Cons_stack_whss`. -/
  | Cons_stack_whss (wordq : List G.token) (stackq : stack A)
      (hq : WordHasStackSemantics wordq stackq)
      (wordt : List G.token) (s : A.noninitstate)
      (pt : ParseTree G (A.last_symb_of_non_init_state s) wordt) :
      WordHasStackSemantics (wordq ++ wordt) (⟨s, pt_sem pt⟩ :: stackq)

/-- `Interpreter_correct.pop_spec_ptl`: popping preserves the
    invariant, producing the parse-tree list of the popped symbols. -/
theorem pop_spec_ptl {B : Type} {symbols_to_pop : List G.symbol}
    {stk : stack A}
    {action : arrows_right B (symbols_to_pop.map G.symbol_semantic_type)}
    {stk' : stack A} {res : B}
    (hspec : PopSpec A symbols_to_pop stk action stk' res) :
    ∀ {word_stk : List G.token},
      WordHasStackSemantics A word_stk stk →
      ∃ (word_stk' word_res : List G.token)
        (ptl : ParseTreeList G symbols_to_pop word_res),
        word_stk' ++ word_res = word_stk ∧
        WordHasStackSemantics A word_stk' stk' ∧
        ptl_sem ptl action = res := by
  induction hspec with
  | Nil_pop_spec stk sem =>
    intro word_stk hword
    exact ⟨word_stk, [], .Nil_ptl, by simp, hword, by simp only [ptl_sem]⟩
  | Cons_pop_spec symbols_to_pop st stk action sem stk' res h ih =>
    intro word_stk hword
    cases hword with
    | Cons_stack_whss wordq stackq hq wordt s pt =>
      obtain ⟨word1, wres, ptl, happ, hw1, hsem⟩ := ih hq
      refine ⟨word1, wres ++ wordt, .Cons_ptl ptl pt, ?_, hw1, ?_⟩
      · rw [← List.append_assoc, happ]
      · simp only [ptl_sem]
        exact hsem

section Init

variable (init : A.initstate)

/-- The invariant that `reduce_step` establishes on its result (the
    `match` inlined in the statement of Coq's `reduce_step_invariant`;
    a reduction consumes no input, hence the same `word`/`buffer`). -/
def sr_reduce_invariant (word : List G.token) (buffer : Buffer G) :
    StepResult A init → Prop
  | .Accept_sr sem buffer_new =>
      ∃ pt : ParseTree G (.NT (A.start_nt init)) word,
        buffer = buffer_new ∧ pt_sem pt = sem
  | .Progress_sr stk' buffer_new =>
      buffer = buffer_new ∧ WordHasStackSemantics A word stk'
  | .Fail_sr_full _ _ => True

/-- The invariant that `step` establishes on its result (the `match`
    inlined in the statements of Coq's `step_invariant` and
    `parse_fix_invariant`). -/
def sr_invariant (word : List G.token) (buffer : Buffer G) :
    StepResult A init → Prop
  | .Accept_sr sem buffer_new =>
      ∃ (word_new : List G.token)
        (pt : ParseTree G (.NT (A.start_nt init)) word_new),
        word ++ buffer = word_new ++ buffer_new ∧ pt_sem pt = sem
  | .Progress_sr stk_new buffer_new =>
      ∃ word_new : List G.token,
        word ++ buffer = word_new ++ buffer_new ∧
        WordHasStackSemantics A word_new stk_new
  | .Fail_sr_full _ _ => True

/-- `sr_invariant` transports along an equation of the remaining input
    (the `rewrite`/`etransitivity` steps of Coq's
    `parse_fix_invariant`). -/
theorem sr_invariant_mono {word word2 : List G.token}
    {buffer buffer2 : Buffer G}
    (heq : word ++ buffer = word2 ++ buffer2) {sr : StepResult A init}
    (h : sr_invariant A init word2 buffer2 sr) :
    sr_invariant A init word buffer sr := by
  cases sr with
  | Fail_sr_full st tok => exact True.intro
  | Accept_sr sem buf =>
    obtain ⟨w, pt, he, hs⟩ := h
    exact ⟨w, pt, heq.trans he, hs⟩
  | Progress_sr stk buf =>
    obtain ⟨w, he, hw⟩ := h
    exact ⟨w, heq.trans he, hw⟩

/-- Invariant preservation for `reduce_step_cont` (the goto/accept half
    of Coq's `reduce_step_invariant`). -/
theorem reduce_step_cont_invariant {prod : G.production} (buffer : Buffer G)
    (stk0 : stack A) {sem0 : G.symbol_semantic_type (.NT (G.prod_lhs prod))}
    {Hval} (word1 word2 : List G.token)
    (ptl : ParseTreeList G (G.prod_rhs_rev prod) word2)
    (hword1 : WordHasStackSemantics A word1 stk0)
    (hsem : ptl_sem ptl (G.prod_action prod) = sem0) :
    sr_reduce_invariant A init (word1 ++ word2) buffer
      (reduce_step_cont A init prod buffer stk0 sem0 Hval) := by
  subst hsem
  unfold reduce_step_cont
  split
  · rename_i s hgoto
    refine ⟨rfl, ?_⟩
    have h := WordHasStackSemantics.Cons_stack_whss _ _ hword1 word2 s.val
      (castPt s.property (.Non_terminal_pt prod ptl))
    rw [pt_sem_castPt] at h
    simp only [pt_sem] at h
    exact h
  · rename_i hgoto
    have hmatch := Hval True.intro hgoto
    cases hword1 with
    | Nil_stack_whss =>
      have hlhs : G.prod_lhs prod = A.start_nt init := hmatch
      refine ⟨castPt (congrArg Symbol.NT hlhs) (.Non_terminal_pt prod ptl),
        rfl, ?_⟩
      rw [pt_sem_castPt]
      simp only [pt_sem]
      rfl
    | Cons_stack_whss wordq stackq hq wordt s pt => exact False.elim hmatch

/-- `Interpreter_correct.reduce_step_invariant`. -/
theorem reduce_step_invariant (stk : stack A) (prod : G.production) {Hv Hi}
    (word : List G.token) (buffer : Buffer G)
    (hword : WordHasStackSemantics A word stk) :
    sr_reduce_invariant A init word buffer
      (reduce_step A init stk prod buffer Hv Hi) := by
  have hspec := pop_spec_of_pop_eq A
    (Hp := fun _ => reduce_step_subproof0 A init (Hv True.intro) (Hi True.intro))
    (action := G.prod_action prod) rfl
  obtain ⟨word1, word2, ptl, happ, hword1, hsem⟩ := pop_spec_ptl A hspec hword
  subst happ
  unfold reduce_step
  exact reduce_step_cont_invariant A init buffer _ word1 word2 ptl hword1 hsem

/-- `Interpreter_correct.step_invariant`. -/
theorem step_invariant (stk : stack A) (word : List G.token)
    (buffer : Buffer G) (hsafe : safe A) {Hi}
    (hword : WordHasStackSemantics A word stk) :
    sr_invariant A init word buffer (step A hsafe init stk buffer Hi) := by
  unfold step
  split
  · rename_i prod hact
    have h := reduce_step_invariant A init stk prod
      (Hv := fun _ => valid_for_reduce_of_default A (safe_reduce_ok A hsafe) hact)
      (Hi := Hi) word buffer hword
    revert h
    generalize reduce_step A init stk prod buffer
      (fun _ => valid_for_reduce_of_default A (safe_reduce_ok A hsafe) hact)
      Hi = r
    cases r with
    | Fail_sr_full st tok => exact fun _ => True.intro
    | Accept_sr sem buf =>
      rintro ⟨pt, rfl, hsem⟩
      exact ⟨word, pt, rfl, hsem⟩
    | Progress_sr stk2 buf =>
      rintro ⟨rfl, hw⟩
      exact ⟨word, rfl, hw⟩
  · rename_i awt hact
    split
    · rename_i state_new e hawt
      refine ⟨word ++ [buffer.head], ?_, ?_⟩
      · rw [← app_buf_assoc]
        exact congrArg (fun b : Buffer G => word ++ b)
          (Buffer.cons_head_tail buffer).symm
      · have h := WordHasStackSemantics.Cons_stack_whss _ _ hword
          [buffer.head] state_new (castPt e (.Terminal_pt buffer.head))
        rw [pt_sem_castPt] at h
        simp only [pt_sem] at h
        exact h
    · rename_i prod hawt
      have h := reduce_step_invariant A init stk prod
        (Hv := fun _ => valid_for_reduce_of_lookahead A (safe_reduce_ok A hsafe)
          hact hawt)
        (Hi := Hi) word buffer hword
      revert h
      generalize reduce_step A init stk prod buffer
        (fun _ => valid_for_reduce_of_lookahead A (safe_reduce_ok A hsafe)
          hact hawt)
        Hi = r
      cases r with
      | Fail_sr_full st tok => exact fun _ => True.intro
      | Accept_sr sem buf =>
        rintro ⟨pt, rfl, hsem⟩
        exact ⟨word, pt, rfl, hsem⟩
      | Progress_sr stk2 buf =>
        rintro ⟨rfl, hw⟩
        exact ⟨word, rfl, hw⟩
    · exact True.intro

/-- `Interpreter_correct.parse_fix_invariant`. -/
theorem parse_fix_invariant (stk : stack A) (word : List G.token)
    (buffer : Buffer G) (hsafe : safe A) (log_n_steps : Nat) {Hi}
    (hword : WordHasStackSemantics A word stk) :
    sr_invariant A init word buffer
      (parse_fix A hsafe init stk buffer log_n_steps Hi).val := by
  induction log_n_steps generalizing stk word buffer Hi with
  | zero => exact step_invariant A init stk word buffer hsafe hword
  | succ n ih =>
    have ih1 := ih stk word buffer (Hi := Hi) hword
    simp only [parse_fix]
    rcases hpf : parse_fix A hsafe init stk buffer n Hi with ⟨sr, hsr⟩
    rw [hpf] at ih1
    cases sr with
    | Fail_sr_full st tok => exact ih1
    | Accept_sr sem buf => exact ih1
    | Progress_sr stk2 buf2 =>
      obtain ⟨word2, heq, hw2⟩ := ih1
      exact sr_invariant_mono A init heq
        (ih stk2 word2 buf2 (Hi := fun _ => hsr stk2 buf2 rfl) hw2)

/-- `Interpreter_correct.parse_correct`: if the interpreter returns a
    semantic value, the consumed input has this semantic value. -/
theorem parse_correct (hsafe : safe A) (buffer : Buffer G)
    (log_n_steps : Nat) :
    match parse A hsafe init buffer log_n_steps with
    | .Parsed_pr sem buffer_new =>
        ∃ (word_new : List G.token)
          (pt : ParseTree G (.NT (A.start_nt init)) word_new),
          buffer = word_new ++ buffer_new ∧ pt_sem pt = sem
    | _ => True := by
  have h := parse_fix_invariant A init [] [] buffer hsafe log_n_steps
    (Hi := fun _ => parse_subproof A init) .Nil_stack_whss
  unfold parse
  revert h
  generalize (parse_fix A hsafe init [] buffer log_n_steps
    (fun _ => parse_subproof A init)).val = r
  cases r with
  | Fail_sr_full st tok => exact fun _ => trivial
  | Accept_sr sem buf =>
    rintro ⟨word_new, pt, heq, hsem⟩
    exact ⟨word_new, pt, heq, hsem⟩
  | Progress_sr stk buf => exact fun _ => trivial

end Init

end Interpreter_correct

end LCC.MenhirLib
