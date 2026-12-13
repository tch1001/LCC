/-
  LCC — terminating Cminor calls and program entry results for the
  RISC-V leaf compiler. Memory, global environments and external calls
  occur only on the source side of the theorem. The generated subset
  cannot express a load, store, address, call or observable event.
-/
import LCC.RISCV.LeafProof
import LCC.RISCV.TargetPrinter

namespace LCC.RISCV

variable [ExternalCalls]

private theorem returnExpr_sound {f : Cminor.Function} {ge : Cminor.genv}
    {sp : Val} {e e' : Cminor.env} {m m' : Mem} {st : Cminor.Stmt} {tr : Trace}
    {out : Cminor.Outcome} {x : Cminor.Expr}
    (body : returnExpr st = some x) (ex : Cminor.ExecStmt ge f sp e m st tr e' m' out) :
    ∃ v, out = .Out_return (some v) ∧ tr = E0 ∧ e' = e ∧ m' = m ∧
      Cminor.EvalExpr ge sp e m x v := by
  induction st using returnExpr.induct generalizing tr e' m' out with
  | case1 a =>
    rw [returnExpr.eq_1] at body
    cases body
    cases ex with
    | exec_Sreturn_some _ _ _ _ _ v ev => exact ⟨v, rfl, rfl, rfl, rfl, ev⟩
  | case2 rest ih =>
    rw [returnExpr.eq_2] at body
    cases ex with
    | exec_Sseq_continue _ _ _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ ht =>
      cases h₁
      rw [E0_left] at ht
      subst tr
      exact ih body h₂
    | exec_Sseq_stop _ _ _ _ _ _ _ _ _ _ h₁ hn =>
      cases h₁
      exact False.elim (hn rfl)
  | case3 first ne ih =>
    rw [returnExpr.eq_3 first ne] at body
    cases ex with
    | exec_Sseq_continue _ _ _ _ _ _ _ _ _ _ _ _ _ _ h₁ _ _ =>
      obtain ⟨_, impossible, _⟩ := ih body h₁
      contradiction
    | exec_Sseq_stop _ _ _ _ _ _ _ _ _ _ h₁ _ => exact ih body h₁
  | case4 st h₁ h₂ h₃ =>
    rw [returnExpr.eq_4 st h₁ h₂ h₃] at body
    contradiction

omit [ExternalCalls] in
theorem compileLeaf_has_return {t : Model} {f : Cminor.Function} {code : Code}
    (gen : compileLeaf t f = some code) : ∃ x, returnExpr f.fn_body = some x := by
  cases h : returnExpr f.fn_body with
  | none => simp [compileLeaf, h, bind] at gen
  | some x => exact ⟨x, rfl⟩

/-- A successful Cminor function call suffices. Individual expression
    evaluations and the absence of observable events are consequences. -/
theorem compileLeaf_call {t : Model} {f : Cminor.Function} {code : Code}
    (gen : compileLeaf t f = some code)
    {rs : Regs} {vs : List Val} (args : Incoming rs (loc_arguments t f.fn_sig) vs)
    {ge : Cminor.genv} {m m' : Mem} {tr : Trace} {v : Val}
    (call : Cminor.EvalFuncall ge m (.Internal f) vs tr m' v) :
    tr = E0 ∧ (run code rs (.arg 0)).toVal = v ∧
    ∀ i : Fin 8, i ≠ 0 → run code rs (.arg i) = rs (.arg i) := by
  obtain ⟨x, body⟩ := compileLeaf_has_return gen
  cases call with
  | eval_funcall_internal _ _ _ _ _ e _ _ _ out _ _ _ _ he ex res _ =>
    subst e
    obtain ⟨_, eq, ht, _, _, ev⟩ := returnExpr_sound body ex
    subst out
    simp only [Cminor.outcome_result_value] at res
    subst v
    exact ⟨ht, compileLeaf_correct gen args body ev⟩

/-- The printed leaf has a particular pre-expansion instruction sequence
    with the call result. This does not interpret the printed text. -/
theorem emitLeaf_call {t : Model} {name text : String} {f : Cminor.Function}
    (printed : emitLeaf t name f = some text)
    {rs : Regs} {vs : List Val} (args : Incoming rs (loc_arguments t f.fn_sig) vs)
    {ge : Cminor.genv} {m m' : Mem} {tr : Trace} {v : Val}
    (call : Cminor.EvalFuncall ge m (.Internal f) vs tr m' v) :
    ∃ code, compileLeaf t f = some code ∧ emitBlock t name code = some text ∧
      tr = E0 ∧ (run code rs (.arg 0)).toVal = v := by
  obtain ⟨code, gen, emit⟩ := Option.bind_eq_some_iff.mp printed
  obtain ⟨ht, val, _⟩ := compileLeaf_call gen args call
  exact ⟨code, gen, emit, ht, val⟩

/-- Select just the entry point. The compiled leaf cannot refer to any
    other definition. This is not a translator for exported libraries. -/
def compileEntry (t : Model) (p : Cminor.program) : Option Code := do
  let ge := Genv.globalenv p
  let block ← Genv.find_symbol ge p.prog_main
  let .Internal f ← Genv.find_funct_ptr ge block | none
  guard (f.fn_sig == signature_main)
  compileLeaf t f

theorem compileEntry_terminates {t : Model} {p : Cminor.program} {code : Code}
    (gen : compileEntry t p = some code)
    {tr : Trace} {result : Int32}
    (term : Cminor.BigstepProgramTerminates p tr result) (rs : Regs) :
    tr = E0 ∧ run code rs (.arg 0) = .word result := by
  cases term with
  | bigstep_program_terminates_intro _ fd _ _ _ _ _ sym fn sg ev =>
    cases fd with
    | External => simp [compileEntry, sym, fn] at gen
    | Internal f =>
      change f.fn_sig = signature_main at sg
      simp [compileEntry, sym, fn, sg] at gen
      have args : Incoming rs (loc_arguments t f.fn_sig) [] := by
        rw [sg, loc_arguments_main]
        exact .nil
      obtain ⟨ht, ret, _⟩ := compileLeaf_call gen args ev
      refine ⟨ht, ?_⟩
      cases h : run code rs (.arg 0) <;> simp [h, Datum.toVal] at ret ⊢
      exact ret

end LCC.RISCV
