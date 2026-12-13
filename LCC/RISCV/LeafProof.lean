/- LCC — value and register preservation from the Cminor EvalExpr relation. -/
import LCC.RISCV.Leaf
import LCC.RISCV.OpProof

namespace LCC.RISCV

private theorem bind_some {α β : Type} {x : Option α} {f : α → Option β} {b : β} :
    (x >>= f) = some b ↔ ∃ a, x = some a ∧ f a = some b := Option.bind_eq_some_iff

def Agree (params : Params) (e : Cminor.env) (rs : Regs) : Prop :=
  ∀ id i ty, params id = some (i, ty) → PTree.get id e = some (rs (.arg i)).toVal

def Outside (d : Fin 6) (free : List (Fin 6)) (r : Reg) : Prop :=
  r ≠ .tmp d ∧ ∀ i ∈ free, r ≠ .tmp i

theorem translExpr_correct {ge : Cminor.genv} {sp : Val} {e : Cminor.env} {m : Mem}
    {expr : Cminor.Expr} {v : Val} (ev : Cminor.EvalExpr ge sp e m expr v)
    {params : Params} {d : Fin 6} {free : List (Fin 6)} {code : Code} {rs : Regs}
    (agree : Agree params e rs) (nd : (d :: free).Nodup)
    (gen : translExpr params expr d free = some code) :
    (run code rs (.tmp d)).toVal = v ∧ ∀ r, Outside d free r → run code rs r = rs r := by
  induction ev generalizing d free rs code with
  | eval_Evar get =>
    simp only [translExpr, bind_some, pure, Option.some.injEq] at gen
    obtain ⟨⟨i, ty⟩, hp, rfl⟩ := gen
    constructor
    · simp only [run, Rhs.eval, Regs.same]
      exact Option.some.inj ((agree _ i ty hp).symm.trans get)
    · exact fun r h => Regs.other _ _ _ _ h.1
  | @eval_Econst cst v he =>
    cases cst <;> simp [translExpr] at gen <;> subst code
    all_goals
      simp [Cminor.eval_constant] at he
      subst v
      simp only [loadimm32_correct, loadimm64_correct, Regs.same]
      exact ⟨rfl, fun r h => Regs.other _ _ _ _ h.1⟩
  | eval_Eunop _ he ih =>
    simp only [translExpr, bind_some, pure, Option.some.injEq] at gen
    obtain ⟨u, hu, c, hc, rfl⟩ := gen
    obtain ⟨val, keep⟩ := ih agree nd hc
    rw [run_append, run_unaryCode]
    constructor
    · rw [Regs.same]
      rw [← val, selectUnary_correct hu] at he
      exact Option.some.inj he
    · intro r h
      rw [Regs.other _ _ _ _ h.1, keep r h]
  | eval_Ebinop _ _ he ih₁ ih₂ =>
    cases free with
    | nil => simp [translExpr] at gen
    | cons r free =>
      simp only [translExpr, bind_some, pure, Option.some.injEq] at gen
      obtain ⟨b, hb, c₁, hc₁, c₂, hc₂, rfl⟩ := gen
      obtain ⟨x, keep₁⟩ := ih₁ agree nd hc₁
      have agree' : Agree params e (run c₁ rs) := by
        intro id i ty h
        rw [keep₁ (.arg i) (by simp [Outside])]
        exact agree _ _ _ h
      obtain ⟨y, keep₂⟩ := ih₂ agree' (List.nodup_cons.mp nd).2 hc₂
      have out : Outside r free (.tmp d) := by
        have h := (List.nodup_cons.mp nd).1
        simp [Outside] at h ⊢
        exact ⟨h.1, fun i hi heq => h.2 (heq.symm ▸ hi)⟩
      rw [run_append, run_append, run_binaryCode]
      constructor
      · rw [Regs.same, keep₂ _ out, ← selectBinary_correct hb _ _ m, x, y, he]
        rfl
      · intro s h
        have sub : Outside r free s := ⟨h.2 r (by simp),
          fun i hi => h.2 i (List.mem_cons_of_mem _ hi)⟩
        rw [Regs.other _ _ _ _ h.1, keep₂ s sub, keep₁ s h]
  | eval_Eload => simp [translExpr] at gen


/-- The incoming Cminor values occupy the computed ABI locations. -/
inductive Incoming (rs : Regs) : List (Rpair ArgLoc) → List Val → Prop where
  | nil : Incoming rs [] []
  | cons {p ps i vs} (idx : paramIndex p = some i) (tail : Incoming rs ps vs) :
      Incoming rs (p :: ps) ((rs (.arg i)).toVal :: vs)

theorem assignParams_agree {rs : Regs} {ps : List (Rpair ArgLoc)} {vs : List Val}
    (h : Incoming rs ps vs) {params : Params} {t : Model} {ids : List Ident} {tys : List Xtype}
    (ok : assignParams t ids tys ps = some params) : Agree params (Cminor.set_params vs ids) rs := by
  induction h generalizing params ids tys with
  | nil =>
    cases ids <;> cases tys <;> simp [assignParams] at ok
    subst params
    simp [Agree]
  | @cons p ps i vs idx tail ih =>
    cases ids <;> cases tys <;> simp only [assignParams, bind_some, pure, Option.some.injEq] at ok
    all_goals try contradiction
    rename_i id ids ty tys
    obtain ⟨width, _, j, hj, rest, hr, rfl⟩ := ok
    have eq := Option.some.inj (hj.symm.trans idx)
    subst j
    intro key k kind h
    by_cases hit : key = id
    · subst key
      simp at h
      obtain ⟨rfl, _⟩ := h
      exact PTree.gss _ _ _
    · simp only [hit, if_false] at h
      rw [Cminor.set_params, PTree.gso _ _ _ _ hit]
      exact ih hr _ _ _ h

/-- Correctness of a compiled single-return function. The theorem is
    parametric in the incoming ABI values, all temporaries, argument
    identifiers, and the Cminor global environment, stack pointer and memory.
    It relates only the returned value and the preserved argument registers.
    The final return instruction and its control transfer are external. -/
theorem compileLeaf_correct {t : Model} {f : Cminor.Function} {code : Code}
    (gen : compileLeaf t f = some code)
    {rs : Regs} {vs : List Val} (args : Incoming rs (loc_arguments t f.fn_sig) vs)
    {expr : Cminor.Expr} (body : returnExpr f.fn_body = some expr)
    {ge : Cminor.genv} {sp : Val} {m : Mem} {v : Val}
    (ev : Cminor.EvalExpr ge sp (Cminor.set_locals f.fn_vars
        (Cminor.set_params vs f.fn_params)) m expr v) :
    (run code rs (.arg 0)).toVal = v ∧
    ∀ i : Fin 8, i ≠ 0 → run code rs (.arg i) = rs (.arg i) := by
  simp only [compileLeaf, bind_some, pure, Option.some.injEq] at gen
  obtain ⟨params, hp, goal, _, expr', hb, _, _, c, hc, rfl⟩ := gen
  have eq := Option.some.inj (hb.symm.trans body)
  subst expr'
  simp only [leafParams, bind_some] at hp
  obtain ⟨_, hguard, hparams⟩ := hp
  have empty : f.fn_vars = [] := by
    cases h : f.fn_vars with
    | nil => rfl
    | cons => simp [guard, h] at hguard
  rw [empty, Cminor.set_locals] at ev
  have agree := assignParams_agree args hparams
  obtain ⟨val, keep⟩ := translExpr_correct ev agree (by decide) hc
  rw [run_append]
  constructor
  · simp only [run, Rhs.eval, Regs.same, val]
  · intro i ne
    simp only [run, Rhs.eval, Regs.other _ _ _ _ (show Reg.arg i ≠ .arg 0 by simp [ne])]
    exact keep (.arg i) (by simp [Outside])

end LCC.RISCV
