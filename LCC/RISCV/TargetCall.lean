/-
  Silent calls in the shared, target-indexed Cminor small-step semantics.
  A successful evaluation of the selected expression suffices for the
  entire call, including frame allocation, skip sequences and return.
-/
import LCC.Target.CminorProgram
import LCC.RISCV.Homogeneous

namespace LCC.RISCV.TargetCall
open Cminor
open Target.Cminor

variable {t : Model}

private theorem return_steps {st : Stmt} {x : Expr} {ge : genv}
    {b : Block} {m : Mem} {env : env} {v : Val} {f : Function}
    (empty : f.fn_stackspace = 0)
    (body : returnExpr st = some x)
    (ev : evalIn t.target ge (.Vptr b POfs.zero) env m x = some v)
    (eff : Effects) (k : Cont) :
    Smallstep.Star (step t.target eff) ge
      (.State f st k (.Vptr b POfs.zero) env m) E0
      (.Returnstate v (call_cont k) (Mem.unchecked_free m b 0 0)) := by
  induction st using returnExpr.induct generalizing k with
  | case1 x =>
    rw [returnExpr.eq_1] at body
    cases body
    apply Smallstep.star_one
    have perm : Mem.range_perm m b 0 0 .Cur .Freeable := by
      intro ofs h
      omega
    simp only [step, prepare, ev, Option.bind_eq_bind, Option.bind_some, empty,
      popFrame, if_true, Mem.free, if_pos perm]
    exact .silent _
  | case2 rest ih =>
    rw [returnExpr.eq_2] at body
    exact .step (.silent _) (.step (.silent _) (ih body k) rfl) rfl
  | case3 first ne ih =>
    rw [returnExpr.eq_3 first ne] at body
    exact .step (.silent _) (ih body (.Kseq .Sskip k)) rfl
  | case4 st h₁ h₂ h₃ =>
    rw [returnExpr.eq_4 _ h₁ h₂ h₃] at body
    contradiction

/-- The conclusion is quantified over the ambient effects, environment,
    memory and continuation. Only the local stack frame is allocated. -/
theorem internal {f : Function} {x : Expr} {vs : List Val} {v : Val}
    (args : acceptArgs t.target vs f.fn_sig.sig_args = true)
    (empty : f.fn_stackspace = 0) (locals : f.fn_vars = [])
    (body : returnExpr f.fn_body = some x)
    (ev : ∀ ge b m, evalIn t.target ge (.Vptr b POfs.zero)
      (set_params vs f.fn_params) m x = some v)
    (eff : Effects) (ge : genv) (m : Mem) (k : Cont) :
    ∃ m', Smallstep.Star (step t.target eff) ge (.Callstate (.Internal f) vs k m) E0
      (.Returnstate v (call_cont k) m') := by
  obtain ⟨m', b, alloc⟩ : ∃ m' b, Mem.alloc m 0 0 = (m', b) := ⟨_, _, rfl⟩
  refine ⟨_, .step ?_ (return_steps empty body (ev ge b m') eff k) (E0_left E0).symm⟩
  simp only [step, prepare, args, if_true, empty, alloc, locals, set_locals]
  exact .silent _

theorem read_sp (t : Model) (b : Block) :
    readValue t.target (.Vptr b POfs.zero) = some (.ptr b 0) := by
  apply (readValue_iff ..).mpr
  cases t <;> rfl

variable {ι α : Type} {index : Rpair ArgLoc → Option ι} {loc : ι → Rpair ArgLoc}
  {vals : ι → Val}

private theorem accepted {ty : Xtype} {vs : List Val} {ps : List (Rpair ArgLoc)}
    (typed : ∀ i, (readValue t.target (vals i)).isSome && argType t.target (vals i) ty)
    (actual : Homogeneous.Arguments loc vals ps vs) {tys : List Xtype}
    (size : ps.length = tys.length) (same : tys.all (· == ty) = true) :
    acceptArgs t.target vs tys = true := by
  induction actual generalizing tys with
  | nil =>
    cases tys <;> simp [acceptArgs] at size ⊢
  | cons i tail ih =>
    cases tys with
    | nil => simp at size
    | cons head tys =>
      simp only [List.length_cons, Nat.succ.injEq] at size
      simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at same
      obtain ⟨rfl, h⟩ := same
      rw [acceptArgs, typed i, Bool.true_and]
      exact ih size h

theorem homogeneous {ty : Xtype} {f : Function} {vs : List Val} {v : Val}
    {compile : Homogeneous.Vars ι → Expr → Option α} {code : α}
    (inv : ∀ i, index (loc i) = some i)
    (gen : Homogeneous.compileFunction t ty index compile f = some code)
    (actual : Homogeneous.Arguments loc vals (loc_arguments t f.fn_sig) vs)
    (typed : ∀ i, (readValue t.target (vals i)).isSome && argType t.target (vals i) ty)
    (eval : ∀ vars x env, Homogeneous.Agree vars vals env → compile vars x = some code →
      ∀ ge b m, evalIn t.target ge (.Vptr b POfs.zero) env m x = some v)
    (eff : Effects) (ge : genv) (m : Mem) (k : Cont) :
    ∃ m', Smallstep.Star (step t.target eff) ge (.Callstate (.Internal f) vs k m) E0
      (.Returnstate v (call_cont k) m') := by
  simp only [Homogeneous.compileFunction, Option.bind_eq_bind, Option.bind_eq_some_iff] at gen
  obtain ⟨_, guardOk, vars, assigned, x, body, compiled⟩ := gen
  have empty : f.fn_stackspace = 0 := by
    by_cases ne : f.fn_stackspace = 0
    · exact ne
    simp [guard, ne] at guardOk
  have locals : f.fn_vars = [] := by
    cases h : f.fn_vars with
    | nil => rfl
    | cons => simp [guard, h] at guardOk
  have same : f.fn_sig.sig_args.all (· == ty) = true := by
    by_cases ok : f.fn_sig.sig_args.all (· == ty) = true
    · exact ok
    simp [guard, ok] at guardOk
  have args := accepted typed actual (loc_arguments_length t f.fn_sig) same
  exact internal args empty locals body
    (eval vars x _ (Homogeneous.assign_agree inv actual assigned) compiled) eff ge m k

end LCC.RISCV.TargetCall
