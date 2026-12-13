/- Shared Cminor call reasoning for homogeneous register arguments. -/
import LCC.RISCV.CallProof

namespace LCC.RISCV.Homogeneous

variable {ι α : Type}

abbrev Vars (ι : Type) := Ident → Option ι

def assign (index : Rpair ArgLoc → Option ι) : List Ident → List (Rpair ArgLoc) → Option (Vars ι)
  | [], [] => some (fun _ => none)
  | id :: ids, p :: ps => do
    let i ← index p
    let tail ← assign index ids ps
    return fun key => if key = id then some i else tail key
  | _, _ => none

def compileFunction (t : Model) (ty : Xtype) (index : Rpair ArgLoc → Option ι)
    (compile : Vars ι → Cminor.Expr → Option α) (f : Cminor.Function) : Option α := do
  guard (f.fn_sig.sig_cc == cc_default && f.fn_sig.sig_res == ty &&
    f.fn_sig.sig_args.all (· == ty) && f.fn_vars.isEmpty && f.fn_stackspace == 0)
  let vars ← assign index f.fn_params (loc_arguments t f.fn_sig)
  let expr ← returnExpr f.fn_body
  compile vars expr

inductive Arguments (loc : ι → Rpair ArgLoc) (vals : ι → Val) :
    List (Rpair ArgLoc) → List Val → Prop where
  | nil : Arguments loc vals [] []
  | cons (i : ι) {ps vs} (tail : Arguments loc vals ps vs) :
      Arguments loc vals (loc i :: ps) (vals i :: vs)

private theorem bind_some {β : Type} {x : Option α} {f : α → Option β} {b : β} :
    (x >>= f) = some b ↔ ∃ a, x = some a ∧ f a = some b := Option.bind_eq_some_iff

variable {index : Rpair ArgLoc → Option ι} {loc : ι → Rpair ArgLoc} {vals : ι → Val}

def Agree (vars : Vars ι) (vals : ι → Val) (env : Cminor.env) : Prop :=
  ∀ id i, vars id = some i → PTree.get id env = some (vals i)

theorem assign_agree (inv : ∀ i, index (loc i) = some i)
    {ps : List (Rpair ArgLoc)} {vs : List Val}
    (a : Arguments loc vals ps vs) {ids : List Ident} {vars : Vars ι}
    (ok : assign index ids ps = some vars) : Agree vars vals (Cminor.set_params vs ids) := by
  induction a generalizing ids vars with
  | nil =>
    cases ids <;> simp [assign] at ok
    subst vars
    simp [Agree]
  | cons i tail ih =>
    cases ids with
    | nil => simp [assign] at ok
    | cons id ids =>
      simp only [assign, inv, bind_some, pure, Option.some.injEq] at ok
      obtain ⟨_, rfl, rest, hr, rfl⟩ := ok
      intro key j hk
      by_cases hit : key = id
      · subst key
        simp at hk
        subst j
        exact PTree.gss _ _ _
      · simp only [hit, if_false] at hk
        rw [Cminor.set_params, PTree.gso _ _ _ _ hit]
        exact ih hr _ _ hk

theorem compiled_call [ExternalCalls] {t : Model} {ty : Xtype} {f : Cminor.Function}
    {compile : Vars ι → Cminor.Expr → Option α} {code : α}
    (inv : ∀ i, index (loc i) = some i)
    (gen : compileFunction t ty index compile f = some code)
    {vs : List Val} (actual : Arguments loc vals (loc_arguments t f.fn_sig) vs)
    {ge : Cminor.genv} {m m' : Mem} {tr : Trace} {v : Val}
    (call : Cminor.EvalFuncall ge m (.Internal f) vs tr m' v) :
    tr = E0 ∧ ∃ vars x sp mem env, Agree vars vals env ∧ compile vars x = some code ∧
      Cminor.EvalExpr ge sp env mem x v := by
  simp only [compileFunction, bind_some] at gen
  obtain ⟨_, guardOk, vars, assigned, x, body, compiled⟩ := gen
  have empty : f.fn_vars = [] := by
    cases h : f.fn_vars with
    | nil => rfl
    | cons => simp [guard, h] at guardOk
  cases call with
  | eval_funcall_internal _ _ _ _ _ e _ _ _ out _ _ _ _ he ex res _ =>
    rw [empty, Cminor.set_locals] at he
    subst e
    obtain ⟨_, eq, ht, _, _, ev⟩ := returnExpr_sound body ex
    subst out
    simp only [Cminor.outcome_result_value] at res
    subst v
    exact ⟨ht, vars, x, _, _, _, assign_agree inv actual assigned, compiled, ev⟩

end LCC.RISCV.Homogeneous
