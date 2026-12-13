/- RV32 ILP32D calls returning a split long long. -/
import LCC.RISCV.SplitSelection
import LCC.RISCV.CallProof

namespace LCC.RISCV.SplitLong

def pairLocation (i : Arg) : Rpair ArgLoc :=
  .Twolong (.reg (hi i).mreg) (.reg (lo i).mreg)

def pairIndex (p : Rpair ArgLoc) : Option Arg :=
  (List.finRange 4).find? (fun i => pairLocation i == p)

theorem pairIndex_location (i : Arg) : pairIndex (pairLocation i) = some i := by
  revert i
  decide +kernel

def assign : List Ident → List (Rpair ArgLoc) → Option Vars
  | [], [] => some (fun _ => none)
  | id :: ids, p :: ps => do
    let i ← pairIndex p
    let tail ← assign ids ps
    return fun key => if key = id then some i else tail key
  | _, _ => none

def compileFunction (f : Cminor.Function) : Option Code := do
  guard (f.fn_sig.sig_cc == cc_default && f.fn_sig.sig_res == .Xlong &&
    f.fn_sig.sig_args.all (· == .Xlong) && f.fn_vars.isEmpty && f.fn_stackspace == 0)
  let vars ← assign f.fn_params (loc_arguments .rv32 f.fn_sig)
  let expr ← returnExpr f.fn_body
  compileCminor vars expr

inductive Arguments (args : Arg → Int64) : List (Rpair ArgLoc) → List Val → Prop where
  | nil : Arguments args [] []
  | cons (i : Arg) {ps vs} (tail : Arguments args ps vs) :
      Arguments args (pairLocation i :: ps) (.Vlong (args i) :: vs)

private theorem bind_some {α β : Type} {x : Option α} {f : α → Option β} {b : β} :
    (x >>= f) = some b ↔ ∃ a, x = some a ∧ f a = some b := Option.bind_eq_some_iff

theorem assign_agree {args : Arg → Int64} {ps : List (Rpair ArgLoc)} {vs : List Val}
    (a : Arguments args ps vs) {ids : List Ident} {vars : Vars}
    (ok : assign ids ps = some vars) : Agree vars args (Cminor.set_params vs ids) := by
  induction a generalizing ids vars with
  | nil =>
    cases ids <;> simp [assign] at ok
    subst vars
    simp [Agree]
  | cons i tail ih =>
    cases ids with
    | nil => simp [assign] at ok
    | cons id ids =>
      simp only [assign, pairIndex_location, bind_some, pure, Option.some.injEq] at ok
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

/-- All four RV32 input pairs carry concrete bits. Only the pairs found
    by loc_arguments are associated with Cminor argument values. -/
theorem compileFunction_call [ExternalCalls] {f : Cminor.Function} {code : Code}
    (gen : compileFunction f = some code)
    {rs : Regs} {args : Arg → Int64} (incoming : Incoming rs args)
    {vs : List Val} (actual : Arguments args (loc_arguments .rv32 f.fn_sig) vs)
    {ge : Cminor.genv} {m m' : Mem} {tr : Trace} {v : Val}
    (call : Cminor.EvalFuncall ge m (.Internal f) vs tr m' v) :
    tr = E0 ∧ ∃ n, v = .Vlong n ∧ holds (run code rs) (.arg 0) (.arg 1) n := by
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
    exact ⟨ht, compileCminor_correct (assign_agree actual assigned) incoming compiled ev⟩

end LCC.RISCV.SplitLong
