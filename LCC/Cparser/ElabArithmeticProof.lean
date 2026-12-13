/-
  Direct correctness of the real recursive arithmetic elaborator.
  The source-only pass computes a sufficient recursion budget. Its
  success does not depend on a supplied target or monadic execution.
-/
import LCC.Cparser.ElabPrimaryProof

namespace LCC.Cparser.ElabProof

/-- Check the source grammar and scope, accounting for the additional
    recursive helper step that some binary operators use. -/
def arithmetic (Γ : Scope) : expression → Option Nat
  | .CONSTANT (.CONST_INT str) => literal str >>= fun _ => some 1
  | .VARIABLE x => resolve Γ x >>= fun _ => some 1
  | .UNARY op a => unaryOp op >>= fun _ =>
      arithmetic Γ a >>= fun n => some (n + 1)
  | .BINARY op a b => binaryOp op >>= fun _ =>
      arithmetic Γ a >>= fun n =>
      arithmetic Γ b >>= fun m => some (max n m + 2)
  | .QUESTION c a b =>
      arithmetic Γ c >>= fun k =>
      arithmetic Γ a >>= fun n =>
      arithmetic Γ b >>= fun m => some (max k (max n m) + 1)
  | .CAST ([.SpecType .Tint], .JUSTBASE) (.SINGLE_INIT a) =>
      arithmetic Γ a >>= fun n => some (n + 1)
  | _ => none

theorem IntExpr.arithmetic_some {Γ a x} (h : IntExpr Γ a x) :
    ∃ n, arithmetic Γ a = some n := by
  induction h with
  | const v | var v => simp [arithmetic, v]
  | unary op _ ih => obtain ⟨n, hn⟩ := ih; simp [arithmetic, hn, op]
  | binary op _ _ ih₁ ih₂ =>
      obtain ⟨n, hn⟩ := ih₁
      obtain ⟨m, hm⟩ := ih₂
      simp [arithmetic, hn, hm, op]
  | cond _ _ _ ih₀ ih₁ ih₂ =>
      obtain ⟨k, hk⟩ := ih₀
      obtain ⟨n, hn⟩ := ih₁
      obtain ⟨m, hm⟩ := ih₂
      simp [arithmetic, hk, hn, hm]
  | cast _ ih => obtain ⟨n, hn⟩ := ih; simp [arithmetic, hn]

private theorem unary_pair {op op'} (h : unaryOp op = some op') :
    Elab.StableExpr.Unary op op' := by
  cases op <;> simp [unaryOp] at h <;> subst op' <;> constructor

private theorem binary_pair {op op'} (h : binaryOp op = some op') :
    Elab.StableExpr.Binary op op' := by
  cases op <;> simp [binaryOp] at h <;> subst op' <;> constructor

theorem arithmetic_stable {Γ : Context} {env s n} (lexical : LocalScope Γ env)
    (h : arithmetic Γ.ids s = some n) (ctx : Elab.elab_context) (l : loc) :
    ∃ t, IntExpr Γ.ids s t ∧ Elab.StableExpr ctx l env n s t := by
  induction s using arithmetic.induct generalizing n <;>
    simp [arithmetic, Option.bind_eq_some_iff] at h
  case case1 =>
    obtain ⟨⟨v, hv⟩, rfl⟩ := h
    exact ⟨_, .const hv, .constant (elab_constant_correct hv l)⟩
  case case2 =>
    obtain ⟨⟨i, hi⟩, rfl⟩ := h
    exact ⟨_, .var hi, .localVar (lexical.visible _ i hi)⟩
  case case3 ih =>
    obtain ⟨⟨_, op⟩, _, hn, rfl⟩ := h
    obtain ⟨_, typed, run⟩ := ih hn
    exact ⟨_, .unary op typed, .unary (unary_pair op) run typed.type⟩
  case case4 iha ihb =>
    obtain ⟨⟨_, op⟩, _, hn, _, hm, rfl⟩ := h
    obtain ⟨_, ta, ra⟩ := iha hn
    obtain ⟨_, tb, rb⟩ := ihb hm
    exact ⟨_, .binary op ta tb, .binary (binary_pair op) ra rb ta.type tb.type⟩
  case case5 ihc iha ihb =>
    obtain ⟨_, hk, _, hn, _, hm, rfl⟩ := h
    obtain ⟨_, tc, rc⟩ := ihc hk
    obtain ⟨_, ta, ra⟩ := iha hn
    obtain ⟨_, tb, rb⟩ := ihb hm
    exact ⟨_, .cond tc ta tb, .cond rc ra rb tc.type ta.type tb.type⟩
  case case6 ih =>
    obtain ⟨_, hn, rfl⟩ := h
    obtain ⟨_, typed, run⟩ := ih hn
    exact ⟨_, .cast typed, .cast run typed.type⟩

/-- Elaboration is deterministic at the level of the typed tree as well
    as the return observation. This is a property of the declarative rules. -/
theorem IntExpr.unique {Γ a t u} (h : IntExpr Γ a t) (j : IntExpr Γ a u) : t = u := by
  induction h generalizing u <;> cases j <;> simp_all
  all_goals repeat' first | apply And.intro | solve_by_elim

theorem IntExpr.elaborates {Γ : Context} {env s t n} (lexical : LocalScope Γ env)
    (typed : IntExpr Γ.ids s t) (h : arithmetic Γ.ids s = some n)
    (bound : n ≤ 64 * ((reprStr s).length + 2)) (ctx : Elab.elab_context) (l : loc) :
    Elab.elab_expr ctx l env s = pure (t, env) := by
  obtain ⟨u, ju, stable⟩ := arithmetic_stable lexical h ctx l
  rw [typed.unique ju]
  exact stable.runWithFuel bound

/-- For the public API a sufficient budget can be discharged without
    computing any representation, for example at a symbolic variable. -/
theorem arithmetic_bound {s : expression} {n : Nat} (h : n ≤ 128) :
    n ≤ 64 * ((reprStr s).length + 2) := by omega

/-- No elaborated result or validation premise. For every initial state
    the actual elaborator returns a typed expression, preserves the
    complete state and diagnostic buffer, and agrees on partial values. -/
theorem arithmetic_run {Γ : Context} {env s n} (lexical : LocalScope Γ env)
    (h : arithmetic Γ.ids s = some n) (bound : n ≤ 64 * ((reprStr s).length + 2))
    (ctx : Elab.elab_context) (l : loc) (st : Elab.ElabState) (ds : Diagnostics.DiagState) :
    ∃ t,
      Diagnostics.Diag.run (StateT.run (Elab.elab_expr ctx l env s) st) ds =
        .ok (((t, env), st), ds) ∧
      (checkExpr Γ.ids s t).isSome = true ∧
      ∀ ρ σ, Agree Γ.ids ρ σ → evalExpr ρ s = CSemantics.evalExp σ t := by
  obtain ⟨t, typed, stable⟩ := arithmetic_stable lexical h ctx l
  refine ⟨t, ?_, ?_, fun _ _ agree => typed.eval_eq agree⟩
  · rw [stable.runWithFuel bound]
    rfl
  · rw [checkExpr_complete typed]
    rfl

end LCC.Cparser.ElabProof
