/-
  A direct theorem about the real expression elaborator. The source
  grammar here is intentionally smaller than the translation validator.
-/
import LCC.Cparser.ElabIntProof
import LCC.Cparser.ElabEnvProof

namespace LCC.Cparser.ElabProof

inductive Primary (Γ : Scope) : expression → Prop where
  | literal {s n} : ElabProof.literal s = some n → Primary Γ (.CONSTANT (.CONST_INT s))
  | var {x i} : resolve Γ x = some i → Primary Γ (.VARIABLE x)

theorem Primary.elaborates {Γ : Context} {env s} (lexical : LocalScope Γ env)
    (h : Primary Γ.ids s) (ctx : Elab.elab_context) (l : loc) :
    ∃ t, Elab.elab_expr ctx l env s = pure (t, env) ∧ IntExpr Γ.ids s t := by
  cases h with
  | @literal str n hn =>
      refine ⟨.mk (.EConst (.CInt n .IInt str)) intTy, ?_, .const hn⟩
      rw [Elab.elab_expr_constant, elab_constant_correct hn, pure_bind]
      rfl
  | @var x i hi =>
      exact ⟨_, Elab.elab_expr_auto ctx l (lexical.visible x i hi), .var hi⟩

/-- No validator-success premise. For every initial state and diagnostic
    buffer the public expression elaborator succeeds without side effects,
    and its returned typed tree is accepted and semantically agrees. -/
theorem Primary.run {Γ : Context} {env s} (lexical : LocalScope Γ env)
    (h : Primary Γ.ids s) (ctx : Elab.elab_context) (l : loc)
    (st : Elab.ElabState) (ds : Diagnostics.DiagState) :
    ∃ t,
      Diagnostics.Diag.run (StateT.run (Elab.elab_expr ctx l env s) st) ds =
        .ok (((t, env), st), ds) ∧
      (checkExpr Γ.ids s t).isSome = true ∧
      ∀ ρ σ, Agree Γ.ids ρ σ → evalExpr ρ s = CSemantics.evalExp σ t := by
  obtain ⟨t, runEq, typed⟩ := h.elaborates lexical ctx l
  refine ⟨t, ?_, ?_, fun _ _ agree => typed.eval_eq agree⟩
  · rw [runEq]
    rfl
  · rw [checkExpr_complete typed]
    rfl

end LCC.Cparser.ElabProof
