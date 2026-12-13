/-
  Direct elaboration of signed integer function bodies. Both the
  admissibility judgment and fuel bounds refer only to the input.
-/
import LCC.Cparser.ElabArithmeticProof
import LCC.Cparser.ElabComplete

namespace LCC.Cparser.ElabProof

def Budgeted (Γ : Scope) (s : expression) : Prop :=
  ∃ n, arithmetic Γ s = some n ∧ n ≤ 64 * ((reprStr s).length + 2)

theorem Budgeted.small {Γ s n} (h : arithmetic Γ s = some n) (bound : n ≤ 128) :
    Budgeted Γ s :=
  ⟨n, h, arithmetic_bound bound⟩

theorem Budgeted.compile {Γ : Context} {s env} (h : Budgeted Γ.ids s)
    (lexical : LocalScope Γ env) :
    ∃ t, IntExpr Γ.ids s t ∧ ∀ {env'}, LocalScope Γ env' → ∀ ctx l,
      Elab.elab_expr ctx l env' s = pure (t, env') := by
  obtain ⟨n, hn, bound⟩ := h
  obtain ⟨t, typed, _⟩ := arithmetic_stable lexical hn default ⟨"", 0⟩
  exact ⟨t, typed, fun lex => typed.elaborates lex hn bound⟩

mutual
  inductive DirectStmt (Γ : Scope) : statement → Nat → Prop where
    | skip {l} : DirectStmt Γ (.NOP l) 0
    | ret {e l} : Budgeted Γ e → DirectStmt Γ (.RETURN (some e) l) 0
    | computation {e l} : Budgeted Γ e → DirectStmt Γ (.COMPUTATION e l) 0
    | ite {e a b l n m} : Budgeted Γ e → DirectStmt Γ a n → DirectStmt Γ b m →
        DirectStmt Γ (.If e a (some b) l) (max n m + 2)
    | ifOnly {e a l n} : Budgeted Γ e → DirectStmt Γ a n →
        DirectStmt Γ (.If e a none l) (n + 2)
    | block {ss l n} : DirectBody Γ ss n → DirectStmt Γ (.BLOCK ss l) (n + 2)
  inductive DirectBody (Γ : Scope) : List statement → Nat → Prop where
    | nil : DirectBody Γ [] 0
    | cons {s ss n m} : DirectStmt Γ s n → DirectBody Γ ss m →
        DirectBody Γ (s :: ss) (max n m + 1)
end

theorem DirectStmt.ordinary {Γ s n} (h : DirectStmt Γ s n) : ∀ d, s ≠ .DEFINITION d := by
  cases h <;> simp

theorem DirectBody.expand {Γ ss n} (h : DirectBody Γ ss n) : expandDecls ss = ss := by
  cases h with
  | nil => rfl
  | cons first rest =>
      have ih := rest.expand
      cases first <;> simp [expandDecls, ih]

mutual
  theorem DirectStmt.labels {Γ s n} (h : DirectStmt Γ s n)
      (set : Std.TreeSet String compare) : Elab.stmt_labels_do set s = pure set := by
    cases h with
    | skip | ret _ | computation _ => simp [Elab.stmt_labels_do]
    | ite _ a b => rw [Elab.stmt_labels_do, a.labels, pure_bind, b.labels]
    | ifOnly _ a => rw [Elab.stmt_labels_do, a.labels]
    | block body => rw [Elab.stmt_labels_do, body.labels]

  theorem DirectBody.labels {Γ ss n} (h : DirectBody Γ ss n)
      (set : Std.TreeSet String compare) : ss.foldlM Elab.stmt_labels_do set = pure set := by
    cases h with
    | nil => rfl
    | cons a rest => rw [List.foldlM_cons, a.labels, pure_bind, rest.labels]
end

private theorem same (Γ : Context) : Extends Γ Γ := ⟨rfl, Nat.le_refl _⟩
private theorem blockSame (Γ : Context) : BlockScope Γ Γ := by simp [BlockScope]

mutual
  theorem DirectStmt.compile {Γ : Context} {s n env} (h : DirectStmt Γ.ids s n)
      (lexical : LocalScope Γ env) :
      ∃ t, TypedStmt Γ s t Γ ∧ ∀ {env'}, LocalScope Γ env' → ∀ ctx : Elab.elab_context,
        ctx.ctx_return_typ = intTy → Elab.StableStmt env' ctx n s t := by
    cases h with
    | skip => exact ⟨_, .skip, fun _ _ _ => .skip⟩
    | ret e =>
        obtain ⟨t, typed, run⟩ := e.compile lexical
        exact ⟨_, .ret typed, fun lex ctx ret => .ret ret (run lex ctx _) typed.type⟩
    | computation e =>
        obtain ⟨t, typed, run⟩ := e.compile lexical
        exact ⟨_, .pure typed, fun lex ctx _ => .computation (run lex ctx _)⟩
    | @ite _ _ _ l _ _ e yes no =>
        obtain ⟨t, typed, run⟩ := e.compile lexical
        obtain ⟨x, tx, left⟩ := yes.compile lexical
        obtain ⟨y, ty, right⟩ := no.compile lexical
        refine ⟨_, .ite (k := Elab.elab_loc l) typed tx (same Γ) ty (same Γ), ?_⟩
        intro env' lex ctx ret
        exact .ite (fun g => run (lex.new_scope g) ctx _) typed.type
          (fun g h => left ((lex.new_scope g).new_scope h) ctx ret)
          (fun g h => right ((lex.new_scope g).new_scope h) ctx ret)
    | @ifOnly _ _ l _ e yes =>
        obtain ⟨t, typed, run⟩ := e.compile lexical
        obtain ⟨x, tx, left⟩ := yes.compile lexical
        refine ⟨_, .ifOnly (k := Elab.elab_loc l) (m := Cutil.no_loc) typed tx (same Γ), ?_⟩
        intro env' lex ctx ret
        exact .ifOnly (fun g => run (lex.new_scope g) ctx _) typed.type
          (fun g h => left ((lex.new_scope g).new_scope h) ctx ret)
    | block body =>
        obtain ⟨ts, typed, run⟩ := body.compile lexical
        rw [← body.expand] at typed
        exact ⟨_, .block typed (blockSame Γ), fun lex ctx ret =>
          .block (fun g => run (lex.new_scope g) ctx ret)⟩

  theorem DirectBody.compile {Γ : Context} {ss n env} (h : DirectBody Γ.ids ss n)
      (lexical : LocalScope Γ env) :
      ∃ ts, TypedBlock Γ ss ts Γ ∧ ∀ {env'}, LocalScope Γ env' → ∀ ctx : Elab.elab_context,
        ctx.ctx_return_typ = intTy → Elab.StableBody env' ctx n ss ts := by
    cases h with
    | nil => exact ⟨_, .nil, fun _ _ _ => .nil⟩
    | cons a rest =>
        obtain ⟨x, tx, head⟩ := a.compile lexical
        obtain ⟨xs, txs, tail⟩ := rest.compile lexical
        exact ⟨_, .cons tx txs, fun lex ctx ret =>
          .cons a.ordinary (head lex ctx ret) (tail lex ctx ret)⟩
end

/-- Correctness of the real statement worker, including branch scopes. -/
theorem DirectStmt.elaborates {Γ : Context} {s n env} (h : DirectStmt Γ.ids s n)
    (lexical : LocalScope Γ env) (ctx : Elab.elab_context) (ret : ctx.ctx_return_typ = intTy)
    (bound : n ≤ 64 * ((reprStr s).length + 2)) :
    ∃ t, Elab.elab_stmt env ctx s = pure (t, env) ∧ TypedStmt Γ s t Γ := by
  obtain ⟨t, typed, run⟩ := h.compile lexical
  exact ⟨t, (run lexical ctx ret).run bound, typed⟩

/-- The actual function-body elaborator performs the label pass first,
    constructs the return context and enters the block without a new
    scope. All those steps are included in the monadic equation. -/
theorem DirectBody.elaborates {Γ : Context} {ss n env} (h : DirectBody Γ.ids ss n)
    (lexical : LocalScope Γ env) (vararg inline : Bool) (l : loc)
    (bound : n+1 ≤ 64 * ((reprStr (statement.BLOCK ss l)).length + 2)) :
    ∃ t, Elab.elab_funbody intTy vararg inline env (.BLOCK ss l) = pure t ∧
      TypedStmt Γ (.BLOCK ss l) t Γ := by
  obtain ⟨ts, typed, run⟩ := h.compile lexical
  have labels : Elab.stmt_labels (.BLOCK ss l) = pure {} := by
    rw [Elab.stmt_labels, Elab.stmt_labels_do, h.labels]
  rw [← h.expand] at typed
  exact ⟨_, Elab.StableBody.funbody vararg inline labels (run lexical) bound,
    .block typed (blockSame Γ)⟩

theorem DirectBody.run {Γ : Context} {ss n env} (h : DirectBody Γ.ids ss n)
    (lexical : LocalScope Γ env) (vararg inline : Bool) (l : loc)
    (bound : n+1 ≤ 64 * ((reprStr (statement.BLOCK ss l)).length + 2))
    (st : Elab.ElabState) (ds : Diagnostics.DiagState) :
    ∃ t, Diagnostics.Diag.run
          (StateT.run (Elab.elab_funbody intTy vararg inline env (.BLOCK ss l)) st) ds =
        .ok ((t, st), ds) ∧
      (checkStmt Γ (.BLOCK ss l) t).isSome = true ∧
      ∀ ρ σ, MatchStore Γ ρ σ →
        MatchOutcome Γ (evalStmt ρ (.BLOCK ss l)) (CSemantics.evalStmt σ t) := by
  obtain ⟨t, result, typed⟩ := h.elaborates lexical vararg inline l bound
  refine ⟨t, ?_, ?_, fun _ _ agree => typed.preserve agree⟩
  · rw [result]
    rfl
  · rw [typed.checked]
    rfl

end LCC.Cparser.ElabProof
