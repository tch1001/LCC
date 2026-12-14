/-
  A source stack and a typed store can have different numbers of writes.
  On block exit the source drops its new bindings, while the target keeps
  the writes to stamps that were live before the block.
-/
import LCC.Cparser.ElabScopedCheck
import LCC.Cparser.ElabLoopFlow
import LCC.Cparser.ScopedLoopSemantics

namespace LCC.Cparser.ElabProof.Loops.Scoped

open CSemantics.ScopedLoops

def Outer (Γ Δ : Context) : Prop := ∃ ids : Scope, Δ.ids = ids ++ Γ.ids

theorem Outer.refl (Γ : Context) : Outer Γ Γ := ⟨[], rfl⟩

theorem Outer.push {Γ Δ} (outer : Outer Γ Δ) (i : C.ident) : Outer Γ (Δ.push i) := by
  obtain ⟨ids, h⟩ := outer
  exact ⟨i :: ids, by simp [Context.push, h]⟩

private theorem keepBindings {σ τ Γ ρ υ} (before : Bindings σ Γ ρ) (after : Bindings τ Γ υ) :
    Bindings (restrict σ τ) Γ υ := by
  induction before generalizing υ with
  | nil => cases after; exact .nil
  | cons head _ ih =>
      cases after with
      | cons last tail =>
          exact .cons (by rw [lookup_restrict, head]; exact last) (ih tail)

/-- Even if an abrupt exit skips some declarations, all bindings present
    at the block entrance remain accessible with their current values. -/
theorem restore {Γ Δ ρ σ υ τ} (before : MatchStore Γ ρ σ) (after : MatchStore Δ υ τ)
    (outer : Outer Γ Δ) :
    MatchStore Γ (υ.drop (υ.length - ρ.length)) (restrict σ τ) := by
  obtain ⟨ids, eq⟩ := outer
  have tail := after.bindings.drop ids.length
  rw [eq, List.drop_left] at tail
  refine ⟨?_, ?_, before.unique⟩
  · rw [after.bindings.length, before.bindings.length, eq, List.length_append,
      Nat.add_sub_cancel]
    exact keepBindings before.bindings tail
  · intro i h
    rw [lookup_restrict, before.unused i h]
    rfl

theorem leaveAligned {j Γ Δ ρ σ s t} (before : MatchStore Γ ρ σ) (outer : Outer Γ Δ)
    (a : Aligned j Δ s t) : Aligned j Γ (close ρ s) (t.map (leave σ)) := by
  cases a with
  | fail => exact .fail
  | ret v => exact .ret v
  | normal env => exact .normal (restore before env outer)
  | broken jump env => exact .broken jump (restore before env outer)
  | continued jump env => exact .continued jump (restore before env outer)

theorem leaveSeq {j Γ Δ ρ σ s t k k'} (before : MatchStore Γ ρ σ) (outer : Outer Γ Δ)
    (a : Aligned j Δ s t)
    (tail : ∀ {υ τ}, MatchStore Δ υ τ → Aligned j Γ (close ρ (k υ)) ((k' τ).map (leave σ))) :
    Aligned j Γ (close ρ (s >>= fun x => sequence x k))
      ((t >>= fun x => CSemantics.Loops.sequence x k').map (leave σ)) := by
  cases a with
  | fail => exact .fail
  | ret v => exact .ret v
  | normal env => exact tail env
  | broken jump env => exact .broken jump (restore before env outer)
  | continued jump env => exact .continued jump (restore before env outer)

theorem Declaration.preserve {Γ names s t i} (h : Declaration Γ names s t i)
    {ρ σ} (env : MatchStore Γ ρ σ) (n : Nat) (j : Bool) :
    Aligned j (Γ.push i) (run n ρ s) (CSemantics.ScopedLoops.run n σ t) := by
  cases n with
  | zero => exact .fail
  | succ n =>
      cases h with
      | localInt _ same fresh init =>
          exact .lift (ElabProof.TypedStmt.preserve (.decl same fresh init) env)

end LCC.Cparser.ElabProof.Loops.Scoped
