/-
  The assignments that initialize an object are the same on both sides.
-/
import LCC.Cparser.ElabObjectExprProof

namespace LCC.Cparser.ElabProof.Objects

open CSemantics.Objects (Out Log after apart effects store)

variable {W : World} {ρ : Scope} {Γ : Ctx} {Γ' : CSemantics.Objects.Ctx}

theorem after_after {α} (X Y : Log) (r : Option (Out α)) : after X (after Y r) = after (X ++ Y) r := by
  rcases r with _ | ⟨a, m, Z⟩ <;> simp [after]

theorem after_nil {α} (r : Option (Out α)) : after [] r = r := by
  rcases r with _ | ⟨a, m, Z⟩ <;> rfl

theorem TypedSource.valueAt {s e} (h : TypedSource W ρ s e) (L : Linked W Γ Γ') (t : Ty) (m : Mem) :
    assignedAt Γ.temps Γ' t m e = s.valueAt Γ ρ t m := by
  cases h with
  | expr h => rw [assignedAt, Source.valueAt, CSemantics.Objects.Ctx.type, L.names, h.type, h.eval L, L.env, L.layout]
  | constant h => rw [h.valueAt L.names L.layout, h.source]

theorem TypedStep.value {k b s e} (h : TypedStep W ρ k s e) (L : Linked W Γ Γ')
    (hb : Γ'.find k = some b) (m : Mem) : CSemantics.Mode.value Γ.temps Γ' m e = do
      let (v, m, X) ← s.source.valueAt Γ ρ s.goal m
      let (w, m, Y) ← store (layout Γ.env) s.type (s.spot.item b) v m
      guard (apart (effects X) Y)
      return (w, m, X ++ Y) := by
  obtain ⟨ha, hy, he⟩ := h
  rw [ha.value L.names hb hy, L.layout]
  simp only [he.valueAt L]

theorem TypedSteps.perform {k b ss es} (h : TypedSteps W ρ k ss es) (L : Linked W Γ Γ')
    (hb : Γ'.find k = some b) (m : Mem) : CSemantics.Mode.perform Γ.temps Γ' es m = assignAll Γ ρ b ss m := by
  induction h generalizing m with
  | nil => rfl
  | @cons s _ _ _ h _ ih =>
      rw [CSemantics.Mode.perform, assignAll, h.value L hb]
      simp only [bind]
      cases s.source.valueAt Γ ρ s.goal m with
      | none => rfl
      | some x =>
          obtain ⟨v, m, X⟩ := x
          simp only [Option.bind_some]
          cases store _ s.type (s.spot.item b) v m with
          | none => rfl
          | some y =>
              simp only [Option.bind_some, guard, ih]
              split <;> rfl

/-- An initializer has the same effect on both sides. -/
theorem TypedInit.perform {fill t i id ty i' b} (h : TypedInit W ρ fill t i id ty i')
    (L : Linked W Γ Γ') (hb : Γ'.find id.stamp = some b) (m : Mem) : (do
      let es ← CSemantics.Objects.steps Γ'.names fill (.mk (.EVar id) ty) i'
      CSemantics.Mode.perform Γ.temps Γ' es m) = (do
      let ss ← plan ρ Γ.env fill t {} i
      assignAll Γ ρ b ss m) := by
  obtain ⟨hs, he, h⟩ := h
  rw [L.names, he, ← L.env, hs]
  exact h.perform L hb m

end LCC.Cparser.ElabProof.Objects
