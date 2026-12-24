/-
  The assignments that initialize an object are the same on both sides.
-/
import LCC.Cparser.ElabObjectExprProof

namespace LCC.Cparser.ElabProof.Objects

open CSemantics.Objects (Out Item Log Names Composites after apart effects evalBinary rvalue
  converted assign member)

variable {W : World} {ρ : Scope} {Γ : Ctx} {Γ' : CSemantics.Objects.Ctx}

theorem after_after {α} (X Y : Log) (r : Option (Out α)) : after X (after Y r) = after (X ++ Y) r := by
  rcases r with _ | ⟨a, m, Z⟩ <;> simp [after]

theorem after_nil {α} (r : Option (Out α)) : after [] r = r := by
  rcases r with _ | ⟨a, m, Z⟩ <;> rfl

/-! ## Access paths -/

/-- The offset of a member does not depend on the block. -/
theorem member_block {K : Composites} {f t b c o i} (h : member K f t b o = some i) :
    ∃ q, i = .place b q ∧ member K f t c o = some (.place c q) := by
  cases t <;> simp only [member] at h ⊢ <;> try contradiction
  all_goals
    simp only [bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨co, hc, h⟩ := h
    split at h <;> cases h
    rename_i d hd
    exact ⟨_, rfl, co, hc, by rw [hd]⟩

theorem locate_eval (L : Linked W Γ Γ') {p k o b} (h : locate W.names p = some (k, o))
    (hb : Γ'.find k = some b) (m : Mem) :
    CSemantics.Mode.eval Γ.temps Γ' m p = some (.place b o, m, []) := by
  induction p using locate.induct generalizing k o with
  | case1 i ty =>
      cases h
      rw [CSemantics.Mode.eval_var, CSemantics.Objects.eval, hb]; rfl
  | case2 p n s u ty ih =>
      rw [locate] at h
      simp only [bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨k', o'⟩, hp, t, ht, h⟩ := h
      split at h <;> cases h
      rw [CSemantics.Mode.eval_binop, ih hp hb]
      simp only [CSemantics.Objects.Ctx.type, L.names, ht, CSemantics.Mode.eval_const]
      rfl
  | case3 f p ty ih =>
      rw [locate] at h
      simp only [bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨k', o'⟩, hp, t, ht, h⟩ := h
      split at h <;> cases h
      rename_i hi
      obtain ⟨q, eq, hq⟩ := member_block (c := b) hi
      cases eq
      rw [CSemantics.Mode.eval_unop, ih hp hb]
      simp only [CSemantics.Objects.Ctx.type, L.names, ht]
      simp [CSemantics.Objects.evalUnary, hq]
  | case4 => simp [locate] at h

/-! ## Assignments -/

theorem apart_nil (X : Log) : apart [] X = true := rfl

theorem evalAssign {K : Composites} {s t : Ty} {u b o m} {r : Mem → Option (Out Item)} :
    evalBinary K .Oassign s t u (some (.place b o, m, [])) r = do
      let (v, m, Y) ← rvalue K t (r m)
      let w ← Cop.sem_cast v t s m
      let (_, m, Z) ← assign K s b o w m
      guard (apart (effects Y) Z)
      return (.value w, m, Y ++ Z) := rfl

/-- The value and the effect of an assignment to a known place. -/
theorem assign_step {K : Composites} {s t : Ty} {u b o m} {r : Mem → Option (Out Item)} :
    rvalue K t (evalBinary K .Oassign t s u (some (.place b o, m, [])) r) = do
      let (v, m, X) ← converted K s t (r m)
      let (_, m, Y) ← assign K t b o v m
      guard (apart (effects X) Y)
      return (v, m, X ++ Y) := by
  rw [evalAssign, converted]
  simp only [bind]
  cases rvalue K s (r m) with
  | none => rfl
  | some x =>
      obtain ⟨v, m, X⟩ := x
      simp only [Option.bind_some]
      cases Cop.sem_cast v s t m with
      | none => rfl
      | some w =>
          simp only [pure, Option.bind_some]
          cases assign K t b o w m with
          | none => rfl
          | some y =>
              obtain ⟨_, m, Y⟩ := y
              simp only [Option.bind_some, guard]
              split <;> simp [rvalue, CSemantics.Objects.fetch, failure]

theorem TypedSource.valueAt {s e} (h : TypedSource W ρ s e) (L : Linked W Γ Γ') (t : Ty) (m : Mem) :
    CSemantics.Mode.valueAt Γ.temps Γ' t m e = s.valueAt Γ ρ t m := by
  cases h with
  | expr h => exact h.valueAt L t m
  | number h =>
      rw [CSemantics.Mode.valueAt, Source.valueAt, L.names, L.layout, ← h,
        CSemantics.Objects.number, CSemantics.Mode.eval_const]
      rfl
  | real =>
      rw [CSemantics.Mode.valueAt, Source.valueAt, L.names, L.layout, CSemantics.Objects.zeroReal,
        CSemantics.Mode.eval_const, CSemantics.Objects.eval]
      cases CSemantics.Objects.real _ _ <;> rfl
  | null =>
      rw [CSemantics.Mode.valueAt, Source.valueAt, L.names, L.layout, eval_null L]
      rfl

theorem TypedStep.value {k b s e} (h : TypedStep W ρ k s e) (L : Linked W Γ Γ')
    (hb : Γ'.find k = some b) (m : Mem) : CSemantics.Mode.value Γ.temps Γ' m e = do
      let (v, m, X) ← s.source.valueAt Γ ρ s.type m
      let (_, m, Y) ← assign (layout Γ.env) s.type b s.offset v m
      guard (apart (effects X) Y)
      return (v, m, X ++ Y) := by
  obtain @⟨p, e, u, ty, hp, ht, hy, he⟩ := h
  have hy : W.names.type (C.exp.mk (.EBinop .Oassign p e u) ty).etyp = some s.type := hy
  rw [CSemantics.Mode.value, CSemantics.Mode.eval_binop, locate_eval L hp hb]
  simp only [CSemantics.Objects.Ctx.type, L.names, ht, hy, bind, Option.bind_some,
    ← he.valueAt L, CSemantics.Mode.valueAt, ← L.layout]
  cases W.names.type e.etyp with
  | none => rfl
  | some _ => exact assign_step (u := W.names.type u)

theorem TypedSteps.perform {k b ss es} (h : TypedSteps W ρ k ss es) (L : Linked W Γ Γ')
    (hb : Γ'.find k = some b) (m : Mem) : CSemantics.Mode.perform Γ.temps Γ' es m = assignAll Γ ρ b ss m := by
  induction h generalizing m with
  | nil => rfl
  | @cons s _ _ _ h _ ih =>
      rw [CSemantics.Mode.perform, assignAll, h.value L hb]
      simp only [bind]
      cases s.source.valueAt Γ ρ s.type m with
      | none => rfl
      | some x =>
          obtain ⟨v, m, X⟩ := x
          simp only [Option.bind_some]
          cases assign _ s.type b s.offset v m with
          | none => rfl
          | some y =>
              simp only [Option.bind_some, guard, ih]
              split <;> rfl

/-- An initializer has the same effect on both sides. -/
theorem TypedInit.perform {fill t i id ty i' b} (h : TypedInit W ρ fill t i id ty i')
    (L : Linked W Γ Γ') (hb : Γ'.find id.stamp = some b) (m : Mem) : (do
      let es ← CSemantics.Objects.steps Γ'.names fill (.mk (.EVar id) ty) i'
      CSemantics.Mode.perform Γ.temps Γ' es m) = (do
      let ss ← plan ρ Γ.env fill t POfs.zero i
      assignAll Γ ρ b ss m) := by
  obtain ⟨hs, he, h⟩ := h
  rw [L.names, he, ← L.env, hs]
  exact h.perform L hb m

end LCC.Cparser.ElabProof.Objects
