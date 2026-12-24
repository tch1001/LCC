import LCC.Cfrontend.C2CObjectValue

/-!
  Checks for the order proof with slots: ranges of bytes that hold an
  integer and that two operands may both update.
-/

namespace LCC.Cfrontend.C2CProof.Objects.SlotTests
open LCC.Cfrontend.C2CProof.Objects

/-- Two updates of one slot have the same effect in both orders. -/
example (r : Slot) (d e : Int) (σ : Cells) : bump r e (bump r d σ) = bump r d (bump r e σ) := by
  rw [bump_add, bump_add, Int.add_comm]

/-- An update by nothing changes nothing, also where there is no integer. -/
example (r : Slot) (σ : Cells) : bump r 0 σ = σ := bump_zero r σ

/-- An update changes only the bytes of its slot. -/
example (r : Slot) (d : Int) (σ : Cells) (b : Block) (o : Int) (h : ¬ r.has b o) :
    bump r d σ b o = σ b o := bump_out h d σ

/-- Without slots, two operands are apart exactly when neither modifies
    what the other touches and not both emit events: the former condition. -/
example {X W Y V : Foot} {T U : Trace} :
    Apart X W idle Y V idle T U ↔
      (∀ b o, W b o → ¬ Y b o) ∧ (∀ b o, V b o → ¬ X b o) ∧ (T = [] ∨ U = []) :=
  ⟨fun h => ⟨h.1, h.2.1, h.2.2.2⟩, fun h => ⟨h.1, h.2.1, fun _ _ h => h.elim, h.2.2⟩⟩

/-- Two operands that update the same slot may be apart, although both
    write its bytes. -/
example (r : Slot) : Apart no r.has (· = r) no r.has (· = r) [] [] :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h, fun _ _ h₁ h₂ _ => h₁.trans h₂.symm, .inl rfl⟩

/-- Slots of two operands that overlap without being the same slot are a conflict. -/
example {X W Y V : Foot} {R Q : Slots} {T U : Trace} {r q : Slot} (h : Apart X W R Y V Q T U)
    (hr : R r) (hq : Q q) (hm : Meets r q) : r = q := h.2.2.1 r q hr hq hm

/-- The cells after two operands in no order: outside the slots that both
    update they are the merge, and there is no other choice. -/
example {σ σ₁ σ₂ σ₃ : Cells} {W : Foot} {R : Slots} (h : Joins σ σ₁ σ₂ σ₃ W R idle) :
    σ₃ = merge W σ₁ σ₂ := h.eq

/-- In a slot that both operands update, the amounts add up. -/
example {σ σ₁ σ₂ σ₃ : Cells} {W : Foot} {R Q : Slots} {r : Slot} {d e : Int}
    (h : Joins σ σ₁ σ₂ σ₃ W R Q) (hr : R r) (hq : Q r) (h₂ : On r σ₂ (bump r e σ))
    (h₁ : On r σ₁ (bump r d σ)) (F : ∀ d', On r (bump r d σ) (bump r d' σ) → On r (bump r d σ₂) (bump r d' σ₂)) :
    On r σ₃ (bump r (e + d) σ) := by
  obtain ⟨d', hd, h₃⟩ := h.moved r hr hq
  exact (h₃.trans (F d' (h₁.symm.trans hd)).symm).trans (by rw [← bump_add]; exact h₂.shift d)

end LCC.Cfrontend.C2CProof.Objects.SlotTests

open LCC.Cfrontend.C2CProof.Objects in
#print axioms bump_add
open LCC.Cfrontend.C2CProof.Objects in
#print axioms Joins.left
open LCC.Cfrontend.C2CProof.Objects in
#print axioms Joins.right
open LCC.Cfrontend.C2CProof.Objects in
#print axioms Joins.unseq
open LCC.Cfrontend.C2CProof.Objects in
#print axioms Carried.both
open LCC.Cfrontend.C2CProof.Objects in
#print axioms Den.cong
open LCC.Cfrontend.C2CProof.Objects in
#print axioms Den.context
open LCC.Cfrontend.C2CProof.Objects in
#print axioms Den.runs
open LCC.Cfrontend.C2CProof.Objects in
#print axioms Reach.both
open LCC.Cfrontend.C2CProof.Objects in
#print axioms tr_fine
open LCC.Cfrontend.C2CProof.Objects in
#print axioms expr_runs
