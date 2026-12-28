import LCC.Cfrontend.C2CObjectValue
import LCC.Cfrontend.C2CObjectRerun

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

/-- A memory with the integer of a slot moved shows the moved cells, and
    two moves are one. -/
example (r : Slot) (d e : Int) (m : Mem) : view (shift r e (shift r d m)) = view (shift r (d + e) m) := by
  rw [view_shift, view_shift, view_shift, bump_add]

/-- Moving an integer changes no permission and creates no block. -/
example (r : Slot) (d : Int) (m : Mem) :
    (shift r d m).mem_access = m.mem_access ∧ (shift r d m).nextblock = m.nextblock :=
  ⟨shift_access r d m, shift_next r d m⟩

/-- A slot that a log only updates is not in the footprint of the bytes
    read or set, and is among the bytes modified. -/
example (m m₁ : Mem) (Z : Cparser.CSemantics.Objects.Log) (r : Slot) (h : Ups m Z r) (b : Block) (o : Int)
    (hb : r.has b o) : Wr m m₁ Z b o := Ups.cov b o ⟨r, h, hb⟩

/-- Two logs without a conflict update the same slots or disjoint ones. -/
example (X Y : Cparser.CSemantics.Objects.Log) (h : Cparser.CSemantics.Objects.apart X Y = true) (r q : Slot)
    (hr : Upd X r) (hq : Upd Y q) (hm : Meets r q) : r = q := apart_slots h hr hq hm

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
open LCC.Cfrontend.C2CProof.Objects in
#print axioms Carried.exists
open LCC.Cfrontend.C2CProof.Objects in
#print axioms Carried.rebase
open LCC.Cfrontend.C2CProof.Objects in
#print axioms Carried.merged
open LCC.Cfrontend.C2CProof.Objects in
#print axioms cover_at
open LCC.Cfrontend.C2CProof.Objects in
#print axioms cover_keep
open LCC.Cfrontend.C2CProof.Objects in
#print axioms view_shift
open LCC.Cfrontend.C2CProof.Objects in
#print axioms unseen_of
open LCC.Cfrontend.C2CProof.Objects in
#print axioms call_shifts
open LCC.Cfrontend.C2CProof.Objects in
#print axioms call_bumped
open LCC.Cfrontend.C2CProof.Objects in
#print axioms Realizes.cong
open LCC.Cfrontend.C2CProof.Objects in
#print axioms site_local
open LCC.Cfrontend.C2CProof.Objects in
#print axioms site_serves
open LCC.Cfrontend.C2CProof.Objects in
#print axioms site_arena

/-! The call from a memory with other integers (`C2CObjectRerun`). -/

open LCC.Cfrontend.C2CProof.Objects in
/-- Two slots that share no byte, each moved by its amount. -/
example (r q : Slot) (amt : Slot → Int) (m : LCC.Mem) (hne : r ≠ q) (hm : ¬ Meets r q) :
    On r (view (shiftAll amt [r, q] m)) (bump r (amt r) (view m)) :=
  shiftAll_on [r, q] m (List.mem_cons_self ..) (by simp [hne]) fun x hx hrx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · rfl
    · cases List.mem_singleton.mp hx; exact absurd hrx hm

open LCC.Cfrontend.C2CProof.Objects in
#print axioms shiftAll_on
open LCC.Cfrontend.C2CProof.Objects in
#print axioms shiftAll_out
open LCC.Cfrontend.C2CProof.Objects in
#print axioms On.of_bytes
open LCC.Cfrontend.C2CProof.Objects in
#print axioms On.of_ints
open LCC.Cfrontend.C2CProof.Objects in
#print axioms call_rerun
open LCC.Cfrontend.C2CProof.Objects in
#print axioms call_reruns
open LCC.Cfrontend.C2CProof.Objects in
#print axioms Reruns.of_bytes
open LCC.Cfrontend.C2CProof.Objects in
#print axioms call_bytes
open LCC.Cfrontend.C2CProof.Objects in
#print axioms Shifts.of_bytes
