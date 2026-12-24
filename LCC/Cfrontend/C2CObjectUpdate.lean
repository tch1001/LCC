/-
  Updates in the logs of the typed semantics. An update adds a number to
  the integer in a range of bytes: the log of `n++;` as a statement. The
  order proof reads the logs through this file only: `Upd` and `Sets` do
  not unfold elsewhere.

  The logs of the typed semantics on this branch have no update entries, so
  `Upd` is empty here and every fact about it holds for a trivial reason.
-/
import LCC.Cfrontend.C2CObjectSlot
import LCC.Cparser.ObjectLocal

namespace LCC.Cfrontend.C2CProof.Objects
open Cparser
open Cparser.CSemantics.Objects hiding Local
export Cparser.CSemantics.Objects (Writes Reads)

variable {X Y Z : Log} {b c : Block} {o : Int} {r q : Slot}

/-- The log has an update of the slot as a whole. -/
@[irreducible] def Upd (_Z : Log) (_r : Slot) : Prop := False

/-- The bytes that a log writes otherwise. -/
@[irreducible] def Sets (Z : Log) (b : Block) (o : Int) : Prop := Writes Z b o

theorem Sets.writes (h : Sets Z b o) : Writes Z b o := by unfold Sets at h; exact h

theorem Upd.writes (h : Upd Z r) (_hb : r.has b o) : Writes Z b o := by unfold Upd at h; exact h.elim

/-- A byte is written by an assignment or in the update of a slot. -/
theorem writes_cases (h : Writes Z b o) : Sets Z b o ∨ ∃ r, Upd Z r ∧ r.has b o := by
  unfold Sets; exact .inl h

/-- Holds on this branch only: the logs have no updates yet. The two facts
    about calls in `C2CObjectMove` (`call_shifts`, `call_bumped`) rest on it. -/
theorem Upd.never : ¬ Upd Z r := by unfold Upd; exact id

theorem Sets.nil : ¬ Sets [] b o := by unfold Sets; exact Writes.nil

theorem Upd.nil : ¬ Upd [] r := by unfold Upd; exact id

theorem Sets.append : Sets (X ++ Y) b o ↔ Sets X b o ∨ Sets Y b o := by unfold Sets; exact Writes.append

theorem Upd.append : Upd (X ++ Y) r ↔ Upd X r ∨ Upd Y r := by
  unfold Upd; exact ⟨fun h => h.elim, fun h => h.elim id id⟩

theorem Sets.settle : Sets (settle X) b o ↔ Sets X b o := by unfold Sets; exact Writes.settle

theorem Upd.settle : Upd (settle X) r ↔ Upd X r := by unfold Upd; exact Iff.rfl

theorem Sets.span {p : Ptrofs} {n : Int} :
    Sets (span .pending b p n) c o ↔ b = c ∧ POfs.unsigned p ≤ o ∧ o < POfs.unsigned p + n := by
  unfold Sets; exact Writes.span

/-- The slots that a log updates are finitely many. -/
theorem Upd.list (Z : Log) : ∃ l : List Slot, ∀ r, Upd Z r → r ∈ l :=
  ⟨[], fun r h => by unfold Upd at h; exact h.elim⟩

/-- Logs without a conflict: neither side modifies a byte that the other
    one reads or writes otherwise. -/
theorem apart_touch (h : apart X Y) :
    (Writes X b o → ¬ Reads Y b o ∧ ¬ Sets Y b o) ∧ (Reads X b o ∨ Sets X b o → ¬ Writes Y b o) := by
  unfold Sets
  exact ⟨(apart_bytes h).1, fun k => k.elim (apart_bytes h).2 fun k hw => ((apart_bytes h).1 k).2 hw⟩

/-- Slots that two logs without a conflict update are the same or disjoint. -/
theorem apart_slots (_h : apart X Y) (hr : Upd X r) (_hq : Upd Y q) (_hm : Meets r q) : r = q := by
  unfold Upd at hr; exact hr.elim

/-- A slot that the log only updates, if it touches it at all. -/
def Only (Z : Log) (r : Slot) : Prop :=
  (∀ b o, r.has b o → ¬ Reads Z b o ∧ ¬ Sets Z b o) ∧ ∀ q, Upd Z q → Meets r q → q = r

theorem Only.append : Only (X ++ Y) r ↔ Only X r ∧ Only Y r := by
  simp only [Only, Reads.append, Sets.append, Upd.append]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨⟨fun b o hb => ⟨fun k => (h₁ b o hb).1 (.inl k), fun k => (h₁ b o hb).2 (.inl k)⟩,
        fun q hq => h₂ q (.inl hq)⟩,
      fun b o hb => ⟨fun k => (h₁ b o hb).1 (.inr k), fun k => (h₁ b o hb).2 (.inr k)⟩,
      fun q hq => h₂ q (.inr hq)⟩
  · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    exact ⟨fun b o hb => ⟨fun k => k.elim (h₁ b o hb).1 (h₃ b o hb).1, fun k => k.elim (h₁ b o hb).2 (h₃ b o hb).2⟩,
      fun q hq => hq.elim (h₂ q) (h₄ q)⟩

theorem Only.mono (h : Only Y r) (hr : ∀ b o, Reads X b o → Reads Y b o) (hs : ∀ b o, Sets X b o → Sets Y b o)
    (hu : ∀ q, Upd X q → Upd Y q) : Only X r :=
  ⟨fun b o hb => ⟨fun k => (h.1 b o hb).1 (hr b o k), fun k => (h.1 b o hb).2 (hs b o k)⟩,
    fun q hq => h.2 q (hu q hq)⟩

/-- A slot that the log does not update is not written. -/
theorem Only.still (h : Only Z r) (hn : ¬ Upd Z r) (hb : r.has b o) : ¬ Writes Z b o := fun hw =>
  (writes_cases hw).elim (h.1 b o hb).2 fun ⟨q, hq, hx⟩ => hn (h.2 q hq ⟨b, o, hb, hx⟩ ▸ hq)

/-- The slot of one log, for another log that has no conflict with it. -/
theorem apart_only (h : apart X Y) (hq : Upd Y r) : Only X r :=
  ⟨fun b o hb => ⟨fun k => (apart_touch h).2 (.inl k) (hq.writes hb), fun k => (apart_touch h).2 (.inr k) (hq.writes hb)⟩,
    fun q hx hm => apart_slots h hx hq hm.symm⟩

end LCC.Cfrontend.C2CProof.Objects
