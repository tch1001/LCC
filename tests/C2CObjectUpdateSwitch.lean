import LCC.Cfrontend.C2CObjectSlot

/-!
  A rehearsal of the switch of `LCC/Cfrontend/C2CObjectUpdate.lean` to logs
  with updates. Nothing imports this file and no theorem of the lane uses it.

  It copies the definitions of the logs from lane typed at ebdb9c4 (`Touch`
  with `update`, `Access.clash`, `apart`, `settle`, `Reads`, `Writes`) into a
  namespace of its own, and proves the lemmas of `C2CObjectUpdate.lean` that
  depend on how `Upd` and `Sets` are defined, for the definitions that the
  switch will use. When lane typed is merged, the proofs move into
  `C2CObjectUpdate.lean` with typed's own definitions, and this file goes.
-/

namespace LCC.Cfrontend.C2CProof.Objects.Switch
open LCC.Cfrontend.C2CProof.Objects (Slot Meets)

/-! ## The logs, as in `LCC/Cparser/ObjectSemantics.lean` and `ObjectLocal.lean` of lane typed -/

inductive Touch where
  | read | write | pending | update
  deriving DecidableEq

inductive Access where
  | bytes (touch : Touch) (block : Block) (lo hi : Int)
  | event (e : Nat)

abbrev Log := List Access

def Access.clash : Access → Access → Bool
  | .bytes k b lo hi, .bytes k' b' lo' hi' =>
      b == b' && decide (lo < hi') && decide (lo' < hi) && (k != .read || k' != .read) &&
        !(k == .update && k' == .update && lo == lo' && hi == hi')
  | .event _, .event _ => true
  | _, _ => false

def apart (X Y : Log) : Bool := X.all fun a => Y.all fun b => !a.clash b

def settle (X : Log) : Log := X.map fun
  | .bytes .pending b lo hi => .bytes .write b lo hi
  | a => a

def Reads (X : Log) (b : Block) (o : Int) : Prop :=
  ∃ lo hi, .bytes .read b lo hi ∈ X ∧ lo ≤ o ∧ o < hi

def Writes (X : Log) (b : Block) (o : Int) : Prop :=
  ∃ k lo hi, k ≠ .read ∧ .bytes k b lo hi ∈ X ∧ lo ≤ o ∧ o < hi

/-! ## The two definitions of the switch -/

/-- The log has an update of the slot as a whole. -/
def Upd (Z : Log) (r : Slot) : Prop := 0 < r.n ∧ .bytes .update r.b r.lo (r.lo + r.n) ∈ Z

/-- The bytes that a log writes otherwise. -/
def Sets (Z : Log) (b : Block) (o : Int) : Prop :=
  ∃ k lo hi, (k = .write ∨ k = .pending) ∧ .bytes k b lo hi ∈ Z ∧ lo ≤ o ∧ o < hi

variable {X Y Z : Log} {b c : Block} {o : Int} {r q : Slot}

theorem Sets.writes (h : Sets Z b o) : Writes Z b o := by
  obtain ⟨k, lo, hi, hk, ha, h₁, h₂⟩ := h
  exact ⟨k, lo, hi, by rcases hk with rfl | rfl <;> decide, ha, h₁, h₂⟩

theorem Upd.writes (h : Upd Z r) (hb : r.has b o) : Writes Z b o := by
  obtain ⟨rfl, h₁, h₂⟩ := hb
  exact ⟨.update, r.lo, r.lo + r.n, by decide, h.2, h₁, h₂⟩

/-- A byte is written by an assignment or in the update of a slot. -/
theorem writes_cases (h : Writes Z b o) : Sets Z b o ∨ ∃ r, Upd Z r ∧ r.has b o := by
  obtain ⟨k, lo, hi, hk, ha, h₁, h₂⟩ := h
  cases k with
  | read => exact absurd rfl hk
  | write => exact .inl ⟨.write, lo, hi, .inl rfl, ha, h₁, h₂⟩
  | pending => exact .inl ⟨.pending, lo, hi, .inr rfl, ha, h₁, h₂⟩
  | update =>
    have e : lo + ((hi - lo).toNat : Int) = hi := by omega
    refine .inr ⟨⟨b, lo, (hi - lo).toNat⟩, ⟨?_, ?_⟩, rfl, h₁, ?_⟩
    · show 0 < (hi - lo).toNat
      omega
    · show Access.bytes .update b lo (lo + ((hi - lo).toNat : Int)) ∈ Z
      rw [e]; exact ha
    · show o < lo + ((hi - lo).toNat : Int)
      omega

theorem Sets.nil : ¬ Sets [] b o := fun ⟨_, _, _, _, h, _⟩ => nomatch h

theorem Upd.nil : ¬ Upd [] r := fun h => nomatch h.2

theorem Sets.append : Sets (X ++ Y) b o ↔ Sets X b o ∨ Sets Y b o := by
  constructor
  · rintro ⟨k, lo, hi, hk, ha, h₁, h₂⟩
    exact (List.mem_append.mp ha).imp (fun h => ⟨k, lo, hi, hk, h, h₁, h₂⟩) fun h => ⟨k, lo, hi, hk, h, h₁, h₂⟩
  · rintro (⟨k, lo, hi, hk, ha, h₁, h₂⟩ | ⟨k, lo, hi, hk, ha, h₁, h₂⟩)
    · exact ⟨k, lo, hi, hk, List.mem_append.mpr (.inl ha), h₁, h₂⟩
    · exact ⟨k, lo, hi, hk, List.mem_append.mpr (.inr ha), h₁, h₂⟩

theorem Upd.append : Upd (X ++ Y) r ↔ Upd X r ∨ Upd Y r := by
  simp only [Upd, List.mem_append]
  exact ⟨fun ⟨hn, h⟩ => h.imp (fun k => ⟨hn, k⟩) fun k => ⟨hn, k⟩,
    fun h => h.elim (fun k => ⟨k.1, .inl k.2⟩) fun k => ⟨k.1, .inr k.2⟩⟩

theorem Sets.settle : Sets (settle X) b o ↔ Sets X b o := by
  constructor
  · rintro ⟨k, lo, hi, hk, ha, h₁, h₂⟩
    obtain ⟨a, ha', e⟩ := List.mem_map.mp ha
    rcases a with ⟨k', c, l, u⟩ | e'
    · cases k' <;> cases e
      · rcases hk with h | h <;> cases h
      · exact ⟨.write, _, _, .inl rfl, ha', h₁, h₂⟩
      · exact ⟨.pending, _, _, .inr rfl, ha', h₁, h₂⟩
      · rcases hk with h | h <;> cases h
    · cases e
  · rintro ⟨k, lo, hi, hk, ha, h₁, h₂⟩
    rcases hk with rfl | rfl
    · exact ⟨.write, lo, hi, .inl rfl, List.mem_map.mpr ⟨_, ha, rfl⟩, h₁, h₂⟩
    · exact ⟨.write, lo, hi, .inl rfl, List.mem_map.mpr ⟨_, ha, rfl⟩, h₁, h₂⟩

theorem Upd.settle : Upd (settle X) r ↔ Upd X r := by
  constructor
  · rintro ⟨hn, ha⟩
    obtain ⟨a, ha', e⟩ := List.mem_map.mp ha
    rcases a with ⟨k', c, l, u⟩ | e'
    · cases k' <;> cases e
      exact ⟨hn, ha'⟩
    · cases e
  · rintro ⟨hn, ha⟩
    exact ⟨hn, List.mem_map.mpr ⟨_, ha, rfl⟩⟩

/-- The write of an assignment before its sequence point. -/
theorem Sets.one {lo hi : Int} : Sets [.bytes .pending b lo hi] c o ↔ b = c ∧ lo ≤ o ∧ o < hi := by
  constructor
  · rintro ⟨k, l, u, _, ha, h₁, h₂⟩
    cases List.mem_singleton.mp ha
    exact ⟨rfl, h₁, h₂⟩
  · rintro ⟨rfl, h₁, h₂⟩
    exact ⟨.pending, lo, hi, .inr rfl, List.mem_singleton.mpr rfl, h₁, h₂⟩

/-- The slots that a log updates are finitely many. -/
theorem Upd.list (Z : Log) : ∃ l : List Slot, ∀ r, Upd Z r → r ∈ l :=
  ⟨Z.filterMap fun
    | .bytes .update b lo hi => some ⟨b, lo, (hi - lo).toNat⟩
    | _ => none, fun r h => by
    refine List.mem_filterMap.mpr ⟨_, h.2, ?_⟩
    rcases r with ⟨rb, rl, rn⟩
    show some (Slot.mk rb rl (rl + (rn : Int) - rl).toNat) = some (Slot.mk rb rl rn)
    rw [show (rl + (rn : Int) - rl).toNat = rn by omega]⟩

/-! ## Logs without a conflict -/

/-- Two accesses to a common byte clash, unless both read or both update
    the same range. -/
theorem clash_of {k k' : Touch} {lo hi lo' hi' : Int} (h₁ : lo ≤ o) (h₂ : o < hi) (h₃ : lo' ≤ o) (h₄ : o < hi')
    (hk : k ≠ .read ∨ k' ≠ .read) (hu : ¬ (k = .update ∧ k' = .update ∧ lo = lo' ∧ hi = hi')) :
    (Access.bytes k b lo hi).clash (.bytes k' b lo' hi') = true := by
  have e₁ : lo < hi' := by omega
  have e₂ : lo' < hi := by omega
  cases k <;> cases k' <;> simp_all [Access.clash]
  by_cases e : lo = lo'
  · exact .inr (hu e)
  · exact .inl e

theorem no_clash (h : apart X Y = true) {a a' : Access} (ha : a ∈ X) (ha' : a' ∈ Y) : a.clash a' = false := by
  have := List.all_eq_true.mp (List.all_eq_true.mp h a ha) a' ha'
  simpa using this

/-- Logs without a conflict: neither side modifies a byte that the other
    one reads or writes otherwise. -/
theorem apart_touch (h : apart X Y = true) :
    (Writes X b o → ¬ Reads Y b o ∧ ¬ Sets Y b o) ∧ (Reads X b o ∨ Sets X b o → ¬ Writes Y b o) := by
  refine ⟨fun ⟨k, lo, hi, hk, ha, h₁, h₂⟩ =>
    ⟨fun ⟨lo', hi', ha', h₃, h₄⟩ => ?_, fun ⟨k', lo', hi', hk', ha', h₃, h₄⟩ => ?_⟩, ?_⟩
  · have := no_clash h ha ha'
    rw [clash_of (k' := .read) h₁ h₂ h₃ h₄ (.inl hk) (fun e => nomatch e.2.1)] at this
    cases this
  · have := no_clash h ha ha'
    rw [clash_of h₁ h₂ h₃ h₄ (.inl hk) (fun e => by
      have e' := e.2.1
      rcases hk' with h | h <;> rw [h] at e' <;> cases e')] at this
    cases this
  · rintro (⟨lo, hi, ha, h₁, h₂⟩ | ⟨k, lo, hi, hk, ha, h₁, h₂⟩) ⟨k', lo', hi', hk', ha', h₃, h₄⟩
    · have := no_clash h ha ha'
      rw [clash_of (k := .read) h₁ h₂ h₃ h₄ (.inr hk') (fun e => nomatch e.1)] at this
      cases this
    · have := no_clash h ha ha'
      rw [clash_of h₁ h₂ h₃ h₄ (.inr hk') (fun e => by
        have e' := e.1
        rcases hk with h | h <;> rw [h] at e' <;> cases e')] at this
      cases this

/-- Slots that two logs without a conflict update are the same or disjoint. -/
theorem apart_slots (h : apart X Y = true) (hr : Upd X r) (hq : Upd Y q) (hm : Meets r q) : r = q := by
  obtain ⟨c, o, ⟨rfl, h₁, h₂⟩, e, h₃, h₄⟩ := hm
  have := no_clash h hr.2 hq.2
  by_cases hs : r.lo = q.lo ∧ r.lo + (r.n : Int) = q.lo + q.n
  · rcases r with ⟨rb, rl, rn⟩
    rcases q with ⟨qb, ql, qn⟩
    dsimp only at e hs
    obtain ⟨rfl, hn⟩ := hs
    subst e
    have : rn = qn := by omega
    subst this
    rfl
  · rw [← e, clash_of (k := .update) (k' := .update) h₁ h₂ h₃ h₄ (.inl (by decide))
      (fun k => hs ⟨k.2.2.1, k.2.2.2⟩)] at this
    cases this

/-- The condition of the typed semantics for a range that a log only
    updates, if it touches it at all. -/
def Free (X : Log) (b : Block) (lo hi : Int) : Prop := ∀ a ∈ X, a.clash (.bytes .update b lo hi) = false

/-- What `Free` gives bytewise. The converse fails for an entry with an
    empty range inside the slot, which clashes and touches no byte: see
    the example below. -/
theorem Free.only (h : Free Z r.b r.lo (r.lo + r.n)) :
    (∀ b o, r.has b o → ¬ Reads Z b o ∧ ¬ Sets Z b o) ∧ ∀ q, Upd Z q → Meets r q → q = r := by
  refine ⟨fun b o hb => ?_, fun q hq hm => ?_⟩
  · obtain ⟨rfl, h₁, h₂⟩ := hb
    refine ⟨fun ⟨lo', hi', ha, h₃, h₄⟩ => ?_, fun ⟨k, lo', hi', hk, ha, h₃, h₄⟩ => ?_⟩
    · have := h _ ha
      rw [clash_of (k := .read) (k' := .update) h₃ h₄ h₁ h₂ (.inr (by decide)) (fun e => nomatch e.1)] at this
      cases this
    · have := h _ ha
      rw [clash_of (k := k) (k' := .update) h₃ h₄ h₁ h₂ (.inr (by decide)) (fun e => by
        have e' := e.1
        rcases hk with h | h <;> rw [h] at e' <;> cases e')] at this
      cases this
  · obtain ⟨c, o, hr, hq'⟩ := hm
    have hn : 0 < r.n := by have := hr.2.1; have := hr.2.2; omega
    exact apart_slots (X := Z) (Y := [.bytes .update r.b r.lo (r.lo + r.n)])
      (List.all_eq_true.mpr fun a ha => by simp [h a ha])
      hq ⟨hn, List.mem_singleton.mpr rfl⟩ ⟨c, o, hq', hr⟩

/-- An entry with an empty range inside a slot: it reads and writes no
    byte, and `Free` fails for the slot. This is the open point of the
    progress note: the bytewise condition of the order proof does not give
    `Free` while `clash` counts such entries. -/
example (b : Block) : ¬ Free [.bytes .read b 2 2] b 0 4 ∧ ∀ o, ¬ Reads [.bytes .read b 2 2] b o := by
  refine ⟨fun h => ?_, fun o ⟨lo, hi, ha, h₁, h₂⟩ => ?_⟩
  · have := h _ (List.mem_singleton.mpr rfl)
    simp [Access.clash] at this
  · cases List.mem_singleton.mp ha
    omega

open LCC.Cfrontend.C2CProof.Objects.Switch in
#print axioms apart_touch
open LCC.Cfrontend.C2CProof.Objects.Switch in
#print axioms apart_slots
open LCC.Cfrontend.C2CProof.Objects.Switch in
#print axioms writes_cases
open LCC.Cfrontend.C2CProof.Objects.Switch in
#print axioms Free.only

end LCC.Cfrontend.C2CProof.Objects.Switch
