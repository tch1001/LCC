/- Where the instructions and labels of lowered code are. -/
import LCC.AArch64.Machine.LoadStore
import LCC.AArch64.Machine.RoundTrip

namespace LCC.AArch64.Machine
open Asm

/-! ## Positions in the code -/

theorem find_split {n : Int} {c : Code} {i : Instruction} (h : find_instr n c = some i) :
    ∃ pre suf, c = pre ++ i :: suf ∧ n = pre.length ∧ c.take n.toNat = pre ∧ c.drop n.toNat = i :: suf ∧
      c.take (n.toNat + 1) = pre ++ [i] ∧ c.drop (n.toNat + 1) = suf := by
  induction c generalizing n with
  | nil => simp [find_instr, list_nth_z] at h
  | cons j c ih =>
    simp only [find_instr, list_nth_z] at h
    split at h
    · cases h
      subst n
      exact ⟨[], c, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨pre, suf, rfl, hn, h₁, h₂, h₃, h₄⟩ := ih h
      have e : n.toNat = (n - 1).toNat + 1 := by omega
      refine ⟨j :: pre, suf, rfl, by simp only [List.length_cons]; omega, ?_, ?_, ?_, ?_⟩ <;> rw [e]
      · rw [List.take_succ_cons, h₁]
      · rw [List.drop_succ_cons, h₂]
      · rw [List.take_succ_cons, h₃]; rfl
      · rw [List.drop_succ_cons, h₄]

theorem label_split {lbl : Label} {c : Code} {pos p : Int} {k : Nat} (h : label_pos lbl pos c = some p)
    (hk : labelOffset lbl c = some k) :
    ∃ pre suf, c = pre ++ .Plabel lbl :: suf ∧ p = pos + pre.length + 1 ∧ k = Expand.bytes pre := by
  induction c generalizing pos k with
  | nil => simp [label_pos] at h
  | cons i c ih =>
    simp only [label_pos, labelOffset] at h hk
    split at h
    · rename_i hl
      rw [if_pos hl] at hk
      cases h
      cases hk
      rw [is_label_correct] at hl
      subst hl
      exact ⟨[], c, rfl, by simp, rfl⟩
    · rename_i hl
      rw [if_neg hl] at hk
      obtain ⟨k', hk', rfl⟩ := Option.map_eq_some_iff.mp hk
      obtain ⟨pre, suf, rfl, hp, rfl⟩ := ih h hk'
      exact ⟨i :: pre, suf, rfl, by simp only [List.length_cons]; omega, rfl⟩

theorem position_bytes {c : Code} {k n : Nat} (h : Expanded.position c k = some n) :
    n ≤ c.length ∧ Expand.bytes (c.take n) = k := by
  induction c generalizing k n with
  | nil =>
    cases k with
    | zero => cases h; exact ⟨Nat.le_refl _, rfl⟩
    | succ k => contradiction
  | cons i c ih =>
    cases k with
    | zero => cases h; exact ⟨Nat.zero_le _, rfl⟩
    | succ k =>
      rw [Expanded.position_cons _ _ (by omega)] at h
      split at h
      · contradiction
      · obtain ⟨n', hn, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨le, e⟩ := ih hn
        refine ⟨by simp only [List.length_cons]; omega, ?_⟩
        rw [List.take_succ_cons, Expand.bytes, e]
        omega

/-! ## Words in memory -/

/-- The words of `l` are stored from address `pc` on. -/
def Holds (mem : Memory) (pc : Address) (l : List Inst) : Prop :=
  ∀ k x, l[k]? = some x → BitVec.ofNat 32 (readBytes mem (pc + BitVec.ofNat 64 (4 * k)) 4) = x.encode

theorem Holds.left {mem : Memory} {pc : Address} {a b : List Inst} (h : Holds mem pc (a ++ b)) : Holds mem pc a :=
  fun k x hx => h k x (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx).1]; exact hx)

theorem Holds.right {mem : Memory} {pc : Address} {a b : List Inst} (h : Holds mem pc (a ++ b)) :
    Holds mem (pc + BitVec.ofNat 64 (4 * a.length)) b := by
  intro k x hx
  have := h (a.length + k) x (by rw [List.getElem?_append_right (by omega)]; simpa using hx)
  rwa [Nat.mul_add, BitVec.ofNat_add, ← BitVec.add_assoc] at this

theorem lowerCode_split {e : Env} {pc : Address} {pre suf : Code} {i : Instruction} {out : List Inst} {mem : Memory}
    (h : lowerCode e pc (pre ++ i :: suf) = some out) (hm : Holds mem pc out) :
    ∃ l, lower e (pc + BitVec.ofNat 64 (Expand.bytes pre)) i = some l ∧ 4 * l.length = Expand.byteSize i ∧
      Holds mem (pc + BitVec.ofNat 64 (Expand.bytes pre)) l := by
  have step : ∀ {pc i c out}, lowerCode e pc (i :: c) = some out → ∃ l out', lower e pc i = some l ∧
      4 * l.length = Expand.byteSize i ∧ lowerCode e (pc + BitVec.ofNat 64 (Expand.byteSize i)) c = some out' ∧ out = l ++ out' := by
    intro pc i c out h
    simp only [lowerCode] at h
    split at h
    · split at h
      · obtain ⟨out', h', rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨_, out', by assumption, by assumption, h', rfl⟩
      · contradiction
    · contradiction
  induction pre generalizing pc out with
  | nil =>
    obtain ⟨l, out', h₁, h₂, -, rfl⟩ := step h
    simp only [Expand.bytes, BitVec.add_zero]
    exact ⟨l, h₁, h₂, hm.left⟩
  | cons j pre ih =>
    obtain ⟨l, out', h₁, h₂, h₃, rfl⟩ := step h
    have := hm.right
    rw [h₂] at this
    obtain ⟨l', h₁', h₂', h₃'⟩ := ih h₃ this
    simp only [Expand.bytes, BitVec.ofNat_add, ← BitVec.add_assoc]
    exact ⟨l', h₁', h₂', h₃'⟩

theorem lowerCode_length {e : Env} {pc : Address} {c : Code} {out : List Inst} (h : lowerCode e pc c = some out) :
    4 * out.length = Expand.bytes c := by
  induction c generalizing pc out with
  | nil => cases h; rfl
  | cons i c ih =>
    simp only [lowerCode] at h
    split at h
    · split at h
      · obtain ⟨out', h', rfl⟩ := Option.map_eq_some_iff.mp h
        have := ih h'
        simp only [List.length_append, Expand.bytes]
        omega
      · contradiction
    · contradiction

theorem Holds.fetch {mem : Memory} {pc : Address} {l : List Inst} (h : Holds mem pc l) {s : MState} {k : Nat} {i : Inst}
    (hm : s.mem = mem) (hpc : s.pc = pc + BitVec.ofNat 64 (4 * k)) (hi : l[k]? = some i) (al : s.pc.toNat % 4 = 0) :
    advance s = exec i s := by
  have : Machine.fetch s = i.encode := by
    rw [Machine.fetch, hm, hpc]
    exact h k i hi
  simp only [advance, al, if_true, this, decode_encode, Option.bind_some]

/-! ## The carry flag -/

/-- The carry flag is read before it is set, going forward from here. -/
def needsCarry : Code → Bool
  | [] => false
  | i :: c => (conditionOf i).any readsCarry || (!setsFlags i && needsCarry c)

/-- Points where nothing is known about the carry flag. -/
def losesCarry (i : Instruction) : Bool := testsBits i || Expanded.isCall i || match i with
  | .Plabel _ => true
  | _ => false

def carryOk : Code → Bool
  | [] => true
  | i :: c => (!losesCarry i || !needsCarry c) && carryOk c

theorem carryOk_at {pre suf : Code} {i : Instruction} (h : carryOk (pre ++ i :: suf) = true) (hi : losesCarry i = true) :
    needsCarry suf = false := by
  induction pre with
  | nil =>
    simp only [List.nil_append, carryOk, hi, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact h.1
  | cons j pre ih =>
    simp only [List.cons_append, carryOk, Bool.and_eq_true] at h
    exact ih h.2

end LCC.AArch64.Machine
