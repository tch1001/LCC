/-
  Copying memory on the machine.

  The copying sequences of `__builtin_memcpy_aligned` read and write through
  X16, X17 and X30 in chunks of at most sixteen bytes. The memory semantics of
  CompCert cannot follow them, because a chunk may contain parts of several
  pointers. Bytes of machine memory are copied exactly.
-/
import LCC.AArch64.Machine.Jumps
import LCC.AArch64.Machine.Transfer

namespace LCC.AArch64.Machine
open Asm

variable {mem : Memory} {src dst a : Address} {n k i j : Nat} {w : BitVec 64} {s s' s₀ : MState}

/-- Memory after the first `n` bytes at `src` have been copied to `dst`. -/
def copied (mem : Memory) (src dst : Address) (n : Nat) : Memory := fun x =>
  if (x - dst).toNat < n then mem (src + (x - dst)) else mem x

/-- Two ranges of `n` bytes are the same or have no byte in common. -/
def Apart (src dst : Address) (n : Nat) : Prop :=
  src = dst ∨ ∀ i < n, ∀ j < n, src + BitVec.ofNat 64 i ≠ dst + BitVec.ofNat 64 j

theorem copied_zero : copied mem src dst 0 = mem := by
  funext x; simp [copied]

theorem copied_source (h : Apart src dst n) (small : n < 2 ^ 64) (hk : k ≤ i) (hi : i < n) :
    copied mem src dst k (src + BitVec.ofNat 64 i) = mem (src + BitVec.ofNat 64 i) := by
  unfold copied
  split
  · rename_i lt
    rcases h with rfl | h
    · exfalso
      rw [show src + BitVec.ofNat 64 i - src = BitVec.ofNat 64 i by bv_omega, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)] at lt
      omega
    · refine absurd ?_ (h i hi _ (Nat.lt_of_lt_of_le lt (by omega)))
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      bv_omega
  · rfl

theorem read_copied (h : Apart src dst n) (small : n < 2 ^ 64) (hk : k ≤ i) (hi : i + j ≤ n) :
    readBytes (copied mem src dst k) (src + BitVec.ofNat 64 i) j = readBytes mem (src + BitVec.ofNat 64 i) j := by
  apply readBytes_congr
  intro l hl
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact copied_source h small (by omega) (by omega)

theorem byte_read (mem : Memory) (a : Address) (hj : j ≤ 8) (hi : i < j) :
    byte i (BitVec.ofNat 64 (readBytes mem a j)) = mem (a + BitVec.ofNat 64 i) := by
  apply BitVec.eq_of_getLsbD_eq
  intro l hl
  rw [byte_getLsbD, BitVec.getLsbD_ofNat, readBytes_testBit]
  rw [show (8 * i + l) / 8 = i by omega, show (8 * i + l) % 8 = l by omega]
  simp only [hl, decide_true, Bool.true_and, show 8 * i + l < 64 by omega, show 8 * i + l < 8 * j by omega]

/-- Writing the next `j` bytes. -/
theorem write_copied (small : n < 2 ^ 64) (hj : j ≤ 8) (hk : k + j ≤ n)
    (hw : ∀ i < j, byte i w = mem (src + BitVec.ofNat 64 (k + i))) :
    writeBytes (copied mem src dst k) (dst + BitVec.ofNat 64 k) j w = copied mem src dst (k + j) := by
  funext x
  by_cases h : k ≤ (x - dst).toNat ∧ (x - dst).toNat < k + j
  · obtain ⟨i, hi⟩ : ∃ i, (x - dst).toNat = k + i := ⟨(x - dst).toNat - k, by omega⟩
    have hx : x - dst = BitVec.ofNat 64 (k + i) := by
      rw [← hi, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hx' : x = dst + BitVec.ofNat 64 k + BitVec.ofNat 64 i := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← hx]; bv_omega
    rw [copied, if_pos h.2, hx, ← hw i (by omega)]
    conv => lhs; rw [hx']
    exact writeBytes_get _ _ _ _ _ (by omega) hj
  · rw [writeBytes_other]
    · unfold copied
      by_cases h' : (x - dst).toNat < k
      · rw [if_pos h', if_pos (by omega)]
      · rw [if_neg h', if_neg (by omega)]
    · intro i hi e
      apply h
      have : (x - dst).toNat = k + i := by
        rw [e, BitVec.add_assoc, ← BitVec.ofNat_add, show dst + BitVec.ofNat 64 (k + i) - dst = BitVec.ofNat 64 (k + i) by bv_omega,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega

/-- Only destination bytes change. -/
theorem copied_other {x : Address} (h : ∀ i < n, x ≠ dst + BitVec.ofNat 64 i) : copied mem src dst n x = mem x := by
  refine if_neg fun lt => h _ lt ?_
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  bv_omega

theorem copied_get (small : n < 2 ^ 64) (hi : i < n) :
    copied mem src dst n (dst + BitVec.ofNat 64 i) = mem (src + BitVec.ofNat 64 i) := by
  have : dst + BitVec.ofNat 64 i - dst = BitVec.ofNat 64 i := by bv_omega
  rw [copied, this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), if_pos hi]

/-- A state in the middle of a copy: only the registers `T` and the bytes
    copied so far have changed. -/
structure Copying (T : List Reg) (s₀ s : MState) (src dst : Address) (k : Nat) : Prop where
  mem : s.mem = copied s₀.mem src dst k
  x : ∀ r, r ∉ T → s.x r = s₀.x r
  sp : s.sp = s₀.sp
  d : s.d = s₀.d
  flags : s.flags = s₀.flags

/-! ## Single transfers -/

/-- What an access of one of the copying sequences does at address `a`. -/
theorem offset_exec {e : Env} {c : Access} {b : Iregsp} {o : BitVec 64} {t : Reg} {x : Inst}
    (h : lowerAccess e c t (.ADimm b o) = some x) (al : b = .XSP → s.sp.toNat % 16 = 0) :
    exec x s = some (access c (s.rsp (sr b) + o) t s).next ∧ touches x s = [c.touch (s.rsp (sr b) + o)] := by
  have ok := baseOk_of b al
  simp only [lowerAccess, offsetAccess] at h
  split at h
  · rename_i eq
    cases h
    simp only [exec, touches, ok, if_true, eq, and_self]
  · split at h
    · rename_i eq
      cases h
      simp only [exec, touches, ok, writebackOk, beq_self_eq_true, Bool.true_or, Bool.and_self, if_true, indexed, eq, and_self]
    · contradiction

theorem post_exec {e : Env} {c : Access} {b r : Ireg} {o : BitVec 64} {x : Inst} (ne : b ≠ r)
    (h : lowerAccess e c (xr r) (.ADpostincr (.RR1 b) o) = some x) :
    exec x s = some ((access c (s.x (xr b)) (xr r) s).setR (xr b) (s.x (xr b) + o)).next ∧
      touches x s = [c.touch (s.x (xr b))] := by
  simp only [lowerAccess, writebackAccess] at h
  split at h
  · rename_i eq
    cases h
    have : xr b ≠ xr r := fun h => ne (xr_inj h)
    have nz : xr b ≠ 31#5 := xr_ne b
    simp [exec, touches, baseOk, sr, nz, writebackOk, this, indexed, eq]
  · contradiction

theorem pair_offset {load : Bool} {b : Iregsp} {o : BitVec 64} {t₁ t₂ : Reg} {x : Inst} (ne : t₁ ≠ t₂)
    (h : lowerPair load t₁ t₂ (.ADimm b o) = some x) (al : b = .XSP → s.sp.toNat % 16 = 0) :
    exec x s = some (if load then
        (s.setR t₁ (BitVec.ofNat 64 (readBytes s.mem (s.rsp (sr b) + o) 8))).setR t₂
          (BitVec.ofNat 64 (readBytes s.mem (s.rsp (sr b) + o + 8) 8))
      else { s with mem := writeBytes (writeBytes s.mem (s.rsp (sr b) + o) 8 (s.r t₁)) (s.rsp (sr b) + o + 8) 8 (s.r t₂) }).next ∧
      touches x s = [⟨!load, s.rsp (sr b) + o, 8⟩, ⟨!load, s.rsp (sr b) + o + 8, 8⟩] := by
  have ok := baseOk_of b al
  simp only [lowerPair, pairAccess] at h
  split at h
  · rename_i eq
    cases h
    simp [exec, touches, ok, writebackOk, ne, indexed, eq]
  · contradiction

theorem pair_post {load : Bool} {b r₁ r₂ : Ireg} {o : BitVec 64} {x : Inst} (ne : r₁ ≠ r₂) (ne₁ : b ≠ r₁) (ne₂ : b ≠ r₂)
    (h : lowerPair load (xr r₁) (xr r₂) (.ADpostincr (.RR1 b) o) = some x) :
    exec x s = some ((if load then
        (s.setR (xr r₁) (BitVec.ofNat 64 (readBytes s.mem (s.x (xr b)) 8))).setR (xr r₂)
          (BitVec.ofNat 64 (readBytes s.mem (s.x (xr b) + 8) 8))
      else { s with mem := writeBytes (writeBytes s.mem (s.x (xr b)) 8 (s.r (xr r₁))) (s.x (xr b) + 8) 8 (s.r (xr r₂)) }).setR
        (xr b) (s.x (xr b) + o)).next ∧
      touches x s = [⟨!load, s.x (xr b), 8⟩, ⟨!load, s.x (xr b) + 8, 8⟩] := by
  simp only [lowerPair, pairAccess] at h
  split at h
  · rename_i eq
    cases h
    have h₁ : xr b ≠ xr r₁ := fun h => ne₁ (xr_inj h)
    have h₂ : xr b ≠ xr r₂ := fun h => ne₂ (xr_inj h)
    have h₃ : xr r₁ ≠ xr r₂ := fun h => ne (xr_inj h)
    have nz : xr b ≠ 31#5 := xr_ne b
    simp [exec, touches, baseOk, sr, nz, writebackOk, h₁, h₂, h₃, indexed, eq]
  · contradiction

end LCC.AArch64.Machine
