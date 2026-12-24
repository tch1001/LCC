/- More operations on values and their machine counterparts. -/
import LCC.AArch64.Machine.State

namespace LCC.AArch64.Machine
open Asm

variable {A : Place} {v v₁ v₂ v₃ : Val} {w w₁ w₂ w₃ : BitVec 64}

/-! ## Shifts by registers -/

theorem count_long (n : Int32) (w : BitVec 64) (hw : w.setWidth 32 = n) (h : I32.ltu n I64.iwordsize' = true) :
    w.toNat % 64 = n.toNat ∧ n.toNat < 64 := by
  have lt : n.toNat < 64 := by
    simp only [I32.ltu, BitVec.ult_eq_decide, decide_eq_true_eq] at h
    exact h
  refine ⟨?_, lt⟩
  have := congrArg BitVec.toNat hw
  rw [BitVec.toNat_setWidth] at this
  omega

theorem count_int (n : Int32) (w : BitVec 64) (hw : w.setWidth 32 = n) (h : I32.ltu n I32.iwordsize = true) :
    (w.setWidth 32).toNat % 32 = n.toNat ∧ n.toNat < 32 := by
  have lt : n.toNat < 32 := by
    simp only [I32.ltu, BitVec.ult_eq_decide, decide_eq_true_eq] at h
    exact h
  rw [hw]
  exact ⟨Nat.mod_eq_of_lt lt, lt⟩

theorem Rep.lslv (h₁ : Rep A v₁ w₁) (h₂ : Rep A v₂ w₂) : Rep A (Val.shll v₁ v₂) (sized true (alu2 .lslv) w₁ w₂) := by
  values
  simp only [Val.shll]
  split <;> try trivial
  rename_i h
  obtain ⟨e, lt⟩ := count_long _ _ h₂ h
  rw [show w₁ = _ from h₁]
  simp only [Rep, sized, alu2, if_true, e, I64.shl', I64.shl, BitVec.shiftLeft_eq', small_count _ lt]

theorem Rep.lsrv (h₁ : Rep A v₁ w₁) (h₂ : Rep A v₂ w₂) : Rep A (Val.shrlu v₁ v₂) (sized true (alu2 .lsrv) w₁ w₂) := by
  values
  simp only [Val.shrlu]
  split <;> try trivial
  rename_i h
  obtain ⟨e, lt⟩ := count_long _ _ h₂ h
  rw [show w₁ = _ from h₁]
  simp only [Rep, sized, alu2, if_true, e, I64.shru', I64.shru, BitVec.ushiftRight_eq', small_count _ lt]

theorem Rep.asrv (h₁ : Rep A v₁ w₁) (h₂ : Rep A v₂ w₂) : Rep A (Val.shrl v₁ v₂) (sized true (alu2 .asrv) w₁ w₂) := by
  values
  simp only [Val.shrl]
  split <;> try trivial
  rename_i h
  obtain ⟨e, lt⟩ := count_long _ _ h₂ h
  rw [show w₁ = _ from h₁]
  simp only [Rep, sized, alu2, if_true, e, I64.shr', I64.shr, BitVec.sshiftRight_eq', small_count _ lt]

theorem rotateRight_mod {n : Nat} (x : BitVec n) (k : Nat) : x.rotateRight (k % n) = x.rotateRight k := by
  simp only [BitVec.rotateRight, Nat.mod_mod]

theorem Rep.rorv (h₁ : Rep A v₁ w₁) (h₂ : Rep A v₂ w₂) : Rep A (Val.rorl v₁ v₂) (sized true (alu2 .rorv) w₁ w₂) := by
  values
  simp only [Val.rorl]
  rename_i n
  rw [show w₁ = _ from h₁]
  simp only [Rep, sized, alu2, if_true, I64.ror]
  have : (I64.repr (I32.unsigned n)).toNat = n.toNat := by
    have := n.isLt
    simp only [I64.repr, I32.unsigned, BitVec.toNat_ofInt]
    omega
  have e := congrArg BitVec.toNat (show w₂.setWidth 32 = n from h₂)
  rw [BitVec.toNat_setWidth] at e
  rw [this, ← rotateRight_mod _ n.toNat, show n.toNat % 64 = w₂.toNat % 64 by omega]

theorem Rep.lslv_int (h₁ : Low v₁ w₁) (h₂ : Low v₂ w₂) : Rep A (Val.shl v₁ v₂) (sized false (alu2 .lslv) w₁ w₂) := by
  values
  simp only [Val.shl]
  split <;> try trivial
  rename_i h
  obtain ⟨e, lt⟩ := count_int _ _ (h₂ _ rfl) h
  simp only [Rep, sized, alu2, Bool.false_eq_true, if_false, low_low, e, I32.shl, BitVec.shiftLeft_eq', h₁ _ rfl]

theorem Rep.lsrv_int (h₁ : Low v₁ w₁) (h₂ : Low v₂ w₂) : Rep A (Val.shru v₁ v₂) (sized false (alu2 .lsrv) w₁ w₂) := by
  values
  simp only [Val.shru]
  split <;> try trivial
  rename_i h
  obtain ⟨e, lt⟩ := count_int _ _ (h₂ _ rfl) h
  simp only [Rep, sized, alu2, Bool.false_eq_true, if_false, low_low, e, I32.shru, BitVec.ushiftRight_eq', h₁ _ rfl]

theorem Rep.asrv_int (h₁ : Low v₁ w₁) (h₂ : Low v₂ w₂) : Rep A (Val.shr v₁ v₂) (sized false (alu2 .asrv) w₁ w₂) := by
  values
  simp only [Val.shr]
  split <;> try trivial
  rename_i h
  obtain ⟨e, lt⟩ := count_int _ _ (h₂ _ rfl) h
  simp only [Rep, sized, alu2, Bool.false_eq_true, if_false, low_low, e, I32.shr, BitVec.sshiftRight_eq', h₁ _ rfl]

theorem Rep.rorv_int (h₁ : Low v₁ w₁) (h₂ : Low v₂ w₂) : Rep A (Val.ror v₁ v₂) (sized false (alu2 .rorv) w₁ w₂) := by
  values
  simp only [Rep, Val.ror, sized, alu2, Bool.false_eq_true, if_false, low_low, I32.ror, h₁ _ rfl, h₂ _ rfl, rotateRight_mod]

/-! ## Division and multiplication -/

theorem Rep.sdiv (h₁ : Rep A v₁ w₁) (h₂ : Rep A v₂ w₂) :
    Rep A (Val.maketotal (Val.divls v₁ v₂)) (sized true (alu2 .sdiv) w₁ w₂) := by
  values
  simp only [Val.divls]
  split
  · trivial
  · rw [show w₁ = _ from h₁, show w₂ = _ from h₂]; rfl

theorem Rep.udiv (h₁ : Rep A v₁ w₁) (h₂ : Rep A v₂ w₂) :
    Rep A (Val.maketotal (Val.divlu v₁ v₂)) (sized true (alu2 .udiv) w₁ w₂) := by
  values
  simp only [Val.divlu]
  split
  · trivial
  · rw [show w₁ = _ from h₁, show w₂ = _ from h₂]; rfl

theorem Rep.sdiv_int (h₁ : Low v₁ w₁) (h₂ : Low v₂ w₂) :
    Rep A (Val.maketotal (Val.divs v₁ v₂)) (sized false (alu2 .sdiv) w₁ w₂) := by
  values
  simp only [Val.divs]
  split
  · trivial
  · simp only [Val.maketotal, Rep, sized, alu2, Bool.false_eq_true, if_false, low_low, h₁ _ rfl, h₂ _ rfl]; rfl

theorem Rep.udiv_int (h₁ : Low v₁ w₁) (h₂ : Low v₂ w₂) :
    Rep A (Val.maketotal (Val.divu v₁ v₂)) (sized false (alu2 .udiv) w₁ w₂) := by
  values
  simp only [Val.divu]
  split
  · trivial
  · simp only [Val.maketotal, Rep, sized, alu2, Bool.false_eq_true, if_false, low_low, h₁ _ rfl, h₂ _ rfl]; rfl

theorem Rep.mull (h₁ : Rep A v₁ w₁) (h₂ : Rep A v₂ w₂) : Rep A (Val.mull v₁ v₂) (w₁ * w₂) := by
  values
  rw [show w₁ = _ from h₁, show w₂ = _ from h₂]; rfl

theorem Low.mul (h₁ : Low v₁ w₁) (h₂ : Low v₂ w₂) : Low (Val.mul v₁ v₂) (w₁ * w₂) := by
  intro n e
  cases v₁ <;> cases v₂ <;> try contradiction
  cases e
  rw [BitVec.setWidth_mul _ _ (by decide), h₁ _ rfl, h₂ _ rfl]
  rfl

theorem Rep.madd (h₁ : Rep A v₁ w₁) (h₂ : Rep A v₂ w₂) (h₃ : Rep A v₃ w₃) :
    Rep A (Val.addl v₃ (Val.mull v₁ v₂)) (multiply (.madd true) w₂ w₃ w₁) := h₃.addl (h₁.mull h₂)

theorem Rep.msub (h₁ : Rep A v₁ w₁) (h₂ : Rep A v₂ w₂) (h₃ : Rep A v₃ w₃) :
    Rep A (Val.subl v₃ (Val.mull v₁ v₂)) (multiply (.msub true) w₂ w₃ w₁) := h₃.subl (h₁.mull h₂)

theorem Rep.madd_int (h₁ : Low v₁ w₁) (h₂ : Low v₂ w₂) (h₃ : Low v₃ w₃) :
    Rep A (Val.add v₃ (Val.mul v₁ v₂)) (multiply (.madd false) w₂ w₃ w₁) := by
  have := Rep.add (A := A) h₃ (h₁.mul h₂)
  rwa [BitVec.setWidth_mul _ _ (by decide)] at this

theorem Rep.msub_int (h₁ : Low v₁ w₁) (h₂ : Low v₂ w₂) (h₃ : Low v₃ w₃) :
    Rep A (Val.sub v₃ (Val.mul v₁ v₂)) (multiply (.msub false) w₂ w₃ w₁) := by
  have := Rep.sub (A := A) h₃ (h₁.mul h₂)
  rwa [BitVec.setWidth_mul _ _ (by decide)] at this

theorem Rep.smulh (h₁ : Rep A v₁ w₁) (h₂ : Rep A v₂ w₂) : Rep A (Val.mullhs v₁ v₂) (multiply .smulh w₂ w₃ w₁) := by
  values
  rw [show w₁ = _ from h₁, show w₂ = _ from h₂]
  rename_i a b
  simp only [Rep, Val.mullhs, multiply, I64.mulhs]
  have ha := And.intro a.toInt_lt a.le_toInt
  have hb := And.intro b.toInt_lt b.le_toInt
  have bound : -(2 ^ 126) ≤ a.toInt * b.toInt ∧ a.toInt * b.toInt ≤ 2 ^ 126 := by
    have : (a.toInt * b.toInt).natAbs ≤ 2 ^ 63 * 2 ^ 63 := by
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (by omega) (by omega)
    omega
  have e : (a.signExtend 128 * b.signExtend 128).toInt = a.toInt * b.toInt := by
    rw [BitVec.toInt_mul, BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_signExtend_of_le (by decide),
      Int.bmod_eq_of_le (by omega) (by omega)]
  generalize a.signExtend 128 * b.signExtend 128 = p at e
  rw [show I64.signed a * I64.signed b = p.toInt from e.symm]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, I64.repr, BitVec.toNat_ofInt,
    I64.modulus, BitVec.toInt_eq_toNat_cond, Int.fdiv_eq_ediv_of_nonneg _ (show (0 : Int) ≤ 18446744073709551616 by decide)]
  have := p.isLt
  split <;> omega

theorem Rep.umulh (h₁ : Rep A v₁ w₁) (h₂ : Rep A v₂ w₂) : Rep A (Val.mullhu v₁ v₂) (multiply .umulh w₂ w₃ w₁) := by
  values
  rw [show w₁ = _ from h₁, show w₂ = _ from h₂]
  rename_i a b
  simp only [Rep, Val.mullhu, multiply, I64.mulhu]
  have := Nat.mul_lt_mul'' a.isLt b.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, I64.repr, BitVec.toNat_ofInt,
    I64.unsigned, I64.modulus, BitVec.toNat_mul, Int.fdiv_eq_ediv_of_nonneg _ (show (0 : Int) ≤ 18446744073709551616 by decide),
    ← Int.natCast_mul, Nat.mod_eq_of_lt (Nat.lt_trans a.isLt (by decide : 2 ^ 64 < 2 ^ 128)),
    Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (by decide : 2 ^ 64 < 2 ^ 128))]
  generalize a.toNat * b.toNat = p at this
  omega

/-! ## Extension -/

theorem Rep.longofint (h : Rep A v w) : Rep A (Val.longofint v) ((w.setWidth 32).signExtend 64) := by
  values
  rw [show w.setWidth 32 = _ from h]
  rfl

theorem Rep.longofintu (h : Rep A v w) : Rep A (Val.longofintu v) ((w.setWidth 32).setWidth 64) := by
  values
  rw [show w.setWidth 32 = _ from h]
  simp only [Rep, Val.longofintu, I64.repr, I32.unsigned, ofInt_natCast]
  exact (BitVec.ofNat_toNat 64 _).symm

theorem Rep.loword (h : Rep A v w) : Rep A (Val.loword v) w := by
  values
  rw [show w = _ from h]
  rfl

theorem extendOperand_some {x : ExtendOp} {option k : BitVec 3} (h : extendOperand x = some (option, k)) :
    ∃ n : Int32, n.toNat ≤ 4 ∧ k.toNat = n.toNat ∧ (match x with
      | .EOuxtb n' => option = 0 ∧ n = n' | .EOuxth n' => option = 1 ∧ n = n' | .EOuxtw n' => option = 2 ∧ n = n'
      | .EOuxtx n' => option = 3 ∧ n = n' | .EOsxtb n' => option = 4 ∧ n = n' | .EOsxth n' => option = 5 ∧ n = n'
      | .EOsxtw n' => option = 6 ∧ n = n') := by
  have cut : ∀ (o : BitVec 3) (n : Int32), (if n.toNat ≤ 4 then some (o, n.setWidth 3) else none) = some (option, k) →
      n.toNat ≤ 4 ∧ k.toNat = n.toNat ∧ option = o := by
    intro o n h
    split at h
    · cases h
      refine ⟨by assumption, ?_, rfl⟩
      rw [BitVec.toNat_setWidth]
      omega
    · contradiction
  cases x <;> obtain ⟨h₁, h₂, h₃⟩ := cut _ _ h <;> exact ⟨_, h₁, h₂, h₃, rfl⟩

theorem Rep.shll_const {n : Int32} (h : Rep A v w) (hn : n.toNat ≤ 4) : Rep A (Val.shll v (.Vint n)) (w <<< n.toNat) := by
  cases v <;> try trivial
  simp only [Val.shll]
  split <;> try trivial
  rw [show w = _ from h]
  simp only [Rep, I64.shl', I64.shl, BitVec.shiftLeft_eq', small_count n (by omega)]

theorem zero_extend_low {n : Nat} (x : BitVec 64) (hn : n ≤ 32) :
    I64.repr (I32.unsigned (I32.zero_ext n (x.setWidth 32))) = (x.setWidth n).setWidth 64 := by
  have : 2 ^ n ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hn
  have : 0 < 2 ^ n := Nat.two_pow_pos n
  have : 2 ^ n ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 hn
  apply BitVec.eq_of_toNat_eq
  simp only [I64.repr, I32.unsigned, I32.zero_ext, ofInt_natCast, BitVec.toNat_ofNat, BitVec.toNat_setWidth,
    Nat.mod_mod_of_dvd _ this]
  have := Nat.mod_lt x.toNat ‹0 < 2 ^ n›
  rw [Nat.mod_eq_of_lt (show x.toNat % 2 ^ n < 2 ^ 32 by omega)]

theorem sign_extend_low {n : Nat} (x : BitVec 64) (hn : n ≤ 32) :
    I64.repr (I32.signed (I32.sign_ext n (x.setWidth 32))) = (x.setWidth n).signExtend 64 := by
  simp only [I64.repr, I32.signed, I32.sign_ext, BitVec.setWidth_setWidth_of_le _ hn]
  rw [BitVec.toInt_signExtend_of_le hn]
  rfl

theorem Rep.uxt {n : Nat} (hn : n ≤ 32) (h : Rep A v w) :
    Rep A (Val.longofintu (Val.zero_ext n v)) ((w.setWidth n).setWidth 64) := by
  cases v <;> try trivial
  rw [← zero_extend_low w hn, show w.setWidth 32 = _ from h]
  rfl

theorem Rep.sxt {n : Nat} (hn : n ≤ 32) (h : Rep A v w) :
    Rep A (Val.longofint (Val.sign_ext n v)) ((w.setWidth n).signExtend 64) := by
  cases v <;> try trivial
  rw [← sign_extend_low w hn, show w.setWidth 32 = _ from h]
  rfl

theorem Rep.extend {x : ExtendOp} {option k : BitVec 3} (h : Rep A v w) (hx : extendOperand x = some (option, k)) :
    k.toNat ≤ 4 ∧ Rep A (Asm.eval_extend v x) (extendReg option k.toNat w) := by
  obtain ⟨n, le, hk, hn⟩ := extendOperand_some hx
  refine ⟨by omega, ?_⟩
  rw [hk]
  cases x <;> obtain ⟨rfl, rfl⟩ := hn <;> simp only [Asm.eval_extend, extendReg] <;> refine Rep.shll_const ?_ le
  · exact h.sxt (n := 8) (by decide)
  · exact h.sxt (n := 16) (by decide)
  · exact h.longofint
  · exact h.uxt (n := 8) (by decide)
  · exact h.uxt (n := 16) (by decide)
  · exact h.longofintu
  · exact h

/-! ## Fields -/

theorem fieldMove_some {sf : Bool} {op : Field} {up : Bool} {r : Int32} {z : Int} {n d : Reg} {i : Inst}
    (h : fieldMove sf op up r z n d = some i) :
    let size := if sf then 64 else 32
    let k := z.toNat
    0 < k ∧ r.toNat + k ≤ size ∧ i = .bitfield sf op (bit sf)
      (BitVec.ofNat 6 (if up then (size - r.toNat) % size else r.toNat))
      (BitVec.ofNat 6 (if up then k - 1 else r.toNat + k - 1)) n d := by
  by_cases c : 0 < z ∧ r.toNat + z.toNat ≤ (if sf then 64 else 32)
  · simp only [fieldMove, c, and_self, if_true] at h
    cases h
    exact ⟨by omega, c.2, rfl⟩
  · simp only [fieldMove, c, if_false] at h
    contradiction

theorem moveField_up {n : Nat} (signed : Bool) (r k : Nat) (x : BitVec n) (hk : 0 < k) (h : r + k ≤ n) :
    moveField signed ((n - r) % n) (k - 1) x =
      (if signed then (x.setWidth k).signExtend n else (x.setWidth k).setWidth n) <<< r := by
  have e : k - 1 + 1 = k := by omega
  by_cases r0 : r = 0
  · subst r0
    rw [Nat.sub_zero, Nat.mod_self]
    simp only [moveField, Nat.zero_le, if_true, BitVec.ushiftRight_zero, BitVec.shiftLeft_zero]
    rw [← Nat.sub_zero (k - 1)] at e
    generalize k - 1 - 0 + 1 = j at e
    subst e
    rfl
  · rw [Nat.mod_eq_of_lt (by omega)]
    simp only [moveField, show ¬n - r ≤ k - 1 by omega, if_false, show n - (n - r) = r by omega]
    generalize k - 1 + 1 = j at e
    subst e
    rfl

theorem moveField_down {n : Nat} (signed : Bool) (r k : Nat) (x : BitVec n) (hk : 0 < k) (h : r + k ≤ n) :
    moveField signed r (r + k - 1) x =
      if signed then ((x.sshiftRight r).setWidth k).signExtend n else ((x >>> r).setWidth k).setWidth n := by
  simp only [moveField, show r ≤ r + k - 1 by omega, if_true]
  generalize e : r + k - 1 - r + 1 = j
  have : j = k := by omega
  subst this
  have low : (x >>> r).setWidth j = (x.sshiftRight r).setWidth j := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_sshiftRight,
      show ¬n ≤ i by omega, show r + i < n by omega, decide_false, Bool.not_false, Bool.true_and, if_true]
  rw [low]

theorem field_long {op : Field} {up : Bool} {r : Int32} {z : Int} {n d : Reg} {i : Inst} (hop : op ≠ .bfm)
    (h : fieldMove true op up r z n d = some i) (x : BitVec 64) :
    ∃ N immr imms, i = .bitfield true op N immr imms n d ∧ r.toNat < 64 ∧ bitfield true op N immr imms x =
      some (if up then (if op == .sbfm then (x.setWidth z.toNat).signExtend 64 else (x.setWidth z.toNat).setWidth 64) <<< r.toNat
        else if op == .sbfm then ((x.sshiftRight r.toNat).setWidth z.toNat).signExtend 64
        else ((x >>> r.toNat).setWidth z.toNat).setWidth 64) := by
  obtain ⟨hk, le, rfl⟩ := fieldMove_some h
  simp only [if_true] at le hk ⊢
  refine ⟨_, _, _, rfl, by omega, ?_⟩
  have hr : (BitVec.ofNat 6 (if up = true then (64 - r.toNat) % 64 else r.toNat)).toNat =
      (if up = true then (64 - r.toNat) % 64 else r.toNat) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by split <;> omega)]
  have hs : (BitVec.ofNat 6 (if up = true then z.toNat - 1 else r.toNat + z.toNat - 1)).toNat =
      (if up = true then z.toNat - 1 else r.toNat + z.toNat - 1) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by split <;> omega)]
  simp only [bitfield, hop, if_false, if_true, show bit true = 1#1 from rfl, hr, hs]
  rw [if_pos (show (1#1 : BitVec 1) = 1 from rfl)]
  cases up
  · simp only [Bool.false_eq_true, if_false, moveField_down _ _ _ _ hk le]
  · simp only [if_true, moveField_up _ _ _ _ hk le]

theorem field_int {op : Field} {up : Bool} {r : Int32} {z : Int} {n d : Reg} {i : Inst} (hop : op ≠ .bfm)
    (h : fieldMove false op up r z n d = some i) (y : BitVec 64) :
    let x := y.setWidth 32
    ∃ N immr imms, i = .bitfield false op N immr imms n d ∧ r.toNat < 32 ∧ bitfield false op N immr imms y =
      some ((if up then (if op == .sbfm then (x.setWidth z.toNat).signExtend 32 else (x.setWidth z.toNat).setWidth 32) <<< r.toNat
        else if op == .sbfm then ((x.sshiftRight r.toNat).setWidth z.toNat).signExtend 32
        else ((x >>> r.toNat).setWidth z.toNat).setWidth 32).setWidth 64) := by
  obtain ⟨hk, le, rfl⟩ := fieldMove_some h
  simp only [Bool.false_eq_true, if_false] at le hk ⊢
  refine ⟨_, _, _, rfl, by omega, ?_⟩
  have hr : (BitVec.ofNat 6 (if up = true then (32 - r.toNat) % 32 else r.toNat)).toNat =
      (if up = true then (32 - r.toNat) % 32 else r.toNat) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by split <;> omega)]
  have hs : (BitVec.ofNat 6 (if up = true then z.toNat - 1 else r.toNat + z.toNat - 1)).toNat =
      (if up = true then z.toNat - 1 else r.toNat + z.toNat - 1) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by split <;> omega)]
  simp only [bitfield, hop, if_false, Bool.false_eq_true, show bit false = 0#1 from rfl, hr, hs]
  rw [if_pos ⟨rfl, by split <;> omega, by split <;> omega⟩]
  cases up
  · simp only [Bool.false_eq_true, if_false, moveField_down _ _ _ _ hk le]
  · simp only [if_true, moveField_up _ _ _ _ hk le]

end LCC.AArch64.Machine
