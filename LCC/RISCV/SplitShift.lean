/- RV32 immediate shift lowering, including shifts across the word boundary. -/
import LCC.RISCV.SplitLong

namespace LCC.RISCV.SplitLong

private theorem shift_ok (n : Nat) (h : n < 32) :
    I32.ltu (BitVec.ofNat 32 n) I32.iwordsize = true := by
  rw [I32.ltu, BitVec.ult_iff_toNat_lt, BitVec.toNat_ofNat]
  change n % 2^32 < 32
  omega

private theorem cross (n : Nat) (h : n < 32) :
    I32.sub I32.iwordsize (BitVec.ofNat 32 n) = BitVec.ofNat 32 (32 - n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [I32.sub, BitVec.toNat_sub, BitVec.toNat_ofNat,
    show I32.iwordsize.toNat = 32 by rfl]
  omega

private theorem over (n : Nat) (h : 32 ≤ n) (h' : n < 64) :
    I32.sub (BitVec.ofNat 32 n) I32.iwordsize = BitVec.ofNat 32 (n - 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [I32.sub, BitVec.toNat_sub, BitVec.toNat_ofNat,
    show I32.iwordsize.toNat = 32 by rfl]
  omega

theorem shift_correct {rs : Regs} {x : Int64} (op : Shift) (k : Fin 64)
    (hx : holds rs (.tmp 0) (.tmp 1) x) :
    holds (run (shift op k) rs) (.tmp 0) (.tmp 1) (op.eval x (BitVec.ofNat 32 k.val)) ∧
    ∀ j, run (shift op k) rs (.arg j) = rs (.arg j) := by
  unfold shift
  by_cases z : k.val = 0
  · rw [dif_pos z]
    cases op <;>
      simp only [Shift.eval, z, show BitVec.ofNat 32 0 = I32.zero by rfl,
        I64.shl'_zero, I64.shru'_zero, I64.shr'_zero] <;>
      exact ⟨hx, fun _ => rfl⟩
  rw [dif_neg z]
  by_cases h : k.val < 32
  · rw [dif_pos h]
    have range : 0 ≤ I32.unsigned (BitVec.ofNat 32 k.val) ∧
        I32.unsigned (BitVec.ofNat 32 k.val) < 32 := by
      simp only [I32.unsigned, BitVec.toNat_ofNat]; omega
    have sub := cross k.val h
    have c := shift_ok (32 - k.val) (by omega)
    have n := shift_ok k.val h
    have shl := I64.decompose_shl_1 (I64.hiword x) (I64.loword x) _ range
    have shr := I64.decompose_shr_1 (I64.hiword x) (I64.loword x) _ range
    have shru := I64.decompose_shru_1 (I64.hiword x) (I64.loword x) _ range
    simp only [I64.ofwords_recompose, sub] at shl shr shru
    cases op <;> simp [holds, run, Regs.set, Rhs.eval, hx.1, hx.2, Shift.eval, shl, shr, shru,
      I64.lo_ofwords, I64.hi_ofwords, aluValue, Datum.toVal, Val.shl, Val.shr, Val.shru,
      Val.or, n, c, Datum.project]
  · rw [dif_neg h]
    have range : 32 ≤ I32.unsigned (BitVec.ofNat 32 k.val) ∧
        I32.unsigned (BitVec.ofNat 32 k.val) < 64 := by
      simp only [I32.unsigned, BitVec.toNat_ofNat]; omega
    have sub := over k.val (by omega) k.isLt
    have n := shift_ok (k.val - 32) (by omega)
    cases op <;> simp [holds, run, Regs.set, Rhs.eval, hx.1, hx.2, Shift.eval,
      I64.decompose_shl_2 x _ range, I64.decompose_shr_2 x _ range, I64.decompose_shru_2 x _ range,
      sub, I64.lo_ofwords, I64.hi_ofwords, aluValue, Datum.toVal, Val.shl, Val.shr, Val.shru,
      n, Datum.project] <;> rfl

end LCC.RISCV.SplitLong
