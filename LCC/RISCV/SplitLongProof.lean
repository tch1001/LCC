/- LCC — arithmetic and register preservation for the RV32 split subset. -/
import LCC.RISCV.SplitShift
import LCC.RISCV.Product

namespace LCC.RISCV.SplitLong

private theorem carry (x y : Int32) :
    boolWord (I32.ltu (I32.add x y) y) = .word (I32.add_carry x y I32.zero) := by
  simp only [boolWord, I32.add_carry, show I32.zero.toNat = 0 by rfl, I32.unsigned, I32.modulus,
    I32.ltu, BitVec.ult_eq_decide, I32.add, BitVec.toNat_add, decide_eq_true_eq]
  have := x.isLt
  have := y.isLt
  split <;> split <;> first | rfl | omega

private theorem borrow (x y : Int32) :
    boolWord (I32.ltu x y) = .word (I32.sub_borrow x y I32.zero) := by
  simp only [boolWord, I32.sub_borrow, show I32.zero.toNat = 0 by rfl, I32.unsigned, I32.ltu,
    BitVec.ult_eq_decide, decide_eq_true_eq]
  split <;> split <;> first | rfl | omega

private theorem operation_words {rs : Regs} {xh xl yh yl : Int32} (op : Op)
    (a : rs (.tmp 0) = .word xl) (b : rs (.tmp 1) = .word xh)
    (c : rs (.tmp 2) = .word yl) (d : rs (.tmp 3) = .word yh) :
    holds (run (operation op) rs) (.tmp 0) (.tmp 1)
      (op.eval (I64.ofwords xh xl) (I64.ofwords yh yl)) := by
  cases op <;> simp [holds, operation, run, Regs.set, Rhs.eval, a, b, c, d,
    Op.eval, I64.decompose_add, I64.decompose_sub, I64.decompose_or, I64.decompose_and,
    decompose_mul, I64.decompose_xor, I64.lo_ofwords, I64.hi_ofwords]
  · change _ ∧
      aluValue .w .add (.word (I32.add xh yh)) (boolWord (I32.ltu (I32.add xl yl) yl)) = _
    rw [carry]
    exact ⟨rfl, rfl⟩
  · change _ ∧
      aluValue .w .sub (.word (I32.sub xh yh)) (boolWord (I32.ltu xl yl)) = _
    rw [borrow]
    exact ⟨rfl, rfl⟩
  all_goals exact ⟨rfl, rfl⟩

theorem operation_correct {rs : Regs} {x y : Int64} (op : Op)
    (hx : holds rs (.tmp 0) (.tmp 1) x) (hy : holds rs (.tmp 2) (.tmp 3) y) :
    holds (run (operation op) rs) (.tmp 0) (.tmp 1) (op.eval x y) := by
  have h := operation_words op hx.1 hx.2 hy.1 hy.2
  simpa only [I64.ofwords_recompose] using h

private theorem neg_words {rs : Regs} {xh xl : Int32}
    (a : rs (.tmp 0) = .word xl) (b : rs (.tmp 1) = .word xh) :
    holds (run negate rs) (.tmp 0) (.tmp 1) (I64.neg (I64.ofwords xh xl)) := by
  rw [← I64.sub_zero_r, show I64.zero = I64.ofwords I32.zero I32.zero by rfl, I64.decompose_sub]
  simp [holds, negate, run, Regs.set, Rhs.eval, a, b, I64.lo_ofwords, I64.hi_ofwords]
  change _ ∧ aluValue .w .sub (.word (I32.sub I32.zero xh)) (boolWord (I32.ltu I32.zero xl)) = _
  rw [borrow]
  exact ⟨rfl, rfl⟩

private theorem not_words {rs : Regs} {xh xl : Int32}
    (a : rs (.tmp 0) = .word xl) (b : rs (.tmp 1) = .word xh) :
    holds (run complement rs) (.tmp 0) (.tmp 1) (I64.not (I64.ofwords xh xl)) := by
  simp [holds, complement, run, Regs.set, Rhs.eval, a, b, I64.decompose_not,
    I64.lo_ofwords, I64.hi_ofwords]
  exact ⟨rfl, rfl⟩

def Incoming (rs : Regs) (args : Arg → Int64) : Prop :=
  ∀ i, holds rs (lo i) (hi i) (args i)

private theorem load_correct {rs : Regs} {args : Arg → Int64} (h : Incoming rs args)
    (x : Atom) (l r : Fin 6) :
    run (load (.tmp l) (.tmp r) x) rs =
    (rs.set (.tmp l) (.word (I64.loword (x.eval args)))).set (.tmp r)
      (.word (I64.hiword (x.eval args))) := by
  cases x with
  | const n => simp [load, Atom.eval]
  | arg i =>
    obtain ⟨a, b⟩ := h i
    simp [load, run, Rhs.eval, Regs.set, a, b, Atom.eval, hi] at *

theorem lower_correct (x : Expr) {rs : Regs} {args : Arg → Int64} (h : Incoming rs args) :
    holds (run (lower x) rs) (.tmp 0) (.tmp 1) (x.eval args) ∧
    ∀ j, run (lower x) rs (.arg j) = rs (.arg j) := by
  induction x with
  | atom a => simp [lower, load_correct h, Expr.eval, holds, Regs.set]
  | shiftBy op x n ih =>
    rw [lower, run_append]
    obtain ⟨a, b⟩ := shift_correct op n ih.1
    exact ⟨a, fun j => (b j).trans (ih.2 j)⟩
  | neg x ih =>
    rw [lower, run_append]
    constructor
    · simpa only [I64.ofwords_recompose, Expr.eval] using neg_words ih.1.1 ih.1.2
    · simp [negate, run, Regs.set, ih.2]
  | not x ih =>
    rw [lower, run_append]
    constructor
    · simpa only [I64.ofwords_recompose, Expr.eval] using not_words ih.1.1 ih.1.2
    · simp [complement, run, Regs.set, ih.2]
  | binary op x y ih =>
    have h' : Incoming (run (lower x) rs) args := by
      intro i
      simpa only [holds, lo, hi, ih.2] using h i
    rw [lower, run_append, run_append, load_correct h']
    constructor
    · apply operation_correct
      · simpa [holds, Regs.set] using ih.1
      · simp [holds, Regs.set]
    · cases op <;> simp [operation, run, Regs.set, ih.2]

theorem compile_correct (x : Expr) {rs : Regs} {args : Arg → Int64} (h : Incoming rs args) :
    holds (run (compile x) rs) (.arg 0) (.arg 1) (x.eval args) := by
  have hx := (lower_correct x h).1
  simpa [compile, holds, run, Regs.set, Rhs.eval] using hx

end LCC.RISCV.SplitLong
