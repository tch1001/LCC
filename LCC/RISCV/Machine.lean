/-
  Execute integer blocks over physical bits in the caller-save registers
  used by this compiler. This models neither object codes nor the PC.
  RV64 full-width constants execute the same sequence used for emission.
-/
import LCC.RISCV.MachineAlu

namespace LCC.RISCV.Physical

abbrev Bank (t : Model) := Reg → Bits t

def agree (t : Model) (rs : Regs) (hw : Bank t) :=
  ∀ r, Represents t (hw r) (rs r)

def eval (t : Model) (hw : Bank t) (dst : Reg) : Rhs → Bits t
  | .mov r => hw r
  | .load _ lo => lo.signExtend t.xlen
  | .lui _ hi => (upper hi).signExtend t.xlen
  | .addi width lo => alu t width .add (hw dst) (lo.signExtend t.xlen)
  | .li64 n => ((LargeConstant.expand n).foldl LargeConstant.step
      ((hw dst).setWidth 64)).setWidth t.xlen
  | .mulhu32 r =>
      (I32.mulhu ((hw dst).setWidth 32) ((hw r).setWidth 32)).setWidth t.xlen
  | .alu width op r => alu t width op (hw dst) (hw r)
  | .test _ op r swap =>
    if swap then (expand op).eval (hw r) (hw dst) else (expand op).eval (hw dst) (hw r)
  | .xori width lo => alu t width .xor (hw dst) (lo.signExtend t.xlen)
  | .neg width => alu t width .sub 0 (hw dst)
  | .slliw n => alu t .w .sll (hw dst) (BitVec.ofNat t.xlen n.val)
  | .srliw n => alu t .w .srl (hw dst) (BitVec.ofNat t.xlen n.val)
  | .sraiw n => alu t .w .sra (hw dst) (BitVec.ofNat t.xlen n.val)
  | .cvtl2w => ((hw dst).setWidth 32).signExtend t.xlen
  | .cvtw2l => hw dst
  | .sllil32 => alu t .l .sll (hw dst) 32
  | .srlil32 => alu t .l .srl (hw dst) 32

def run (t : Model) : Code → Bank t → Bank t
  | [], hw => hw
  | i :: code, hw => run t code
      (fun r => if r = i.dst then eval t hw i.dst i.rhs else hw r)

private theorem imm32 (t : Model) (v : BitVec 12) :
    Represents t (v.signExtend t.xlen) (.word (v.signExtend 32)) := by
  unfold Represents
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by cases t <;> decide),
      BitVec.toInt_signExtend_of_le (by cases t <;> decide),
      BitVec.toInt_signExtend_of_le (by decide)]

private theorem imm64 (v : BitVec 12) :
    Represents .rv64 (v.signExtend Model.rv64.xlen) (.long (v.signExtend 64)) :=
  ⟨rfl, rfl⟩

private theorem count (t : Model) (n : Fin 32) :
    Represents t (BitVec.ofNat t.xlen n.val) (.word (BitVec.ofNat 32 n.val)) := by
  unfold Represents
  apply BitVec.eq_of_toNat_eq
  cases t <;> simp only [Model.xlen, Model.target, Target.pointerBits, Target.ptr64,
    Bool.false_eq_true, if_true, if_false, BitVec.toNat_signExtend, BitVec.toNat_setWidth, BitVec.msb_eq_decide,
    BitVec.toNat_ofNat, decide_eq_true_eq] <;> split <;> omega

private theorem mulhu_correct {a b : Datum} {x y : Bits .rv32}
    (hx : Represents .rv32 x a) (hy : Represents .rv32 y b) :
    Represents .rv32 ((I32.mulhu (x.setWidth 32) (y.setWidth 32)).setWidth 32)
      (Datum.project (Val.mulhu a.toVal b.toVal)) := by
  cases a <;> cases b <;> try exact True.intro
  simp only [Represents] at hx hy
  subst x
  subst y
  rename_i a b
  change (I32.mulhu ((a.signExtend 32).setWidth 32) ((b.signExtend 32).setWidth 32)).setWidth 32 =
    (I32.mulhu a b).signExtend 32
  simp

private theorem cvtl2w {x : Bits .rv64} {a : Datum} (h : Represents .rv64 x a) :
    Represents .rv64 ((x.setWidth 32).signExtend Model.rv64.xlen)
      (Datum.project (Val.loword a.toVal)) := by
  cases a <;> try exact True.intro
  obtain ⟨_, rfl⟩ := h
  rfl

private theorem cvtw2l {x : Bits .rv64} {a : Datum} (h : Represents .rv64 x a) :
    Represents .rv64 x (Datum.project (Val.longofint a.toVal)) := by
  cases a <;> try exact True.intro
  exact ⟨rfl, h⟩

theorem eval_correct {t : Model} {rs : Regs} {hw : Bank t} (h : agree t rs hw)
    (dst : Reg) (rhs : Rhs) (ok : rhs.supported t = true) :
    Represents t (eval t hw dst rhs) (rhs.eval rs dst) := by
  cases rhs with
  | mov r => exact h r
  | alu width op r => exact alu_correct (h dst) (h r) width op
  | test width op r swap =>
    cases swap
    · exact expand_correct (h dst) (h r) width op
    · exact expand_correct (h r) (h dst) width op
  | load width lo =>
    cases width with
    | w => exact imm32 t lo
    | l => cases t with
           | rv32 => exact (Bool.false_ne_true ok).elim
           | rv64 => exact imm64 lo
  | lui width hi =>
    cases width with
    | w => rfl
    | l => cases t with
           | rv32 => exact (Bool.false_ne_true ok).elim
           | rv64 => exact ⟨rfl, rfl⟩
  | addi width lo =>
    cases width with
    | w => exact alu_correct (h dst) (imm32 t lo) .w .add
    | l => cases t with
           | rv32 => exact (Bool.false_ne_true ok).elim
           | rv64 => exact alu_correct (h dst) (imm64 lo) .l .add
  | xori width lo =>
    cases width with
    | w => exact alu_correct (h dst) (imm32 t lo) .w .xor
    | l => cases t with
           | rv32 => exact (Bool.false_ne_true ok).elim
           | rv64 => exact alu_correct (h dst) (imm64 lo) .l .xor
  | neg width =>
    cases width with
    | w => exact alu_correct (a := .word 0) (by cases t <;> rfl) (h dst) .w .sub
    | l => cases t with
           | rv32 => exact (Bool.false_ne_true ok).elim
           | rv64 => exact alu_correct (a := .long 0) ⟨rfl, rfl⟩ (h dst) .l .sub
  | li64 n =>
    rw [eval, LargeConstant.expand_correct]
    cases t with
    | rv32 => exact (Bool.false_ne_true ok).elim
    | rv64 => exact ⟨rfl, rfl⟩
  | mulhu32 r =>
    cases t with
    | rv32 => exact mulhu_correct (h dst) (h r)
    | rv64 => exact (Bool.false_ne_true ok).elim
  | slliw n => exact alu_correct (h dst) (count t n) .w .sll
  | srliw n => exact alu_correct (h dst) (count t n) .w .srl
  | sraiw n => exact alu_correct (h dst) (count t n) .w .sra
  | cvtl2w =>
    cases t with
    | rv32 => exact (Bool.false_ne_true ok).elim
    | rv64 => exact cvtl2w (h dst)
  | cvtw2l =>
    cases t with
    | rv32 => exact (Bool.false_ne_true ok).elim
    | rv64 => exact cvtw2l (h dst)
  | sllil32 =>
    cases t with
    | rv32 => exact (Bool.false_ne_true ok).elim
    | rv64 => exact alu_correct (b := .word 32) (h dst) rfl .l .sll
  | srlil32 =>
    cases t with
    | rv32 => exact (Bool.false_ne_true ok).elim
    | rv64 => exact alu_correct (b := .word 32) (h dst) rfl .l .srl

private theorem printed {t : Model} {i : Instruction} {s : String}
    (ok : emitInstruction t i = some s) : i.rhs.supported t = true := by
  by_cases h : i.rhs.supported t = true
  · exact h
  · simp [emitInstruction, guard, h, failure] at ok

private theorem execute {t : Model} {code : Code} {lines : List String}
    (ok : code.mapM (emitInstruction t) = some lines)
    {rs : Regs} {hw : Bank t} (h : agree t rs hw) :
    agree t (RISCV.run code rs) (run t code hw) := by
  induction code generalizing rs hw lines with
  | nil => exact h
  | cons i code ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨_, line, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_, tail, _⟩ := Option.bind_eq_some_iff.mp rest
    rw [run, RISCV.run]
    apply ih tail
    intro r
    by_cases eq : r = i.dst
    · subst r
      simp only [if_true, Regs.same]
      exact eval_correct h i.dst i.rhs (printed line)
    · simp only [if_neg eq, Regs.other rs r _ _ eq]
      exact h r

/-- Every successfully printed integer block maps an initial representation
    of its registers to a final representation. The premise checks the
    emitter's restrictions. The execution is over instructions, not text. -/
theorem run_correct {t : Model} {code : Code} {name text : String}
    (ok : emitBlock t name code = some text) {rs : Regs} {hw : Bank t}
    (h : agree t rs hw) : agree t (RISCV.run code rs) (run t code hw) := by
  unfold emitBlock at ok
  obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_, lines, _⟩ := Option.bind_eq_some_iff.mp rest
  exact execute lines h

end LCC.RISCV.Physical
