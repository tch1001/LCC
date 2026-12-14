/-
  Local correspondence between expanded Asm integer tests and the
  independent AMD64 arithmetic model. Asm leaves PF undefined after
  integer comparisons, so only tests independent of PF are claimed.
-/
import LCC.X86.Binary.Loop.Integer
import LCC.X86.AsmexpandProof.Machine

namespace LCC.Binary.LoopFlags

open Asm

private theorem different_signs (x y : Int32) :
    (x.msb != y.msb) = true ↔ ¬ (x.toInt < 0 ↔ y.toInt < 0) := by
  rw [bne_iff_ne, ne_eq, Bool.eq_iff_iff, BitVec.msb_eq_toInt, BitVec.msb_eq_toInt,
    decide_eq_true_eq, decide_eq_true_eq]

/-- Signed subtraction overflow is precisely a sign change from the
    minuend on operands of opposite signs, including both wrap cases. -/
theorem overflow (x y : Int32) :
    I32.sub_overflow x y I32.zero =
      Machine.flagValue (x.msb != y.msb && x.msb != (x - y).msb) := by
  have hx : -2147483648 ≤ x.toInt ∧ x.toInt ≤ 2147483647 := I32.signed_range x
  have hy : -2147483648 ≤ y.toInt ∧ y.toInt ≤ 2147483647 := I32.signed_range y
  have hz : (x - y).toInt = (x.toInt - y.toInt).bmod (2^32) := BitVec.toInt_sub
  rw [Int.bmod_eq_emod] at hz
  have h : (x.msb != y.msb && x.msb != (x-y).msb) = true ↔
      ¬ (-2147483648 ≤ x.toInt - y.toInt ∧ x.toInt - y.toInt ≤ 2147483647) := by
    rw [Bool.and_eq_true, different_signs, different_signs]
    split at hz <;> omega
  simp only [I32.sub_overflow, I32.signed, I32.min_signed, I32.max_signed,
    show (I32.zero : Int32).toInt = 0 by decide, Int.sub_zero, Machine.flagValue, h]
  split <;> rfl

theorem sign (x : Int32) : I32.negative x = Machine.flagValue x.msb := by
  simp only [I32.negative, I32.lt, BitVec.slt_eq_decide, Machine.flagValue,
    BitVec.msb_eq_toInt, show (I32.zero : Int32).toInt = 0 by decide]

private theorem zero (x y : Int32) : (x - y == 0) = (x == y) := by
  apply Bool.eq_iff_iff.mpr
  simp [BitVec.sub_eq_iff_eq_add]

private theorem of_bool (v : Bool) : Val.of_optbool (some v) = .Vint (Machine.flagValue v) := by
  cases v <;> rfl

/-- CF, ZF, SF and OF agree on all integer bit patterns. -/
theorem compare_flags (x y : Int32) (rs : regset) (m : Mem) (f : Crbit) (h : f ≠ .PF) :
    compare_ints (.Vint x) (.Vint y) rs m (.CR f) =
      .Vint (Machine.flagValue ((Loop.subFlags x y f).getD false)) := by
  cases f with
  | PF => contradiction
  | ZF =>
    change Val.of_optbool (some (x == y)) = .Vint (Machine.flagValue (x - y == 0))
    rw [zero, of_bool]
  | CF => exact of_bool _
  | SF => exact congrArg Val.Vint (sign (x - y))
  | OF => exact congrArg Val.Vint (overflow x y)

private theorem compare_zero (x : Int32) :
    Loop.subFlags x 0 = Loop.logicFlags x := by
  simp [Loop.subFlags, Loop.logicFlags]

def noParity (c : Testcond) := c ≠ .Cond_p ∧ c ≠ .Cond_np

private def overlay (flags : Machine.Flags) (rs : regset) : regset
  | .CR f => .Vint (Machine.flagValue (flags f))
  | r => rs r

private theorem compare_cc (c : Testcond) (hc : noParity c)
    (x y : Int32) (rs : regset) (m : Mem) :
    eval_testcond c (compare_ints (.Vint x) (.Vint y) rs m) =
    some (Machine.condition (fun f => (Loop.subFlags x y f).getD false) (cc c)) := by
  let flags := fun f => (Loop.subFlags x y f).getD false
  have h : Machine.Correspond flags (overlay flags rs) := fun _ => rfl
  rw [← Machine.eval_condition h c]
  cases c <;> try contradiction
  all_goals first
    | exact (hc.1 rfl).elim
    | exact (hc.2 rfl).elim
    | simp only [eval_testcond, overlay, flags, compare_flags _ _ _ _ .ZF (by decide),
        compare_flags _ _ _ _ .CF (by decide), compare_flags _ _ _ _ .SF (by decide),
        compare_flags _ _ _ _ .OF (by decide)]

/-- Includes every signed and unsigned integer conditional jump and
    conditional move supported by the Asm condition language. -/
theorem compare_test (c : Testcond) (hc : noParity c)
    (x y : Int32) (rs : regset) (m : Mem) (bank : Loop.Bank) :
    eval_testcond c (compare_ints (.Vint x) (.Vint y) rs m) =
    (Loop.test (cc c)).run {bank with flags := Loop.subFlags x y} := by
  let flags := fun f => (Loop.subFlags x y f).getD false
  have h : (fun f => some (flags f)) = Loop.subFlags x y := by
    funext f
    cases f <;> rfl
  have he := Loop.test_cc flags bank.regs c
  rw [h] at he
  exact (compare_cc c hc x y rs m).trans he.symm

/-- A TEST instruction compares its bitwise result against zero. -/
theorem logic_test (c : Testcond) (hc : noParity c)
    (x y : Int32) (rs : regset) (m : Mem) (bank : Loop.Bank) :
    eval_testcond c (compare_ints (Val.and (.Vint x) (.Vint y)) Vzero rs m) =
    (Loop.test (cc c)).run {bank with flags := Loop.logicFlags (x &&& y)} := by
  rw [← compare_zero]
  exact compare_test c hc _ 0 rs m bank

def iregOf : Loop.Reg → Ireg
  | .ax => .RAX | .cx => .RCX | .dx => .RDX | .si => .RSI | .di => .RDI
  | .r8 => .R8 | .r9 => .R9 | .r10 => .R10 | .r11 => .R11

theorem iregOf_code (r : Loop.Reg) : Loop.register (reg (iregOf r)) = some r := by
  cases r <;> rfl

private theorem next_test (c : Testcond) (rs : regset) :
    eval_testcond c (nextinstr rs) = eval_testcond c rs := by
  cases c <;> rfl

private theorem cmp_effect (bank : Loop.Bank) (r : Loop.Reg) (v : Int64) (y : Int32)
    (h : bank.regs r = some v) :
    (Loop.semantics (.alu .cmp r (.imm y))).run bank =
      some { flags := some (Loop.subFlags (v.setWidth 32) y) } := by
  change ((bank.regs r).bind (fun x => some (x.setWidth 32))).bind
    (fun a => some ({flags := some (Loop.subFlags a y)} : Loop.Effect)) = _
  rw [h]
  rfl

private theorem jump_effect (bank : Loop.Bank) (c : Testcond) (d : Int) (t : Bool)
    (h : (Loop.test (cc c)).run bank = some t) :
    (Loop.semantics (.jmp (some (cc c)) d)).run bank =
      some {disp := if t then d else 0} := by
  change ((Loop.test (cc c)).run bank).bind
    (fun taken => some ({disp := if taken then d else 0} : Loop.Effect)) = _
  rw [h]
  rfl

/-- A two-instruction comparison and conditional branch agree on the
    taken decision. The source target is an Asm label, while the decoded
    machine adds a signed displacement if the test is true. -/
theorem compare_jump (ge : genv) (f : Asm.Function) (l : label) (disp : Int)
    (r : Loop.Reg) (v : Int64) (y : Int32) (c : Testcond) (hc : noParity c)
    (rs : regset) (m : Mem) (bank : Loop.Bank)
    (ha : rs (.IR (iregOf r)) = .Vint (v.setWidth 32))
    (hb : bank.regs r = some v) :
    ∃ rs' effect taken,
      AsmexpandProof.exec ge f (.Pcmpl_ri (iregOf r) y) rs m = .Next rs' m ∧
      (Loop.semantics (.alu .cmp r (.imm y))).run bank = some effect ∧
      eval_testcond c rs' = some taken ∧
      AsmexpandProof.exec ge f (.Pjcc c l) rs' m =
        (if taken then goto_label f l rs' m else .Next (nextinstr rs') m) ∧
      (Loop.semantics (.jmp (some (cc c)) disp)).run (effect.apply bank) =
        some {disp := if taken then disp else 0} := by
  let z := v.setWidth 32
  let after := nextinstr (compare_ints (.Vint z) (.Vint y) rs m)
  let t := Machine.condition (fun f => (Loop.subFlags z y f).getD false) (cc c)
  have ht : eval_testcond c after = some t := (next_test c _).trans (compare_cc c hc z y rs m)
  refine ⟨after, _, t, ?_, cmp_effect bank r v y hb, ht, ?_, ?_⟩
  · change Outcome.Next (nextinstr (compare_ints (rs (.IR (iregOf r))) (.Vint y) rs m)) m = _
    rw [ha]
  · change (match eval_testcond c after with
      | some true => goto_label f l after m
      | some false => Outcome.Next (nextinstr after) m
      | none => Outcome.Stuck) = _
    rw [ht]
    cases t <;> rfl
  · exact jump_effect _ _ _ _ ((compare_test c hc z y rs m bank).symm.trans
      (compare_cc c hc z y rs m))

/-- The low halves of one known machine register and a defined Asm
    integer agree. Upper halves may be arbitrary. -/
def Low (rs : regset) (bank : Loop.Bank) (r : Loop.Reg) (x : Int32) : Prop :=
  rs (.IR (iregOf r)) = .Vint x ∧ ∃ v, bank.regs r = some v ∧ v.setWidth 32 = x

inductive Operand (rs : regset) (bank : Loop.Bank) : Loop.Source → Int32 → Prop
  | reg {r x} (h : Low rs bank r x) : Operand rs bank (.reg r) x
  | imm (x) : Operand rs bank (.imm x) x

def testInstruction (r : Loop.Reg) : Loop.Source → Instruction
  | .reg s => .Ptestl_rr (iregOf r) (iregOf s)
  | .imm n => .Ptestl_ri (iregOf r) n

private theorem test_effect {rs : regset} {bank : Loop.Bank} {r : Loop.Reg}
    {src : Loop.Source} {x y : Int32} (hr : Low rs bank r x) (hs : Operand rs bank src y) :
    (Loop.semantics (.alu .test r src)).run bank =
      some { flags := some (Loop.logicFlags (x &&& y)) } := by
  obtain ⟨_,v,hv,rfl⟩ := hr
  cases hs with
  | imm y =>
    change ((bank.regs r).bind (fun x => some (x.setWidth 32))).bind
      (fun a => some ({flags := some (Loop.logicFlags (a &&& y))} : Loop.Effect)) = _
    rw [hv]
    rfl
  | @reg s _ hs =>
    obtain ⟨_,w,hw,rfl⟩ := hs
    change ((bank.regs r).bind (fun x => some (x.setWidth 32))).bind
      (fun a => ((bank.regs s).bind (fun y => some (y.setWidth 32))).bind
        (fun b => some ({flags := some (Loop.logicFlags (a &&& b))} : Loop.Effect))) = _
    rw [hv, hw]
    rfl

/-- TEST with either an immediate or register mask determines the same
    branch or conditional-move decision, including equal input registers. -/
theorem test_condition (ge : genv) (f : Asm.Function) (m : Mem)
    {rs : regset} {bank : Loop.Bank} {r : Loop.Reg} {src : Loop.Source} {x y : Int32}
    (hr : Low rs bank r x) (hs : Operand rs bank src y)
    (c : Testcond) (hc : noParity c) :
    ∃ rs' effect taken,
      AsmexpandProof.exec ge f (testInstruction r src) rs m = .Next rs' m ∧
      (Loop.semantics (.alu .test r src)).run bank = some effect ∧
      eval_testcond c rs' = some taken ∧
      (Loop.test (cc c)).run (effect.apply bank) = some taken ∧
      ∀ d, (Loop.semantics (.jmp (some (cc c)) d)).run (effect.apply bank) =
        some {disp := if taken then d else 0} := by
  let a := compare_ints (Val.and (.Vint x) (.Vint y)) Vzero rs m
  let t := Machine.condition (fun f => (Loop.subFlags (x &&& y) 0 f).getD false) (cc c)
  have he : eval_testcond c a = some t := compare_cc c hc (x &&& y) 0 rs m
  have ht := (logic_test c hc x y rs m bank).symm.trans he
  refine ⟨nextinstr a,_,t,?_,test_effect hr hs,(next_test c _).trans he,ht,
    fun d => jump_effect _ _ d _ ht⟩
  cases hs with
  | imm y =>
    change Outcome.Next (nextinstr (compare_ints
      (Val.and (rs (.IR (iregOf r))) (.Vint y)) Vzero rs m)) m = _
    rw [hr.1]
  | @reg s _ hs =>
    change Outcome.Next (nextinstr (compare_ints
      (Val.and (rs (.IR (iregOf r))) (rs (.IR (iregOf s)))) Vzero rs m)) m = _
    rw [hr.1,hs.1]

/-- A 64-bit conditional move preserves low-word correspondence on either
    decision. The chosen value need not be a zero-extended input. -/
theorem conditional_move (ge : genv) (f : Asm.Function) (m : Mem)
    {rs : regset} {bank : Loop.Bank} {dst src : Loop.Reg} {x y : Int32}
    (hd : Low rs bank dst x) (hs : Low rs bank src y)
    (c : Testcond) (taken : Bool) (hc : eval_testcond c rs = some taken)
    (ht : (Loop.test (cc c)).run bank = some taken) :
    ∃ rs' effect,
      AsmexpandProof.exec ge f (.Pcmov c (iregOf dst) (iregOf src)) rs m = .Next rs' m ∧
      (Loop.semantics (.cmov (cc c) dst src)).run bank = some effect ∧
      Low rs' (effect.apply bank) dst (if taken then y else x) := by
  obtain ⟨h1,w,hw,rfl⟩ := hd
  obtain ⟨h2,v,hv,rfl⟩ := hs
  let val := if taken then v.setWidth 32 else w.setWidth 32
  refine ⟨nextinstr (Pregmap.set (.IR (iregOf dst)) (.Vint val) rs),
    if taken then Loop.write64 dst v else {},?_,?_,?_,?_⟩
  · change Outcome.Next (nextinstr (Pregmap.set (.IR (iregOf dst))
      (match eval_testcond c rs with
       | some b => if b then rs (.IR (iregOf src)) else rs (.IR (iregOf dst))
       | none => .Vundef) rs)) m = _
    rw [hc, h1, h2]
    cases taken <;> rfl
  · change ((Loop.test (cc c)).run bank).bind
      (fun b => ((if b then (do return Loop.write64 dst (← Loop.read64 src))
        else pure {}) : Loop.Read Loop.Effect).run bank) = _
    rw [ht]
    cases taken
    · rfl
    · change (bank.regs src).bind (fun x => some (Loop.write64 dst x)) = _
      rw [hv]
      rfl
  · simp [nextinstr, Pregmap.set, val]
  · cases taken
    · exact ⟨w,hw,rfl⟩
    · exact ⟨v,by simp [Loop.Effect.apply, Loop.write64],rfl⟩

end LCC.Binary.LoopFlags
