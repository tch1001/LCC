/-
  Local x86-64 effects of nontrivial TargetPrinter choices. We reason in
  instruction groups at Asm PC granularity. Literal addresses, instruction
  sizes, ABI and the assembler's relocation implementation are not assumed
  to be verified by these lemmas.
-/
import LCC.X86.ATT
import LCC.X86.PrinterLabels

namespace LCC.PrintAsmProof.Effects

open Asm ATT

/-! ### Immediate moves -/

/-- Two narrow encodings used before falling back to movabsq. -/
inductive Move where
  | movl (imm : Int32)
  | movq (imm : Int32)
  | movabsq (imm : Int64)
  deriving DecidableEq, Repr

def selectMove (n : Int64) : Move :=
  let lo := n.setWidth 32
  if n >>> (32 : Nat) = 0 then .movl lo
  else if n = lo.signExtend 64 then .movq lo
  else .movabsq n

/-- Value of the destination register under the respective x86-64 rules. -/
def moveBits : Move → Int64
  | .movl lo => lo.setWidth 64
  | .movq lo => lo.signExtend 64
  | .movabsq n => n

private theorem high_zero {n : Int64} (h : n >>> (32 : Nat) = 0) : n.toNat < 2^32 := by
  have ht := congrArg BitVec.toNat h
  simp [Nat.shiftRight_eq_div_pow] at ht
  omega

theorem moveBits_select (n : Int64) : moveBits (selectMove n) = n := by
  unfold selectMove
  dsimp only
  split
  · rename_i h
    apply BitVec.eq_of_toNat_eq
    have ht := high_zero h
    simp [moveBits, BitVec.toNat_setWidth]
    omega
  · split
    · exact Eq.symm (by assumption)
    · rfl

/-- The rendering selected for a move has the same bit pattern as the
    operand of the expanded instruction, even when printed as movl. -/
def emitMove (r : Ireg) : Move → PrintAsmaux.PM Unit
  | .movl lo => PrintAsmaux.emit s!"\tmovl\t${I32.unsigned lo}, {TargetPrinter.ireg32 r}\n"
  | .movq lo => PrintAsmaux.emit s!"\tmovq\t${I32.signed lo}, {TargetPrinter.ireg64 r}\n"
  | .movabsq n => PrintAsmaux.emit s!"\tmovabsq\t${I64.signed n}, {TargetPrinter.ireg64 r}\n"

theorem print_move (r : Ireg) (n : Int64) :
    TargetPrinter.print_instruction (.Pmovq_ri r n) = emitMove r (selectMove n) := by
  rw [TargetPrinter.print_instruction]
  unfold selectMove
  dsimp only
  split
  · rename_i h
    have hn : I64.signed n = I32.unsigned (n.setWidth 32) := by
      have ht := high_zero h
      simp [I64.signed, I32.unsigned, BitVec.toInt_eq_msb_cond, BitVec.msb_eq_true_iff_two_mul_ge,
        BitVec.toNat_setWidth, Nat.mod_eq_of_lt ht]
      omega
    rw [hn]
    rfl
  · split <;> rfl

/-! ### Branching on flags -/

/-- The flag domain produced by comparisons. Undefined flags are allowed. -/
def Flags (rs : regset) : Prop :=
  ∀ b, rs (.CR b) = .Vundef ∨ rs (.CR b) = Vzero ∨ rs (.CR b) = Vone

private def FlagValue (v : Val) : Prop :=
  v = .Vundef ∨ v = Vzero ∨ v = Vone

private theorem flagBool (b : Bool) : FlagValue (Val.of_bool b) := by
  cases b
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

private theorem flagOption (b : Option Bool) : FlagValue (Val.of_optbool b) := by
  match b with
  | none => exact .inl rfl
  | some false => exact .inr (.inl rfl)
  | some true => exact .inr (.inr rfl)

private theorem flagLong (b : Option Bool) :
    FlagValue (Val.maketotal (b.map Val.of_bool)) := by
  cases b with
  | none => exact .inl rfl
  | some b => exact flagBool b

private theorem negativeFlag (x : Val) : FlagValue (Val.negative x) := by
  unfold Val.negative
  split
  · unfold I32.negative
    split
    · exact .inr (.inr rfl)
    · exact .inr (.inl rfl)
  · exact .inl rfl

private theorem negativeLongFlag (x : Val) : FlagValue (Val.negativel x) := by
  unfold Val.negativel
  split
  · unfold I64.negative
    split
    · exact .inr (.inr rfl)
    · exact .inr (.inl rfl)
  · exact .inl rfl

private theorem overflowFlag (x y : Val) : FlagValue (Val.sub_overflow x y) := by
  unfold Val.sub_overflow
  split
  · unfold I32.sub_overflow
    split
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
  · exact .inl rfl

private theorem overflowLongFlag (x y : Val) : FlagValue (Val.subl_overflow x y) := by
  unfold Val.subl_overflow
  split
  · unfold I64.sub_overflow
    split
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
  · exact .inl rfl

theorem flags_ints (x y : Val) (rs : regset) (m : Mem) : Flags (compare_ints x y rs m) := by
  intro b
  cases b with
  | ZF => exact flagOption (Val.cmpu_bool (Mem.valid_pointer m) .Ceq x y)
  | CF => exact flagOption (Val.cmpu_bool (Mem.valid_pointer m) .Clt x y)
  | PF => exact .inl rfl
  | SF => exact negativeFlag (Val.sub x y)
  | OF => exact overflowFlag x y

theorem flags_longs (x y : Val) (rs : regset) (m : Mem) : Flags (compare_longs x y rs m) := by
  intro b
  cases b with
  | ZF => exact flagLong (Val.cmplu_bool (Mem.valid_pointer m) .Ceq x y)
  | CF => exact flagLong (Val.cmplu_bool (Mem.valid_pointer m) .Clt x y)
  | PF => exact .inl rfl
  | SF => exact negativeLongFlag (Val.subl x y)
  | OF => exact overflowLongFlag x y

theorem flags_floats (x y : Val) (rs : regset) : Flags (compare_floats x y rs) := by
  unfold compare_floats
  split
  · rename_i u v
    intro b
    cases b with
    | ZF => exact flagBool (Float.cmp .Ceq u v || !Float.ordered u v)
    | CF => exact flagBool (!Float.cmp .Cge u v)
    | PF => exact flagBool (!Float.ordered u v)
    | SF | OF => exact .inl rfl
  · intro b
    cases b <;> exact .inl rfl

theorem flags_singles (x y : Val) (rs : regset) : Flags (compare_floats32 x y rs) := by
  unfold compare_floats32
  split
  · rename_i u v
    intro b
    cases b with
    | ZF => exact flagBool (Float32'.cmp .Ceq u v || !Float32'.ordered u v)
    | CF => exact flagBool (!Float32'.cmp .Cge u v)
    | PF => exact flagBool (!Float32'.ordered u v)
    | SF | OF => exact .inl rfl
  · intro b
    cases b <;> exact .inl rfl

theorem negate_eval (rs : regset) (h : Flags rs) (c : Testcond) :
    eval_testcond (negate c) rs = (eval_testcond c rs).map Bool.not := by
  cases c <;> simp only [negate, eval_testcond]
  case Cond_e | Cond_ne =>
    rcases h .ZF with hz | hz | hz <;> rw [hz] <;> rfl
  case Cond_b | Cond_ae =>
    rcases h .CF with hc | hc | hc <;> rw [hc] <;> rfl
  case Cond_p | Cond_np =>
    rcases h .PF with hp | hp | hp <;> rw [hp] <;> rfl
  case Cond_be | Cond_a =>
    rcases h .CF with hc | hc | hc <;> rcases h .ZF with hz | hz | hz <;>
      rw [hc, hz] <;> rfl
  case Cond_l | Cond_ge =>
    rcases h .OF with ho | ho | ho <;> rcases h .SF with hs | hs | hs <;>
      rw [ho, hs] <;> rfl
  case Cond_le | Cond_g =>
    rcases h .OF with ho | ho | ho <;> rcases h .SF with hs | hs | hs <;>
      rcases h .ZF with hz | hz | hz <;> rw [ho, hs, hz] <;> rfl

theorem skip_spelling (c : Testcond) :
    cond (TargetPrinter.name_of_neg_condition c) = some (negate c) := by
  cases c <;> decide

/-- The first printed branch skips the second, the second transfers to
    the original target. Both outcomes are expressed at group boundaries. -/
def branchPair (first second : String) (target : Asm.label) (f : Asm.Function)
    (rs : regset) (m : Mem) : Outcome :=
  match (cond first).bind (eval_testcond · rs) with
  | none => .Stuck
  | some true => .Next (nextinstr rs) m
  | some false =>
    match (cond second).bind (eval_testcond · rs) with
    | none => .Stuck
    | some true => goto_label f target rs m
    | some false => .Next (nextinstr rs) m

/-- A defined source branch is simulated by the short-circuit pair. The
    converse could fail when the source's second condition is undefined. -/
theorem branchPair_correct (ge : Asm.genv) (f : Asm.Function) (rs rs' : regset)
    (m m' : Mem) (a b : Testcond) (target : Asm.label) (hf : Flags rs)
    (step : exec_instr ge f (.Pjcc2 a b target) rs m = .Next rs' m') :
    branchPair (TargetPrinter.name_of_neg_condition a) (TargetPrinter.name_of_condition b)
      target f rs m = .Next rs' m' := by
  rw [exec_instr] at step
  simp only [branchPair, skip_spelling, cond_roundtrip, Option.bind_some]
  rw [negate_eval rs hf]
  cases ha : eval_testcond a rs with
  | none => simp [ha] at step
  | some x =>
    cases hb : eval_testcond b rs with
    | none => simp [ha, hb] at step
    | some y =>
      cases x <;> cases y <;> simpa [ha, hb] using step

/-! ### Low-byte set followed by zero extension -/

/-- setcc writes the low byte only. The movzbl reads exactly that byte. -/
def setThenExtend (old : Int64) (test : Bool) : Int32 :=
  let byte : BitVec 8 := if test then 1 else 0
  let tmp : Int64 := old.extractLsb' 8 56 ++ byte
  (tmp.setWidth 8).setWidth 32

theorem setThenExtend_correct (old : Int64) (b : Bool) :
    Val.Vint (setThenExtend old b) = Val.of_bool b := by
  have low (byte : BitVec 8) :
      ((old.extractLsb' 8 56 ++ byte : Int64).setWidth 8) = byte :=
    BitVec.setWidth_append_eq_right (a := old.extractLsb' 8 56) (b := byte)
  unfold setThenExtend
  dsimp only
  rw [low]
  cases b <;> rfl

/-- Resolve the actual condition suffix and the three register spellings
    before modelling the two instructions as one Asm step. -/
def setPair (cc byteDst byteSrc longDst : String) (old : Int64)
    (rs : regset) (m : Mem) : Outcome :=
  match (cond cc).bind (eval_testcond · rs), gpr .byte byteDst, gpr .byte byteSrc,
      gpr .long longDst with
  | some b, some rd, some src, some dst =>
    if rd = src then
      .Next (nextinstr (Pregmap.set (.IR dst) (.Vint (setThenExtend old b)) rs)) m
    else .Stuck
  | _, _, _, _ => .Stuck

theorem setPair_correct (ge : Asm.genv) (f : Asm.Function) (rs : regset) (m : Mem)
    (c : Testcond) (r : Ireg) (old : Int64) (b : Bool) (hc : eval_testcond c rs = some b) :
    setPair (TargetPrinter.name_of_condition c) (TargetPrinter.ireg8 r)
      (TargetPrinter.ireg8 r) (TargetPrinter.ireg32 r) old rs m =
    exec_instr ge f (.Psetcc c r) rs m := by
  rw [exec_instr, hc]
  simp [setPair, cond_roundtrip, gpr8_roundtrip, gpr32_roundtrip, hc, setThenExtend_correct,
    Val.of_optbool]
  cases b <;> rfl

/-! ### Table dispatch -/

/-- Load a four-byte signed table slot, sign-extend it and add the table base.
    Slot indexing models a byte stride of four with an ordinary word array. -/
def tableDestination (base : Int64) (slots : List Int32) (idx : Int32) : Option Int64 :=
  slots[idx.toNat]?.map fun word => base + word.signExtend 64

/-- A representable .long difference to the table base recovers exactly
    the selected target. No assumption about other slots is required. -/
theorem tableDestination_correct (base : Int) (targets : List Int) (idx : Int32)
    (target : Int) (hslot : targets[idx.toNat]? = some target)
    (hlo : I32.min_signed ≤ target - base) (hhi : target - base ≤ I32.max_signed) :
    tableDestination (I64.repr base) (targets.map fun addr => I32.repr (addr - base)) idx =
      some (I64.repr target) := by
  simp only [tableDestination, List.getElem?_map, hslot, Option.map_some]
  change some (I64.repr base + I64.repr (I32.signed (I32.repr (target - base)))) = _
  rw [I32.signed_repr _ hlo hhi]
  unfold I64.repr
  rw [← BitVec.ofInt_add, show base + (target - base) = target by omega]

/-! ### Witnesses for the actual printer actions -/

open PrintAsmaux

theorem emitted_move (r : Ireg) (n : Int64) :
    ∃ mv, TargetPrinter.print_instruction (.Pmovq_ri r n) = emitMove r mv ∧ moveBits mv = n :=
  ⟨selectMove n, print_move r n, moveBits_select n⟩

def emitBranchPair (first second : String) (target : Asm.label) : PM Unit := do
  let dest ← transl_label target
  let skip ← new_label
  emit s!"\tj{first}\t{← TargetPrinter.configured_label skip}\n"
  emit s!"\tj{second}\t{← TargetPrinter.configured_label dest}\n"
  emit s!"{← TargetPrinter.configured_label skip}:\n"

theorem branch_labels_distinct (st : PState) (h : ValidLabels st) (l : Asm.label) :
    (transl_label l st).1 ≠ (new_label (transl_label l st).2).1 := by
  obtain ⟨h', hk, _⟩ := allocate_valid h (.branch l)
  have hn := (temporary_fresh h' (.branch l)).2
  rw [hk] at hn
  exact fun he => hn (congrArg some he)

theorem emitted_branch (ge : Asm.genv) (f : Asm.Function) (rs rs' : regset)
    (m m' : Mem) (a b : Testcond) (target : Asm.label) (hf : Flags rs)
    (step : exec_instr ge f (.Pjcc2 a b target) rs m = .Next rs' m') :
    ∃ first second,
      TargetPrinter.print_instruction (.Pjcc2 a b target) = emitBranchPair first second target ∧
      branchPair first second target f rs m = .Next rs' m' :=
  ⟨TargetPrinter.name_of_neg_condition a, TargetPrinter.name_of_condition b, rfl,
    branchPair_correct ge f rs rs' m m' a b target hf step⟩

def emitSetPair (cc dst src result : String) : PM Unit := do
  emit s!"\tset{cc}\t{dst}\n"
  emit s!"\tmovzbl\t{src}, {result}\n"

theorem emitted_set (ge : Asm.genv) (f : Asm.Function) (rs : regset) (m : Mem)
    (c : Testcond) (r : Ireg) (b : Bool) (hc : eval_testcond c rs = some b) :
    ∃ cc dst src result,
      TargetPrinter.print_instruction (.Psetcc c r) = emitSetPair cc dst src result ∧
      ∀ old, setPair cc dst src result old rs m = exec_instr ge f (.Psetcc c r) rs m :=
  ⟨TargetPrinter.name_of_condition c, TargetPrinter.ireg8 r, TargetPrinter.ireg8 r,
    TargetPrinter.ireg32 r, rfl, fun old => setPair_correct ge f rs m c r old b hc⟩

end LCC.PrintAsmProof.Effects
