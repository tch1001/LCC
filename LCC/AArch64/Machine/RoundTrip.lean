/-
  The decoder inverts the encoder, and accepts nothing else: `decode` and
  `encode` are inverse to each other on the words of the known instructions.
-/
import LCC.AArch64.Machine.Encoding

namespace LCC.AArch64.Machine

section
variable (v19 : BitVec 19) (v12 : BitVec 12) (v6 : BitVec 6) (v16 : BitVec 16) (v26 : BitVec 26)
  (sf u : BitVec 1) (op t : BitVec 2) (cls d n : BitVec 5) (s : BitVec 6)

@[simp] theorem put19_sf : (put19 v19 sf op cls d).sf = sf := rfl
@[simp] theorem put19_op : (put19 v19 sf op cls d).op = op := rfl
@[simp] theorem put19_cls : (put19 v19 sf op cls d).cls = cls := rfl
@[simp] theorem put19_d : (put19 v19 sf op cls d).d = d := rfl
@[simp] theorem put12_sf : (put12 v12 sf op cls t n d).sf = sf := rfl
@[simp] theorem put12_op : (put12 v12 sf op cls t n d).op = op := rfl
@[simp] theorem put12_cls : (put12 v12 sf op cls t n d).cls = cls := rfl
@[simp] theorem put12_t : (put12 v12 sf op cls t n d).t = t := rfl
@[simp] theorem put12_n : (put12 v12 sf op cls t n d).n = n := rfl
@[simp] theorem put12_d : (put12 v12 sf op cls t n d).d = d := rfl
@[simp] theorem put6_sf : (put6 v6 sf op cls t s n d).sf = sf := rfl
@[simp] theorem put6_op : (put6 v6 sf op cls t s n d).op = op := rfl
@[simp] theorem put6_cls : (put6 v6 sf op cls t s n d).cls = cls := rfl
@[simp] theorem put6_t : (put6 v6 sf op cls t s n d).t = t := rfl
@[simp] theorem put6_s : (put6 v6 sf op cls t s n d).s = s := rfl
@[simp] theorem put6_n : (put6 v6 sf op cls t s n d).n = n := rfl
@[simp] theorem put6_d : (put6 v6 sf op cls t s n d).d = d := rfl
@[simp] theorem put16_sf : (put16 v16 sf op cls t u d).sf = sf := rfl
@[simp] theorem put16_op : (put16 v16 sf op cls t u d).op = op := rfl
@[simp] theorem put16_cls : (put16 v16 sf op cls t u d).cls = cls := rfl
@[simp] theorem put16_t : (put16 v16 sf op cls t u d).t = t := rfl
@[simp] theorem put16_u : (put16 v16 sf op cls t u d).u = u := rfl
@[simp] theorem put16_d : (put16 v16 sf op cls t u d).d = d := rfl
@[simp] theorem put26_sf : (put26 v26 sf).sf = sf := rfl
@[simp] theorem put26_op : (put26 v26 sf).op = 0 := rfl
@[simp] theorem put26_cls : (put26 v26 sf).cls = 5#3 ++ (parts 2 24 v26).1 := rfl
end

attribute [simp] parts_append append_parts

/-- Name the two parts of an immediate. -/
theorem cut (a b : Nat) (v : BitVec (a + b)) : ∃ (x : BitVec a) (y : BitVec b), v = x ++ y := ⟨_, _, (append_parts a b v).symm⟩

macro "round" : tactic =>
  `(tactic| (simp only [Inst.fields, decodeFields, decodeImmediate, decodeBranch, decodePair, decodeMemory,
      decodeRegister, decodeFloat, decodeConversion, put19_sf, put19_op, put19_cls, put19_d, put12_sf, put12_op,
      put12_cls, put12_t, put12_n, put12_d, put6_sf, put6_op, put6_cls, put6_t, put6_s, put6_n, put6_d, put16_sf,
      put16_op, put16_cls, put16_t, put16_u, put16_d, join_put19, join_put12, join_put6, join_put16,
      parts_append, flag_bit, Logic.ofCode_code, Wide.ofCode_code, Field.ofCode_code, Jump.ofCode_code,
      Index.ofCode_code, Access.ofCode_code, Alu2.ofCode_code, Alu1.ofCode_code, Mul.ofCode_code,
      Float1.ofCode_code, Float2.ofCode_code]
             try rfl))

theorem cases2 : ∀ v : BitVec 2, v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by decide
theorem cases3 : ∀ v : BitVec 3, v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 := by decide
theorem cases4 : ∀ v : BitVec 4, v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨
    v = 8 ∨ v = 9 ∨ v = 10 ∨ v = 11 ∨ v = 12 ∨ v = 13 ∨ v = 14 ∨ v = 15 := by decide

theorem branch_roundtrip (link : Bool) (imm : BitVec 26) :
    decodeFields (Inst.branch link imm).fields = some (.branch link imm) := by
  have : decodeFields (put26 imm (bit link)) =
      some (.branch (flag (bit link)) (join26 (put26 imm (bit link)))) := by
    obtain ⟨x, y, rfl⟩ := cut 2 24 imm
    simp only [decodeFields, put26_cls, decodeBranch, put26_op, put26_sf, parts_append]
    rcases cases2 x with rfl | rfl | rfl | rfl <;> rfl
  rw [flag_bit, join_put26] at this
  exact this

theorem fields_roundtrip (i : Inst) : decodeFields i.fields = some i := by
  cases i with
  | adr page imm d => obtain ⟨x, y, rfl⟩ := cut 19 2 imm; round
  | addImm sf sub flags shift imm n d => round
  | logicImm sf op N immr imms n d => round
  | moveWide sf op hw imm d => obtain ⟨x, y, rfl⟩ := cut 1 1 hw; round
  | bitfield sf op N immr imms n d => round
  | branchCond cond imm => round
  | branch link imm => exact branch_roundtrip link imm
  | compareBranch sf nonzero imm t => cases nonzero <;> round
  | testBranch nonzero b imm t => obtain ⟨x, y, rfl⟩ := cut 1 5 b; cases nonzero <;> round
  | jump op n => cases op <;> round
  | nop => rfl
  | pair idx load imm t2 n t => obtain ⟨x, y, rfl⟩ := cut 6 1 imm; cases idx <;> round
  | memImm a imm n t => cases a <;> round
  | memIdx a idx imm n t => obtain ⟨x, y, rfl⟩ := cut 5 4 imm; cases a <;> round
  | memReg a m ext scaled n t => cases a <;> round
  | logicReg sf op shift invert m amount n d => round
  | addReg sf sub flags shift m amount n d => round
  | addExt sf sub flags m ext amount n d => round
  | select sf inc m cond n d => round
  | alu2 sf op m n d => round
  | alu1 sf op n d => round
  | mul op m a n d => round
  | float1 op n d => cases op <;> first | (round; done) | (cases ‹Bool› <;> round)
  | float2 dbl op m n d => cases op <;> round
  | float3 dbl negate sub m a n d => round
  | floatCmp dbl m n => round
  | floatCmpZero dbl n => round
  | floatImm dbl imm d =>
    obtain ⟨x, y, rfl⟩ := cut 5 3 imm
    rcases cases3 y with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> round
  | floatSelect dbl m cond n d =>
    rcases cases4 cond with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;> round
  | floatOfInt sf dbl unsigned n d => cases unsigned <;> round
  | intOfFloat sf dbl unsigned n d => cases unsigned <;> round
  | floatOfBits dbl n d => cases dbl <;> round
  | bitsOfFloat dbl n d => cases dbl <;> round

/-- Every instruction is recovered from its word. -/
theorem decode_encode (i : Inst) : decode i.encode = some i := by
  rw [decode, Inst.encode, unpack_pack, fields_roundtrip]

theorem encode_injective {i j : Inst} (h : i.encode = j.encode) : i = j := by
  have h := congrArg decode h
  rw [decode_encode, decode_encode] at h
  exact Option.some.inj h

end LCC.AArch64.Machine
