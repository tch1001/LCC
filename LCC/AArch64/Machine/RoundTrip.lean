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

/-! ## Canonical words -/

theorem Logic.code_of {v : BitVec 2} : (Logic.ofCode v).code = v := by
  rcases cases2 v with rfl | rfl | rfl | rfl <;> rfl
theorem Wide.code_of {v : BitVec 2} {a} (h : Wide.ofCode v = some a) : a.code = v := by
  rcases cases2 v with rfl | rfl | rfl | rfl <;> cases h <;> rfl
theorem Field.code_of {v : BitVec 2} {a} (h : Field.ofCode v = some a) : a.code = v := by
  rcases cases2 v with rfl | rfl | rfl | rfl <;> cases h <;> rfl
theorem Jump.code_of {v : BitVec 2} {a} (h : Jump.ofCode v = some a) : a.code = v := by
  rcases cases2 v with rfl | rfl | rfl | rfl <;> cases h <;> rfl
theorem Index.code_of {v : BitVec 2} {a} (h : Index.ofCode v = some a) : a.code = v := by
  rcases cases2 v with rfl | rfl | rfl | rfl <;> cases h <;> rfl
theorem Access.code_of {z v o a} (h : Access.ofCode z v o = some a) : a.code = (z, v, o) :=
  eq_of_beq (List.find?_some (p := fun a => Access.code a == (z, v, o)) h)
theorem Alu2.code_of {v a} (h : Alu2.ofCode v = some a) : a.code = v :=
  eq_of_beq (List.find?_some (p := fun a => Alu2.code a == v) h)
theorem Alu1.code_of {sf v a} (h : Alu1.ofCode sf v = some a) : a.code sf = v :=
  eq_of_beq (List.find?_some (p := fun a => Alu1.code sf a == v) h)
theorem Mul.code_of {sf t u o a} (h : Mul.ofCode sf t u o = some a) : a.code = (sf, t, u, o) :=
  eq_of_beq (List.find?_some (p := fun a => Mul.code a == (sf, t, u, o)) h)
theorem Float1.code_of {t o a} (h : Float1.ofCode t o = some a) : a.code = (t, o) :=
  eq_of_beq (List.find?_some (p := fun a => Float1.code a == (t, o)) h)
theorem Float2.code_of {v a} (h : Float2.ofCode v = some a) : a.code = v :=
  eq_of_beq (List.find?_some (p := fun a => Float2.code a == v) h)

theorem guarded_some {A : Type} {c : Bool} {a : Option A} {x : A} (h : guarded c a = some x) :
    c = true ∧ a = some x := by
  cases c <;> simp_all [guarded]

theorem put_join19 (f : Fields) : put19 (join19 f) f.sf f.op f.cls f.d = f := by
  simp only [put19, join19, parts_append]
theorem put_join12 (f : Fields) : put12 (join12 f) f.sf f.op f.cls f.t f.n f.d = f := by
  simp only [put12, join12, parts_append]
theorem put_join6 (f : Fields) : put6 (join6 f) f.sf f.op f.cls f.t f.s f.n f.d = f := by
  simp only [put6, join6, parts_append]
theorem put_join16 (f : Fields) : put16 (join16 f) f.sf f.op f.cls f.t f.u f.d = f := by
  simp only [put16, join16, parts_append]

/-- Replace a guarded equation by its condition and its value. -/
macro "unguard " h:ident e:ident : tactic =>
  `(tactic| (have p := guarded_some $h; clear $h; have $e := p.1; have $h := p.2; clear p))

theorem immediate_canonical {f : Fields} {i : Inst} (h : decodeImmediate f = some i)
    (c : (parts 3 2 f.cls).1 = 0b100) : i.fields = f := by
  obtain ⟨sf, op, cls, t, u, m, s, n, d⟩ := f
  obtain ⟨hi, lo, rfl⟩ := cut 1 1 t
  obtain ⟨o1, o0, rfl⟩ := cut 1 1 op
  simp only [decodeImmediate, parts_append] at h
  split at h
  · rename_i e
    obtain rfl := eq_of_beq e
    cases h
    simp only [Inst.fields, bit_flag, parts_append]
    exact put_join19 ⟨_, _, _, _, _, _, _, _, _⟩
  split at h
  · rename_i e
    obtain rfl := eq_of_beq e
    unguard h e
    obtain rfl := eq_of_beq e
    cases h
    simp only [Inst.fields, bit_flag]
    exact put_join12 ⟨_, _, _, _, _, _, _, _, _⟩
  split at h
  · rename_i e
    obtain rfl := eq_of_beq e
    split at h
    · rename_i e
      obtain rfl := eq_of_beq e
      cases h
      simp only [Inst.fields, bit_flag, Logic.code_of]
      exact put_join6 ⟨_, _, _, _, _, _, _, _, _⟩
    · rename_i e
      obtain rfl : hi = 1 := by rcases BitVec.eq_zero_or_eq_one hi with rfl | rfl <;> simp_all
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [Inst.fields, bit_flag, parts_append, Wide.code_of hw]
      exact put_join16 ⟨_, _, _, _, _, _, _, _, _⟩
  · rename_i e₁ e₂ e₃
    unguard h e
    obtain rfl := eq_of_beq e
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨x, y, rfl⟩ := cut 3 2 cls
    simp only [parts_append] at c
    subst c
    rcases cases2 y with rfl | rfl | rfl | rfl <;> first
      | (exact absurd rfl (by first | exact e₁ | exact e₂ | exact e₃); done)
      | skip
    simp only [Inst.fields, bit_flag, Field.code_of hw]
    exact put_join6 ⟨_, _, _, _, _, _, _, _, _⟩

theorem put_join26 (f : Fields) (h : (parts 3 2 f.cls).1 = 5) (o : f.op = 0) : put26 (join26 f) f.sf = f := by
  obtain ⟨sf, op, cls, t, u, m, s, n, d⟩ := f
  obtain ⟨x, y, rfl⟩ := cut 3 2 cls
  simp only [parts_append] at h
  subst h
  subst o
  simp only [put26, join26, parts_append]
  exact put_join19 ⟨_, _, _, _, _, _, _, _, _⟩

/-- A last bit that is not one value is the other. -/
theorem last_bit {k : BitVec 4} (x : BitVec 1) : k ++ x = k ++ bit (flag x) := by rw [bit_flag]

theorem branch_canonical {f : Fields} {i : Inst} (h : decodeBranch f = some i)
    (c : (parts 3 2 f.cls).1 = 0b101) : i.fields = f := by
  obtain ⟨sf, op, cls, t, u, m, s, n, d⟩ := f
  obtain ⟨k, x, rfl⟩ := cut 4 1 cls
  simp only [decodeBranch, parts_append] at h
  split at h
  · rename_i e
    obtain rfl := eq_of_beq e
    cases h
    simp only [Inst.fields, bit_flag]
    exact put_join26 ⟨_, _, _, _, _, _, _, _, _⟩ c rfl
  split at h
  · rename_i e
    obtain rfl := eq_of_beq e
    split at h
    · rename_i e
      obtain rfl := eq_of_beq e
      cases h
      simp only [Inst.fields, bit_flag]
      exact put_join19 ⟨_, _, _, _, _, _, _, _, _⟩
    · rename_i e
      have : ∀ (k : BitVec 4) (x : BitVec 1), (parts 3 2 (k ++ x)).1 = 5 → ¬ (k == 10) = true → k = 0b1011 := by
        decide
      obtain rfl := this k x c e
      generalize hj : join19 _ = j at h
      obtain ⟨y, z, rfl⟩ := cut 5 14 j
      simp only [parts_append] at h
      cases h
      simp only [Inst.fields, bit_flag, parts_append]
      rw [← hj]
      exact put_join19 ⟨_, _, _, _, _, _, _, _, _⟩
  split at h
  · rename_i e
    obtain rfl := eq_of_beq e
    split at h
    · rename_i e
      obtain ⟨z, cond, rfl⟩ := cut 1 4 d
      simp only [parts_append] at h
      unguard h e'
      simp only [Bool.and_eq_true, beq_iff_eq] at e'
      obtain ⟨rfl, rfl⟩ := e'
      cases h
      rw [eq_of_beq e]
      exact put_join19 ⟨_, _, _, _, _, _, _, _, _⟩
    split at h
    · rename_i e
      obtain ⟨z, h', rfl⟩ := cut 1 1 t
      simp only [parts_append] at h
      unguard h e'
      simp only [Bool.and_eq_true, beq_iff_eq] at e'
      obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := e'
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [eq_of_beq e]
      simp only [Inst.fields, Jump.code_of hw, parts_append]
      rfl
    · unguard h e'
      cases h
      exact (eq_of_beq e').symm
  · contradiction

theorem pair_canonical {f : Fields} {i : Inst} (h : decodePair f = some i)
    (c : (parts 4 1 f.cls).1 = 0b0100) : i.fields = f := by
  obtain ⟨sf, op, cls, t, u, m, s, n, d⟩ := f
  obtain ⟨k, x, rfl⟩ := cut 4 1 cls
  obtain ⟨l, ld, rfl⟩ := cut 1 1 t
  obtain ⟨j, t2, rfl⟩ := cut 1 5 s
  simp only [parts_append] at c
  subst c
  simp only [decodePair, parts_append] at h
  unguard h e'
  simp only [Bool.and_eq_true, beq_iff_eq] at e'
  obtain ⟨rfl, rfl⟩ := e'
  obtain ⟨idx, hi, rfl⟩ := Option.map_eq_some_iff.mp h
  have goal := put_join6 ⟨1, 1, 0b0100#4 ++ x, l ++ ld, u, m, j ++ t2, n, d⟩
  simp only [Inst.fields, bit_flag, parts_append]
  revert hi goal
  generalize join6 _ = v
  intro hi goal
  rcases BitVec.eq_zero_or_eq_one x with rfl | rfl <;> rcases BitVec.eq_zero_or_eq_one l with rfl | rfl <;>
    cases hi <;> exact goal

theorem memory_canonical {f : Fields} {i : Inst} (h : decodeMemory f = some i)
    (c : (parts 3 2 f.cls).1 = 0b110 ∨ (parts 3 2 f.cls).1 = 0b111) (r : f.cls ≠ 0b11010 ∧ f.cls ≠ 0b11011)
    (r' : f.cls ≠ 0b11110 ∧ f.cls ≠ 0b11111) : i.fields = f := by
  obtain ⟨sf, op, cls, t, u, m, s, n, d⟩ := f
  obtain ⟨g, v, k, rfl, hk⟩ : ∃ (g : BitVec 2) (v : BitVec 1) (k : BitVec 2), cls = g ++ (v ++ k) ∧
      g = 0b11 ∧ (k = 0b00 ∨ k = 0b01) := by
    obtain ⟨g, y, rfl⟩ := cut 2 3 cls
    obtain ⟨v, k, rfl⟩ := cut 1 2 y
    refine ⟨g, v, k, rfl, ?_⟩
    have : ∀ (g : BitVec 2) (v : BitVec 1) (k : BitVec 2), (parts 3 2 (g ++ (v ++ k))).1 = 6 ∨
        (parts 3 2 (g ++ (v ++ k))).1 = 7 → g ++ (v ++ k) ≠ 26 ∧ g ++ (v ++ k) ≠ 27 →
        g ++ (v ++ k) ≠ 30 ∧ g ++ (v ++ k) ≠ 31 → g = 3 ∧ (k = 0 ∨ k = 1) := by decide
    exact this g v k c r r'
  obtain ⟨rfl, hk⟩ := hk
  obtain ⟨z0, o, rfl⟩ := cut 1 1 op
  simp only [decodeMemory, parts_append] at h
  unguard h e
  obtain rfl := eq_of_beq e
  replace h := Option.bind_eq_some_iff.mp h
  obtain ⟨a, ha, h⟩ := h
  replace ha := Access.code_of ha
  rcases hk with rfl | rfl
  · rw [if_neg (by decide)] at h
    rcases BitVec.eq_zero_or_eq_one u with rfl | rfl
    · rw [if_pos (by decide)] at h
      obtain ⟨l, j, rfl⟩ := cut 4 2 s
      simp only [parts_append] at h
      obtain ⟨idx, hi, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [Inst.fields, ha, parts_append, Index.code_of hi]
      rfl
    · rw [if_neg (by decide)] at h
      obtain ⟨ext, p, rfl⟩ := cut 3 3 s
      obtain ⟨sc, q, rfl⟩ := cut 1 2 p
      simp only [parts_append] at h
      unguard h e
      obtain rfl := eq_of_beq e
      cases h
      simp only [Inst.fields, ha, parts_append, bit_flag]
      rfl
  · rw [if_pos (by decide)] at h
    cases h
    simp only [Inst.fields, ha, parts_append]
    exact put_join12 ⟨_, _, _, _, _, _, _, _, _⟩

theorem register_canonical {f : Fields} {i : Inst} (h : decodeRegister f = some i)
    (c : f.cls = 0b01010 ∨ f.cls = 0b01011 ∨ f.cls = 0b11010 ∨ f.cls = 0b11011) : i.fields = f := by
  obtain ⟨sf, op, cls, t, u, m, s, n, d⟩ := f
  obtain ⟨o1, o0, rfl⟩ := cut 1 1 op
  simp only [decodeRegister, parts_append] at h
  split at h
  · rename_i e
    obtain rfl := eq_of_beq e
    cases h
    simp only [Inst.fields, bit_flag, Logic.code_of]
  split at h
  · rename_i e
    obtain rfl := eq_of_beq e
    split at h
    · rename_i e
      obtain rfl := eq_of_beq e
      cases h
      simp only [Inst.fields, bit_flag]
    · rename_i e
      obtain rfl : u = 1 := by rcases BitVec.eq_zero_or_eq_one u with rfl | rfl <;> simp_all
      obtain ⟨x, y, rfl⟩ := cut 3 3 s
      simp only [parts_append] at h
      unguard h e
      obtain rfl := eq_of_beq e
      cases h
      simp only [Inst.fields, bit_flag]
  split at h
  · rename_i e
    obtain rfl := eq_of_beq e
    unguard h e
    obtain rfl := eq_of_beq e
    split at h
    · rename_i e
      have eo := eq_of_beq e
      split at h
      · rename_i e
        obtain rfl := eq_of_beq e
        obtain ⟨cond, r, rfl⟩ := cut 4 2 s
        obtain ⟨z, inc, rfl⟩ := cut 1 1 r
        simp only [parts_append] at h
        unguard h e
        obtain rfl := eq_of_beq e
        cases h
        rw [eo]
        simp only [Inst.fields, bit_flag]
        rfl
      · unguard h e
        obtain rfl := eq_of_beq e
        obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
        rw [eo]
        simp only [Inst.fields, bit_flag, Alu2.code_of hw]
    · unguard h e
      simp only [Bool.and_eq_true, beq_iff_eq] at e
      obtain ⟨⟨e, rfl⟩, rfl⟩ := e
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [Inst.fields, bit_flag, Alu1.code_of hw, e]
  · rename_i e₁ e₂ e₃
    obtain rfl : cls = 0b11011 := by
      rcases c with rfl | rfl | rfl | rfl
      · exact absurd rfl e₁
      · exact absurd rfl e₂
      · exact absurd rfl e₃
      · rfl
    obtain ⟨o, a, rfl⟩ := cut 1 5 s
    simp only [parts_append] at h
    unguard h e
    have e := eq_of_beq e
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [Inst.fields, Mul.code_of hw, e]

theorem conversion_canonical {f : Fields} {i : Inst} {t : BitVec 1} (h : decodeConversion f (flag t) = some i)
    (e₁ : f.op = 0) (e₂ : f.t = 0#1 ++ t) (e₃ : f.cls = 0b11110) (e₄ : f.u = 1) (e₅ : f.s = 0) :
    i.fields = f := by
  obtain ⟨sf, op, cls, t, u, m, s, n, d⟩ := f
  dsimp only at e₁ e₂ e₃ e₄ e₅
  subst e₁ e₂ e₃ e₄ e₅
  obtain ⟨k, x, rfl⟩ := cut 4 1 m
  simp only [decodeConversion, parts_append] at h
  split at h
  · rename_i e
    obtain rfl := eq_of_beq e
    cases h
    simp only [Inst.fields, bit_flag]
    rfl
  split at h
  · rename_i e
    obtain rfl := eq_of_beq e
    cases h
    simp only [Inst.fields, bit_flag]
    rfl
  · unguard h e
    simp only [Bool.and_eq_true, beq_iff_eq] at e
    obtain ⟨rfl, e⟩ := e
    obtain rfl : sf = t := by rw [← bit_flag sf, e, bit_flag]
    rcases BitVec.eq_zero_or_eq_one x with rfl | rfl
    · rw [if_neg (by decide)] at h
      cases h
      simp only [Inst.fields, bit_flag]
      rfl
    · rw [if_pos (by decide)] at h
      cases h
      simp only [Inst.fields, bit_flag]
      rfl

theorem float_canonical {f : Fields} {i : Inst} (h : decodeFloat f = some i)
    (c : f.cls = 0b11110 ∨ f.cls = 0b11111) : i.fields = f := by
  obtain ⟨sf, op, cls, t, u, m, s, n, d⟩ := f
  obtain ⟨z, t, rfl⟩ := cut 1 1 t
  simp only [decodeFloat, parts_append] at h
  unguard h e
  simp only [Bool.and_eq_true, beq_iff_eq] at e
  obtain ⟨rfl, rfl⟩ := e
  split at h
  · rename_i e
    obtain rfl := eq_of_beq e
    obtain ⟨o, a, rfl⟩ := cut 1 5 s
    simp only [parts_append] at h
    unguard h e
    obtain rfl := eq_of_beq e
    cases h
    simp only [Inst.fields, bit_flag]
    rfl
  rename_i e
  obtain rfl : cls = 0b11110 := c.resolve_right fun h => e (beq_iff_eq.mpr h)
  unguard h e
  obtain rfl := eq_of_beq e
  split at h
  · rename_i e
    exact conversion_canonical h rfl rfl rfl rfl (eq_of_beq e)
  unguard h e
  obtain rfl := eq_of_beq e
  obtain ⟨x, y, hs⟩ := cut 4 2 s
  have hs' : parts 4 2 s = (x, y) := by rw [hs, parts_append]
  simp only [hs'] at h
  split at h
  · rename_i e
    obtain rfl := eq_of_beq e
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [Inst.fields, bit_flag, Float2.code_of hw, hs]
    rfl
  split at h
  · rename_i e
    obtain rfl := eq_of_beq e
    cases h
    simp only [Inst.fields, bit_flag, hs]
    rfl
  split at h
  · rename_i e
    obtain rfl := eq_of_beq e
    split at h
    · rename_i e
      obtain rfl := eq_of_beq e
      cases h
      simp only [Inst.fields, bit_flag]
      rfl
    · unguard h e
      simp only [Bool.and_eq_true, beq_iff_eq] at e
      obtain ⟨rfl, rfl⟩ := e
      cases h
      simp only [Inst.fields, bit_flag]
      rfl
  clear hs hs'
  obtain ⟨x, y, hs⟩ := cut 3 3 s
  have hs' : parts 3 3 s = (x, y) := by rw [hs, parts_append]
  simp only [hs'] at h
  split at h
  · rename_i e
    obtain rfl := eq_of_beq e
    unguard h e
    obtain rfl := eq_of_beq e
    cases h
    simp only [Inst.fields, bit_flag, hs, parts_append]
    rfl
  · clear hs hs'
    obtain ⟨x, y, rfl⟩ := cut 1 5 s
    simp only [parts_append] at h
    unguard h e
    obtain rfl := eq_of_beq e
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [Inst.fields, Float1.code_of hw, parts_append]
    rfl

theorem fields_canonical {f : Fields} {i : Inst} (h : decodeFields f = some i) : i.fields = f := by
  simp only [decodeFields] at h
  split at h
  · exact immediate_canonical h (eq_of_beq ‹_›)
  split at h
  · exact branch_canonical h (eq_of_beq ‹_›)
  split at h
  · rename_i e
    split at h
    · exact pair_canonical h (eq_of_beq ‹_›)
    · rename_i e'
      refine register_canonical h ?_
      have e := eq_of_beq e
      revert e e'
      generalize f.cls = c
      revert c
      decide
  split at h
  · rename_i e
    refine register_canonical h ?_
    simp only [Bool.or_eq_true, beq_iff_eq] at e
    exact .inr (.inr e)
  split at h
  · rename_i e
    simp only [Bool.or_eq_true, beq_iff_eq] at e
    exact float_canonical h e
  split at h
  · rename_i e₁ e₂ e
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at e₁ e₂ e
    exact memory_canonical h e e₁ e₂
  · contradiction

/-- The decoder accepts only words that the encoder produces. -/
theorem encode_decode {w : Word} {i : Inst} (h : decode w = some i) : i.encode = w := by
  rw [Inst.encode, fields_canonical h, pack_unpack]

end LCC.AArch64.Machine
