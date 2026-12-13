/-
  64-bit integer binary operations with the 32-bit PowerPC ABI. Split
  arithmetic uses the carry chains from powerpc/Asmexpand.ml. Native
  arithmetic packs the argument pairs using the Plmake expansion for
  destination = low word, then implements Plhi and Pllo on the result.
-/
import LCC.PowerPC.Encoding
import LCC.PowerPC.Longmul

namespace LCC.PowerPC.Long

open Asm

inductive Op where
  | add | sub | mul | and | or | xor
  deriving Repr, DecidableEq

def sig : Signature := ⟨[.Xlong,.Xlong], .Xlong, cc_default⟩

theorem abi (c : Config) :
    loc_arguments c sig = [.Twolong (.R .R3) (.R .R4), .Twolong (.R .R5) (.R .R6)] ∧
    loc_result sig = .Twolong .R3 .R4 := by
  rcases c with ⟨m, s⟩
  cases m <;> cases s <;> decide +kernel

def select : Cminor.BinaryOperation → Option Op
  | .Oaddl => some .add
  | .Osubl => some .sub
  | .Omull => some .mul
  | .Oandl => some .and
  | .Oorl => some .or
  | .Oxorl => some .xor
  | _ => none

def eval : Op → Int64 → Int64 → Int64
  | .add => I64.add
  | .sub => I64.sub
  | .mul => I64.mul
  | .and => I64.and
  | .or => I64.or
  | .xor => I64.xor

def pair (rs : Regset) (hi lo : GPR) := I64.ofwords (rs hi) (rs lo)

namespace Split

inductive Instruction where
  | Paddc (d a b : GPR)
  | Padde (d a b : GPR)
  | Psubfc (d a b : GPR)
  | Psubfe (d a b : GPR)
  | X (op : XOp) (d a b : GPR)
  deriving Repr, DecidableEq

/-- Register state plus the XER carry bit, represented as zero or one. -/
structure State where
  regs : Regset
  ca : Int32

def exec (st : State) (i : Instruction) : State :=
  let rs := st.regs
  match i with
  | .Paddc d a b =>
    ⟨set rs d (I32.add (rs a) (rs b)), I32.add_carry (rs a) (rs b) I32.zero⟩
  | .Padde d a b =>
    ⟨set rs d (I32.add (I32.add (rs a) (rs b)) st.ca), I32.add_carry (rs a) (rs b) st.ca⟩
  | .Psubfc d a b =>
    ⟨set rs d (I32.sub (rs b) (rs a)),
      I32.sub I32.one (I32.sub_borrow (rs b) (rs a) I32.zero)⟩
  | .Psubfe d a b =>
    let borrow := I32.sub I32.one st.ca
    ⟨set rs d (I32.sub (I32.sub (rs b) (rs a)) borrow),
      I32.sub I32.one (I32.sub_borrow (rs b) (rs a) borrow)⟩
  | .X op d a b => ⟨set rs d (evalX op (rs a) (rs b)), st.ca⟩

def lower : Op → List Instruction
  | .add => [.Paddc 4 4 6, .Padde 3 3 5]
  | .sub => [.Psubfc 4 6 4, .Psubfe 3 5 3]
  | .mul => [.X .Pmulhwu 7 4 6, .X .Pmullw 5 4 5, .X .Pmullw 3 3 6,
      .X .Padd 7 7 5, .X .Padd 3 7 3, .X .Pmullw 4 4 6]
  | .and => [.X .Pand_ 3 3 5, .X .Pand_ 4 4 6]
  | .or => [.X .Por 3 3 5, .X .Por 4 4 6]
  | .xor => [.X .Pxor 3 3 5, .X .Pxor 4 4 6]

def encode : Instruction → Int32
  | .Paddc d a b => Encoding.xform d a b 0x014
  | .Padde d a b => Encoding.xform d a b 0x114
  | .Psubfc d a b => Encoding.xform d a b 0x010
  | .Psubfe d a b => Encoding.xform d a b 0x110
  | .X op d a b => Encoding.encode (.X op d a b)

def run (code : List Instruction) (rs : Regset) (ca : Int32) :=
  (code.foldl exec ⟨rs, ca⟩).regs

private theorem no_borrow (x : Int32) :
    I32.sub I32.one (I32.sub I32.one x) = x := by
  rw [I32.sub_add_opp, I32.sub_add_opp, I32.neg_add_distr, I32.neg_involutive,
    ← I32.add_assoc, I32.add_neg_zero, I32.add_zero_l]

theorem correct (op : Op) (rs : Regset) (ca : Int32) :
    pair (run (lower op) rs ca) 3 4 = eval op (pair rs 3 4) (pair rs 5 6) := by
  cases op <;>
    simp [run, lower, List.foldl, exec, pair, eval, evalX, Asm.set, no_borrow,
      I64.decompose_add, I64.decompose_sub, mul_words,
      I64.decompose_and, I64.decompose_or, I64.decompose_xor]

end Split

namespace Native

abbrev Regs := GPR → Int64

def write (rs : Regs) (d : GPR) (v : Int64) : Regs := fun r => if r = d then v else rs r

inductive Instruction where
  | insertHigh (d a : GPR)
  | extractHigh (d a : GPR)
  | binary (op : Op) (d a b : GPR)
  deriving Repr, DecidableEq

def words (rs : Regs) : Regset := fun r => I64.loword (rs r)

/-- Specialized forms rldimi d,a,32,0 and rldicl d,a,32,32.
    The remaining operations use the full register width. -/
def exec (rs : Regs) : Instruction → Regs
  | .insertHigh d a => write rs d (I64.ofwords (I64.loword (rs a)) (I64.loword (rs d)))
  | .extractHigh d a => write rs d ((I64.hiword (rs a)).setWidth 64)
  | .binary op d a b => write rs d (eval op (rs a) (rs b))

def lower (op : Op) : List Instruction :=
  [.insertHigh 4 3, .insertHigh 6 5, .binary op 4 4 6, .extractHigh 3 4]

def encode : Instruction → Int32
  | .insertHigh d a => Encoding.dform 30 a d 0x000e
  | .extractHigh d a => Encoding.dform 30 a d 0x0022
  | .binary op d a b => match op with
    | .add => Encoding.encode (.X .Padd d a b)
    | .sub => Encoding.encode (.X .Psubfc d b a)
    | .mul => Encoding.xform d a b 0x1d2
    | .and => Encoding.encode (.X .Pand_ d a b)
    | .or => Encoding.encode (.X .Por d a b)
    | .xor => Encoding.encode (.X .Pxor d a b)

def run (code : List Instruction) (rs : Regs) := code.foldl exec rs

private theorem low_zero_ext (x : Int32) : I64.loword (x.setWidth 64) = x := by
  simp [I64.loword]

theorem correct (op : Op) (rs : Regs) :
    pair (words (run (lower op) rs)) 3 4 =
      eval op (pair (words rs) 3 4) (pair (words rs) 5 6) := by
  simp [run, lower, List.foldl, exec, words, write, pair, low_zero_ext,
    I64.ofwords_recompose]

end Native

/-- Compilation and evaluation are indexed by the same processor model.
    Both return their result in a high/low pair. -/
def code (c : Config) (op : Op) : List Int32 :=
  if Archi.splitlong c then (Split.lower op).map Split.encode
  else (Native.lower op).map Native.encode

def emit (c : Config) (op : Op) : List Byte :=
  (code c op ++ [Encoding.blr]).flatMap Encoding.bytes

def run (c : Config) (op : Op) (rs : Native.Regs) (ca : Int32) : Regset :=
  if Archi.splitlong c then Split.run (Split.lower op) (Native.words rs) ca
  else Native.words (Native.run (Native.lower op) rs)

theorem correct (c : Config) (op : Op) (rs : Native.Regs) (ca : Int32) :
    pair (run c op rs ca) 3 4 =
      eval op (pair (Native.words rs) 3 4) (pair (Native.words rs) 5 6) := by
  unfold run
  split
  · exact Split.correct ..
  · exact Native.correct ..

theorem select_correct (c : Config) (m : Mem) (rs : Native.Regs) (ca : Int32)
    (src : Cminor.BinaryOperation) (op : Op) (h : select src = some op) :
    Cminor.eval_binop src (.Vlong (pair (Native.words rs) 3 4))
      (.Vlong (pair (Native.words rs) 5 6)) m =
        some (.Vlong (pair (run c op rs ca) 3 4)) := by
  rw [correct]
  cases src <;> simp only [select, reduceCtorEq, Option.some.injEq] at h
  all_goals first | contradiction | (subst op; rfl)

end LCC.PowerPC.Long
