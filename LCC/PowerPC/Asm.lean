/-
  LCC — executable word-integer fragment of powerpc/Asm.v. The observable
  state here is the low word of each GPR. This straight-line fragment
  neither reads flags nor touches stack, memory, FPRs, LR or CTR.
-/
import LCC.PowerPC.Conventions1

namespace LCC.PowerPC.Asm

abbrev GPR := BitVec 5
abbrev Regset := GPR → Int32

def set (rs : Regset) (d : GPR) (v : Int32) : Regset := fun r => if r = d then v else rs r

@[simp] theorem get_set (rs : Regset) (d : GPR) (v : Int32) : set rs d v d = v := by simp [set]

theorem get_other {r d : GPR} (h : r ≠ d) (rs : Regset) (v : Int32) :
    set rs d v r = rs r := if_neg h

@[simp] theorem set_same (rs : Regset) (d : GPR) (v w : Int32) :
    set (set rs d v) d w = set rs d w := by
  funext r
  simp only [set]
  split <;> rfl

inductive XOp where
  | Padd | Psubfc | Pmullw | Pmulhw | Pmulhwu
  | Pand_ | Por | Pxor | Pnand | Pnor | Peqv | Pandc | Porc
  deriving DecidableEq, Repr

/-- In subfc, the first operand is subtracted from the second. -/
def evalX (op : XOp) (a b : Int32) : Int32 :=
  match op with
  | .Padd => I32.add a b
  | .Psubfc => I32.sub b a
  | .Pmullw => I32.mul a b
  | .Pmulhw => I32.mulhs a b
  | .Pmulhwu => I32.mulhu a b
  | .Pand_ => I32.and a b
  | .Por => I32.or a b
  | .Pxor => I32.xor a b
  | .Pnand => I32.not (I32.and a b)
  | .Pnor => I32.not (I32.or a b)
  | .Peqv => I32.not (I32.xor a b)
  | .Pandc => I32.and a (I32.not b)
  | .Porc => I32.or a (I32.not b)

/-- Pli and Plis denote addi and addis with RA=0. The immediate fields
    have hardware width. An X-form operation carries its actual operand order. -/
inductive Instruction where
  | Pli (d : GPR) (n : Int16)
  | Plis (d : GPR) (n : Int16)
  | Pori (d a : GPR) (n : Int16)
  | Pandi_ (d a : GPR) (n : Int16)
  | Psubfic (d a : GPR) (n : Int16)
  | Pextsb (d a : GPR)
  | Pextsh (d a : GPR)
  | X (op : XOp) (d a b : GPR)
  deriving DecidableEq, Repr

abbrev Code := List Instruction

def exec (rs : Regset) : Instruction → Regset
  | .Pli d n => set rs d (n.signExtend 32)
  | .Plis d n => set rs d (n ++ 0#16)
  | .Pori d a n => set rs d (I32.or (rs a) (n.setWidth 32))
  | .Pandi_ d a n => set rs d (I32.and (rs a) (n.setWidth 32))
  | .Psubfic d a n => set rs d (I32.sub (n.signExtend 32) (rs a))
  | .Pextsb d a => set rs d (I32.sign_ext 8 (rs a))
  | .Pextsh d a => set rs d (I32.sign_ext 16 (rs a))
  | .X op d a b => set rs d (evalX op (rs a) (rs b))

def run (code : Code) (rs : Regset) : Regset := code.foldl exec rs

@[simp] theorem run_nil (rs : Regset) : run [] rs = rs := rfl
@[simp] theorem run_cons (i : Instruction) (k : Code) (rs : Regset) :
    run (i :: k) rs = run k (exec rs i) := rfl
@[simp] theorem run_append (p q : Code) (rs : Regset) :
    run (p ++ q) rs = run q (run p rs) := List.foldl_append

def mr (d a : GPR) := Instruction.X .Por d a a

@[simp] theorem exec_mr (rs : Regset) (d a : GPR) : exec rs (mr d a) = set rs d (rs a) := by
  simp only [mr, exec, evalX, I32.or_idem]

end LCC.PowerPC.Asm
