/-
  LCC — checked lowering of a word fragment of powerpc/Asmgen.v.
  All code here is common to ppc32, ppc64 and e5500.
-/
import LCC.PowerPC.Asm

namespace LCC.PowerPC.Asmgen

open Asm

def low_u (n : Int32) : Int16 := n.extractLsb' 0 16
def high_u (n : Int32) : Int16 := n.extractLsb' 16 16

theorem halves (n : Int32) : high_u n ++ low_u n = n :=
  BitVec.extractLsb'_append_extractLsb' (w := 16) (len := 16)

def loadimm (d : GPR) (n : Int32) : Code :=
  if (low_u n).signExtend 32 = n then [.Pli d (low_u n)]
  else if low_u n = 0 then [.Plis d (high_u n)]
  else [.Plis d (high_u n), .Pori d d (low_u n)]

private theorem ori_halves (hi lo : Int16) :
    I32.or (hi ++ 0#16) (lo.setWidth 32) = hi ++ lo := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  simp only [I32.or, BitVec.getLsbD_or, BitVec.getLsbD_append, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_zero]
  by_cases h : i < 16
  · simp [h, hi']
  · simp [h, BitVec.getLsbD_of_ge lo i (by omega)]

theorem loadimm_correct (rs : Regset) (d : GPR) (n : Int32) :
    run (loadimm d n) rs = set rs d n := by
  unfold loadimm
  split
  next h => simp only [run_cons, run_nil, exec, h]
  next =>
    split
    next h =>
      have he := halves n
      rw [h] at he
      exact congrArg (set rs d) he
    next => simp only [run_cons, run_nil, exec, get_set, set_same, ori_halves, halves]

/-- Only operations requiring two register operands and no carry input. -/
def transl_binary (op : Operation) (d a b : GPR) : Option Instruction :=
  match op with
  | .Oadd => some (.X .Padd d a b)
  | .Osub => some (.X .Psubfc d b a)
  | .Omul => some (.X .Pmullw d a b)
  | .Omulhs => some (.X .Pmulhw d a b)
  | .Omulhu => some (.X .Pmulhwu d a b)
  | .Oand => some (.X .Pand_ d a b)
  | .Oor => some (.X .Por d a b)
  | .Oxor => some (.X .Pxor d a b)
  | .Onand => some (.X .Pnand d a b)
  | .Onor => some (.X .Pnor d a b)
  | .Onxor => some (.X .Peqv d a b)
  | .Oandc => some (.X .Pandc d a b)
  | .Oorc => some (.X .Porc d a b)
  | _ => none

def eval_binary (op : Operation) (a b : Int32) : Option Int32 :=
  match op with
  | .Oadd => some (I32.add a b)
  | .Osub => some (I32.sub a b)
  | .Omul => some (I32.mul a b)
  | .Omulhs => some (I32.mulhs a b)
  | .Omulhu => some (I32.mulhu a b)
  | .Oand => some (I32.and a b)
  | .Oor => some (I32.or a b)
  | .Oxor => some (I32.xor a b)
  | .Onand => some (I32.not (I32.and a b))
  | .Onor => some (I32.not (I32.or a b))
  | .Onxor => some (I32.not (I32.xor a b))
  | .Oandc => some (I32.and a (I32.not b))
  | .Oorc => some (I32.or a (I32.not b))
  | _ => none

theorem transl_binary_correct (rs : Regset) (op : Operation) (d a b : GPR)
    (i : Instruction) (h : transl_binary op d a b = some i) :
    ∃ v, eval_binary op (rs a) (rs b) = some v ∧ exec rs i = set rs d v := by
  cases op <;> simp only [transl_binary, reduceCtorEq, Option.some.injEq] at h
  all_goals first | contradiction | (subst i; exact ⟨_, rfl, rfl⟩)

end LCC.PowerPC.Asmgen
