/-
  LCC — Lean C Compiler
  Port of CompCert `arm/CombineOp.v`: recognition of combined operations,
  addressing modes and conditions during common subexpression elimination.
-/
import LCC.ARM.Upper.CSEdomain

namespace LCC.ARM.Upper

variable [Conf]
set_option linter.unusedSectionVars false

namespace CombineOp

open CSEdomain

variable (get : valnum → Option rhs)

/-! ## Conditions -/

def combine_compimm_ne_0 (x : valnum) : Option (Condition × List valnum) :=
  match get x with
  | some (.Op (.Ocmp c) ys) => some (c, ys)
  | some (.Op (.Oxorimm n) ys) =>
    if I32.eq n (I32.zero_ext 8 n) then some (.Ccompimm .Cne n, ys) else none
  | _ => none

def combine_compimm_eq_0 (x : valnum) : Option (Condition × List valnum) :=
  match get x with
  | some (.Op (.Ocmp c) ys) => some (negate_condition c, ys)
  | some (.Op (.Oxorimm n) ys) =>
    if I32.eq n (I32.zero_ext 8 n) then some (.Ccompimm .Ceq n, ys) else none
  | _ => none

def combine_compimm_eq_1 (x : valnum) : Option (Condition × List valnum) :=
  match get x with
  | some (.Op (.Ocmp c) ys) => some (c, ys)
  | _ => none

def combine_compimm_ne_1 (x : valnum) : Option (Condition × List valnum) :=
  match get x with
  | some (.Op (.Ocmp c) ys) => some (negate_condition c, ys)
  | _ => none

/-- `CombineOp.combine_cond`. -/
def combine_cond (cond : Condition) (args : List valnum) : Option (Condition × List valnum) :=
  match cond, args with
  | .Ccompimm .Cne n, [x] | .Ccompuimm .Cne n, [x] =>
    if n = I32.zero then combine_compimm_ne_0 get x
    else if n = I32.one then combine_compimm_ne_1 get x
    else none
  | .Ccompimm .Ceq n, [x] | .Ccompuimm .Ceq n, [x] =>
    if n = I32.zero then combine_compimm_eq_0 get x
    else if n = I32.one then combine_compimm_eq_1 get x
    else none
  | _, _ => none

/-- `CombineOp.combine_cond'`. -/
def combine_cond' (cond : Condition) (args : List valnum) : Option Bool :=
  match cond, args with
  | .Ccomp c, [x, y] | .Ccompu c, [x, y] =>
    combine_comparison c x y
  | _, _ => none

/-! ## Addressing modes and operations -/

/-- `CombineOp.combine_addr`. Not all loads and stores accept the modes with
    two registers, so these are not produced. -/
def combine_addr (addr : Addressing) (args : List valnum) : Option (Addressing × List valnum) :=
  match addr, args with
  | .Aindexed n, [x] => match get x with
    | some (.Op (.Oaddimm m) ys) => some (.Aindexed (I32.add m n), ys)
    | _ => none
  | _, _ => none

/-- `CombineOp.combine_op`. -/
def combine_op (op : Operation) (args : List valnum) : Option (Operation × List valnum) :=
  match op, args with
  | .Oaddimm n, [x] => match get x with
    | some (.Op (.Oaddimm m) ys) => some (.Oaddimm (I32.add m n), ys)
    | some (.Op (.Orsubimm m) ys) => some (.Orsubimm (I32.add m n), ys)
    | _ => none
  | .Orsubimm n, [x] => match get x with
    | some (.Op (.Oaddimm m) ys) => some (.Orsubimm (I32.sub n m), ys)
    | _ => none
  | .Oandimm n, [x] => match get x with
    | some (.Op (.Oandimm m) ys) =>
      some (if I32.eq (I32.and m n) m then (.Omove, [x]) else (.Oandimm (I32.and m n), ys))
    | _ => none
  | .Oorimm n, [x] => match get x with
    | some (.Op (.Oorimm m) ys) => some (.Oorimm (I32.or m n), ys)
    | _ => none
  | .Oxorimm n, [x] => match get x with
    | some (.Op (.Oxorimm m) ys) => some (.Oxorimm (I32.xor m n), ys)
    | _ => none
  | .Ocmp cond, _ => match combine_cond' cond args with
    | some b => some ((if b then .Ointconst I32.one else .Ointconst I32.zero), [])
    | none => match combine_cond get cond args with
      | some (cond', args') => some (.Ocmp cond', args')
      | none => none
  | .Osel cond ty, x :: y :: args => match combine_cond' cond args with
    | some b => some (.Omove, [if b then x else y])
    | none =>
      if x = y then some (.Omove, [x])
      else match combine_cond get cond args with
        | some (cond', args') => some (.Osel cond' ty, x :: y :: args')
        | none => none
  | _, _ => none

end CombineOp
end LCC.ARM.Upper
