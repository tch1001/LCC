/-
  Port of aarch64/ConstpropOp.vp: strength reduction for operators,
  conditions and addressing modes, the machine-dependent part of Constprop.

  The case families are direct pattern matches with the same priorities. The
  register arguments and the abstract values that a case ignores are named as
  in the Coq source.
-/
import LCC.AArch64.ValueAOp
import LCC.AArch64.SelectOp

namespace LCC.AArch64
namespace ConstpropOp

open ValueDomain ValueAOp

/-! ## Converting known values to constants -/

/-- `ConstpropOp.const_for_result`. -/
def const_for_result [CompilerOptions] : aval → Option Operation
  | .I n | .IU n => some (.Ointconst n)
  | .L n => some (.Olongconst n)
  | .F n => if generate_float_constants () then some (.Ofloatconst n) else none
  | .FS n => if generate_float_constants () then some (.Osingleconst n) else none
  | .Ptr (.Gl id ofs) => some (.Oaddrsymbol id ofs)
  | .Ptr (.Stk ofs) => some (.Oaddrstack ofs)
  | _ => none

/-! ## Shifts and extensions of constants -/

def static_shift (s : Shift) (v : Int32) (n : Amount32) : Int32 :=
  match s with
  | .Slsl => I32.shl v n.val
  | .Slsr => I32.shru v n.val
  | .Sasr => I32.shr v n.val
  | .Sror => I32.ror v n.val

def static_shiftl (s : Shift) (v : Int64) (n : Amount64) : Int64 :=
  match s with
  | .Slsl => I64.shl' v n.val
  | .Slsr => I64.shru' v n.val
  | .Sasr => I64.shr' v n.val
  | .Sror => I64.ror v (I64.repr (I32.unsigned n.val))

def static_extend (x : Extension) (v : Int32) (n : Amount64) : Int64 :=
  I64.shl' (match x with
    | .Xsgn32 => I64.repr (I32.signed v)
    | .Xuns32 => I64.repr (I32.unsigned v)) n.val

/-! ## Conditions and selections -/

/-- `ConstpropOp.cond_strength_reduction`. -/
def cond_strength_reduction (cond : Condition) (args : List reg) (vl : List aval) :
    Condition × List reg :=
  match cond, args, vl with
  | .Ccomp c, [_r₁, r₂], [.I n₁, _v₂] => (.Ccompimm (swapComparison c) n₁, [r₂])
  | .Ccomp c, [r₁, _r₂], [_v₁, .I n₂] => (.Ccompimm c n₂, [r₁])
  | .Ccompu c, [_r₁, r₂], [.I n₁, _v₂] => (.Ccompuimm (swapComparison c) n₁, [r₂])
  | .Ccompu c, [r₁, _r₂], [_v₁, .I n₂] => (.Ccompuimm c n₂, [r₁])
  | .Ccompshift c s a, [r₁, _r₂], [_v₁, .I n₂] => (.Ccompimm c (static_shift s n₂ a), [r₁])
  | .Ccompushift c s a, [r₁, _r₂], [_v₁, .I n₂] => (.Ccompuimm c (static_shift s n₂ a), [r₁])
  | .Ccompl c, [_r₁, r₂], [.L n₁, _v₂] => (.Ccomplimm (swapComparison c) n₁, [r₂])
  | .Ccompl c, [r₁, _r₂], [_v₁, .L n₂] => (.Ccomplimm c n₂, [r₁])
  | .Ccomplu c, [_r₁, r₂], [.L n₁, _v₂] => (.Ccompluimm (swapComparison c) n₁, [r₂])
  | .Ccomplu c, [r₁, _r₂], [_v₁, .L n₂] => (.Ccompluimm c n₂, [r₁])
  | .Ccomplshift c s a, [r₁, _r₂], [_v₁, .L n₂] => (.Ccomplimm c (static_shiftl s n₂ a), [r₁])
  | .Ccomplushift c s a, [r₁, _r₂], [_v₁, .L n₂] =>
      (.Ccompluimm c (static_shiftl s n₂ a), [r₁])
  | .Ccompf c, [_r₁, r₂], [.F n₁, _v₂] =>
      if n₁ = Float.zero
      then (.Ccompfzero (swapComparison c), [r₂])
      else (cond, args)
  | .Ccompf c, [r₁, _r₂], [_v₁, .F n₂] =>
      if n₂ = Float.zero
      then (.Ccompfzero c, [r₁])
      else (cond, args)
  | .Cnotcompf c, [_r₁, r₂], [.F n₁, _v₂] =>
      if n₁ = Float.zero
      then (.Cnotcompfzero (swapComparison c), [r₂])
      else (cond, args)
  | .Cnotcompf c, [r₁, _r₂], [_v₁, .F n₂] =>
      if n₂ = Float.zero
      then (.Cnotcompfzero c, [r₁])
      else (cond, args)
  | .Ccompfs c, [_r₁, r₂], [.FS n₁, _v₂] =>
      if n₁ = Float32'.zero
      then (.Ccompfszero (swapComparison c), [r₂])
      else (cond, args)
  | .Ccompfs c, [r₁, _r₂], [_v₁, .FS n₂] =>
      if n₂ = Float32'.zero
      then (.Ccompfszero c, [r₁])
      else (cond, args)
  | .Cnotcompfs c, [_r₁, r₂], [.FS n₁, _v₂] =>
      if n₁ = Float32'.zero
      then (.Cnotcompfszero (swapComparison c), [r₂])
      else (cond, args)
  | .Cnotcompfs c, [r₁, _r₂], [_v₁, .FS n₂] =>
      if n₂ = Float32'.zero
      then (.Cnotcompfszero c, [r₁])
      else (cond, args)
  | _, _, _ => (cond, args)

def make_cmp_base (c : Condition) (args : List reg) (vl : List aval) : Operation × List reg :=
  let (c', args') := cond_strength_reduction c args vl
  (.Ocmp c', args')

def make_cmp_imm_eq (c : Condition) (args : List reg) (vl : List aval) (n : Int32) (r₁ : reg)
    (v₁ : aval) : Operation × List reg :=
  if I32.eq n I32.one && vincl v₁ (.Uns .Ptop 1) then (.Omove, [r₁])
  else if I32.eq n I32.zero && vincl v₁ (.Uns .Ptop 1) then (.Oxorimm I32.one, [r₁])
  else make_cmp_base c args vl

def make_cmp_imm_ne (c : Condition) (args : List reg) (vl : List aval) (n : Int32) (r₁ : reg)
    (v₁ : aval) : Operation × List reg :=
  if I32.eq n I32.zero && vincl v₁ (.Uns .Ptop 1) then (.Omove, [r₁])
  else if I32.eq n I32.one && vincl v₁ (.Uns .Ptop 1) then (.Oxorimm I32.one, [r₁])
  else make_cmp_base c args vl

def make_cmp (c : Condition) (args : List reg) (vl : List aval) : Operation × List reg :=
  match c, args, vl with
  | .Ccompimm .Ceq n, [r₁], [v₁] => make_cmp_imm_eq c args vl n r₁ v₁
  | .Ccompimm .Cne n, [r₁], [v₁] => make_cmp_imm_ne c args vl n r₁ v₁
  | .Ccompuimm .Ceq n, [r₁], [v₁] => make_cmp_imm_eq c args vl n r₁ v₁
  | .Ccompuimm .Cne n, [r₁], [v₁] => make_cmp_imm_ne c args vl n r₁ v₁
  | _, _, _ => make_cmp_base c args vl

def make_select [CompilerOptions] (c : Condition) (ty : Typ) (r₁ r₂ : reg) (args : List reg)
    (vl : List aval) : Operation × List reg :=
  match resolve_branch (eval_static_condition c vl) with
  | some b => (.Omove, [if b then r₁ else r₂])
  | none =>
    let (c', args') := cond_strength_reduction c args vl
    (.Osel c' ty, r₁ :: r₂ :: args')

/-! ## Operators with a constant argument -/

def make_addimm (n : Int32) (r : reg) : Operation × List reg :=
  if I32.eq n I32.zero then (.Omove, [r]) else (.Oaddimm n, [r])

def make_shlimm (n : Int32) (r₁ r₂ : reg) : Operation × List reg :=
  if I32.eq n I32.zero then (.Omove, [r₁])
  else if I32.ltu n I32.iwordsize then (.Oshift .Slsl (mk_amount32 n), [r₁])
  else (.Oshl, [r₁, r₂])

def make_shrimm (n : Int32) (r₁ r₂ : reg) : Operation × List reg :=
  if I32.eq n I32.zero then (.Omove, [r₁])
  else if I32.ltu n I32.iwordsize then (.Oshift .Sasr (mk_amount32 n), [r₁])
  else (.Oshr, [r₁, r₂])

def make_shruimm (n : Int32) (r₁ r₂ : reg) : Operation × List reg :=
  if I32.eq n I32.zero then (.Omove, [r₁])
  else if I32.ltu n I32.iwordsize then (.Oshift .Slsr (mk_amount32 n), [r₁])
  else (.Oshru, [r₁, r₂])

def make_mulimm (n : Int32) (r₁ r₂ : reg) : Operation × List reg :=
  if I32.eq n I32.zero then (.Ointconst I32.zero, [])
  else if I32.eq n I32.one then (.Omove, [r₁])
  else match I32.is_power2 n with
    | some l => (.Oshift .Slsl (mk_amount32 l), [r₁])
    | none => (.Omul, [r₁, r₂])

def make_andimm (n : Int32) (r : reg) (a : aval) : Operation × List reg :=
  if I32.eq n I32.zero then (.Ointconst I32.zero, [])
  else if I32.eq n I32.mone then (.Omove, [r])
  else if match a with
      | .Uns _ m => I32.eq (I32.zero_ext m (I32.not n)) I32.zero
      | _ => false then (.Omove, [r])
  else (.Oandimm n, [r])

def make_orimm (n : Int32) (r : reg) : Operation × List reg :=
  if I32.eq n I32.zero then (.Omove, [r])
  else if I32.eq n I32.mone then (.Ointconst I32.mone, [])
  else (.Oorimm n, [r])

def make_xorimm (n : Int32) (r : reg) : Operation × List reg :=
  if I32.eq n I32.zero then (.Omove, [r]) else (.Oxorimm n, [r])

def make_divimm (n : Int32) (r₁ r₂ : reg) : Operation × List reg :=
  if I32.eq n I32.one then (.Omove, [r₁])
  else match I32.is_power2 n with
    | some l => if I32.ltu l (I32.repr 31) then (.Oshrximm l, [r₁]) else (.Odiv, [r₁, r₂])
    | none => (.Odiv, [r₁, r₂])

def make_divuimm (n : Int32) (r₁ r₂ : reg) : Operation × List reg :=
  if I32.eq n I32.one then (.Omove, [r₁])
  else match I32.is_power2 n with
    | some l => (.Oshift .Slsr (mk_amount32 l), [r₁])
    | none => (.Odivu, [r₁, r₂])

def make_addlimm (n : Int64) (r : reg) : Operation × List reg :=
  if I64.eq n I64.zero then (.Omove, [r]) else (.Oaddlimm n, [r])

def make_shllimm (n : Int32) (r₁ r₂ : reg) : Operation × List reg :=
  if I32.eq n I32.zero then (.Omove, [r₁])
  else if I32.ltu n I64.iwordsize' then (.Oshiftl .Slsl (mk_amount64 n), [r₁])
  else (.Oshll, [r₁, r₂])

def make_shrlimm (n : Int32) (r₁ r₂ : reg) : Operation × List reg :=
  if I32.eq n I32.zero then (.Omove, [r₁])
  else if I32.ltu n I64.iwordsize' then (.Oshiftl .Sasr (mk_amount64 n), [r₁])
  else (.Oshrl, [r₁, r₂])

def make_shrluimm (n : Int32) (r₁ r₂ : reg) : Operation × List reg :=
  if I32.eq n I32.zero then (.Omove, [r₁])
  else if I32.ltu n I64.iwordsize' then (.Oshiftl .Slsr (mk_amount64 n), [r₁])
  else (.Oshrlu, [r₁, r₂])

def make_mullimm (n : Int64) (r₁ r₂ : reg) : Operation × List reg :=
  if I64.eq n I64.zero then (.Olongconst I64.zero, [])
  else if I64.eq n I64.one then (.Omove, [r₁])
  else match I64.is_power2' n with
    | some l => (.Oshiftl .Slsl (mk_amount64 l), [r₁])
    | none => (.Omull, [r₁, r₂])

def make_andlimm (n : Int64) (r : reg) (_a : aval) : Operation × List reg :=
  if I64.eq n I64.zero then (.Olongconst I64.zero, [])
  else if I64.eq n I64.mone then (.Omove, [r])
  else (.Oandlimm n, [r])

def make_orlimm (n : Int64) (r : reg) : Operation × List reg :=
  if I64.eq n I64.zero then (.Omove, [r])
  else if I64.eq n I64.mone then (.Olongconst I64.mone, [])
  else (.Oorlimm n, [r])

def make_xorlimm (n : Int64) (r : reg) : Operation × List reg :=
  if I64.eq n I64.zero then (.Omove, [r]) else (.Oxorlimm n, [r])

def make_divlimm (n : Int64) (r₁ r₂ : reg) : Operation × List reg :=
  match I64.is_power2' n with
  | some l => if I32.ltu l (I32.repr 63) then (.Oshrlximm l, [r₁]) else (.Odivl, [r₁, r₂])
  | none => (.Odivl, [r₁, r₂])

def make_divluimm (n : Int64) (r₁ r₂ : reg) : Operation × List reg :=
  match I64.is_power2' n with
  | some l => (.Oshiftl .Slsr (mk_amount64 l), [r₁])
  | none => (.Odivlu, [r₁, r₂])

def make_mulfimm (n : Float) (r r₁ r₂ : reg) : Operation × List reg :=
  if n = Float.of_int (I32.repr 2) then (.Oaddf, [r, r]) else (.Omulf, [r₁, r₂])

def make_mulfsimm (n : Float32') (r r₁ r₂ : reg) : Operation × List reg :=
  if n = Float32'.of_int (I32.repr 2) then (.Oaddfs, [r, r]) else (.Omulfs, [r₁, r₂])

def make_zext (s : Int) (r : reg) (a : aval) : Operation × List reg :=
  if vincl a (.Uns .Ptop s.toNat) then (.Omove, [r]) else (.Ozext s, [r])

def make_sext (s : Int) (r : reg) (a : aval) : Operation × List reg :=
  if vincl a (.Sgn .Ptop s.toNat) then (.Omove, [r]) else (.Osext s, [r])

/-- The cases of `ConstpropOp.op_strength_reduction` for 64-bit integers,
    comparisons, selections and floats. -/
def op_strength_reduction_long [CompilerOptions] (op : Operation) (args : List reg)
    (vl : List aval) : Operation × List reg :=
  match op, args, vl with
  | .Oaddl, [_r₁, r₂], [.L n₁, _v₂] => make_addlimm n₁ r₂
  | .Oaddl, [r₁, _r₂], [_v₁, .L n₂] => make_addlimm n₂ r₁
  | .Oaddlshift s a, [r₁, _r₂], [_v₁, .L n₂] => make_addlimm (static_shiftl s n₂ a) r₁
  | .Oaddlext x a, [r₁, _r₂], [_v₁, .I n₂] => make_addlimm (static_extend x n₂ a) r₁
  | .Osubl, [r₁, _r₂], [_v₁, .L n₂] => make_addlimm (I64.neg n₂) r₁
  | .Osublshift s a, [r₁, _r₂], [_v₁, .L n₂] =>
      make_addlimm (I64.neg (static_shiftl s n₂ a)) r₁
  | .Osublext x a, [r₁, _r₂], [_v₁, .I n₂] => make_addlimm (I64.neg (static_extend x n₂ a)) r₁
  | .Omull, [r₁, r₂], [.L n₁, _v₂] => make_mullimm n₁ r₂ r₁
  | .Omull, [r₁, r₂], [_v₁, .L n₂] => make_mullimm n₂ r₁ r₂
  | .Odivl, [r₁, r₂], [_v₁, .L n₂] => make_divlimm n₂ r₁ r₂
  | .Odivlu, [r₁, r₂], [_v₁, .L n₂] => make_divluimm n₂ r₁ r₂
  | .Oandl, [_r₁, r₂], [.L n₁, v₂] => make_andlimm n₁ r₂ v₂
  | .Oandl, [r₁, _r₂], [v₁, .L n₂] => make_andlimm n₂ r₁ v₁
  | .Oandlshift s a, [r₁, _r₂], [v₁, .L n₂] => make_andlimm (static_shiftl s n₂ a) r₁ v₁
  | .Oandlimm n, [r₁], [v₁] => make_andlimm n r₁ v₁
  | .Oorl, [_r₁, r₂], [.L n₁, _v₂] => make_orlimm n₁ r₂
  | .Oorl, [r₁, _r₂], [_v₁, .L n₂] => make_orlimm n₂ r₁
  | .Oorlshift s a, [r₁, _r₂], [_v₁, .L n₂] => make_orlimm (static_shiftl s n₂ a) r₁
  | .Oxorl, [_r₁, r₂], [.L n₁, _v₂] => make_xorlimm n₁ r₂
  | .Oxorl, [r₁, _r₂], [_v₁, .L n₂] => make_xorlimm n₂ r₁
  | .Oxorlshift s a, [r₁, _r₂], [_v₁, .L n₂] => make_xorlimm (static_shiftl s n₂ a) r₁
  | .Obicl, [r₁, _r₂], [v₁, .L n₂] => make_andlimm (I64.not n₂) r₁ v₁
  | .Obiclshift s a, [r₁, _r₂], [v₁, .L n₂] =>
      make_andlimm (I64.not (static_shiftl s n₂ a)) r₁ v₁
  | .Oornl, [r₁, _r₂], [_v₁, .L n₂] => make_orlimm (I64.not n₂) r₁
  | .Oornlshift s a, [r₁, _r₂], [_v₁, .L n₂] => make_orlimm (I64.not (static_shiftl s n₂ a)) r₁
  | .Oeqvl, [r₁, _r₂], [_v₁, .L n₂] => make_xorlimm (I64.not n₂) r₁
  | .Oeqvlshift s a, [r₁, _r₂], [_v₁, .L n₂] =>
      make_xorlimm (I64.not (static_shiftl s n₂ a)) r₁
  | .Oshll, [r₁, r₂], [_v₁, .I n₂] => make_shllimm n₂ r₁ r₂
  | .Oshrl, [r₁, r₂], [_v₁, .I n₂] => make_shrlimm n₂ r₁ r₂
  | .Oshrlu, [r₁, r₂], [_v₁, .I n₂] => make_shrluimm n₂ r₁ r₂
  | .Ocmp c, _, _ => make_cmp c args vl
  | .Osel c ty, r₁ :: r₂ :: args, _ :: _ :: vl =>
      make_select c ty r₁ r₂ args vl
  | .Omulf, [r₁, r₂], [_v₁, .F n₂] => make_mulfimm n₂ r₁ r₁ r₂
  | .Omulf, [r₁, r₂], [.F n₁, _v₂] => make_mulfimm n₁ r₂ r₁ r₂
  | .Omulfs, [r₁, r₂], [_v₁, .FS n₂] => make_mulfsimm n₂ r₁ r₁ r₂
  | .Omulfs, [r₁, r₂], [.FS n₁, _v₂] => make_mulfsimm n₁ r₂ r₁ r₂
  | _, _, _ => (op, args)

/-- `ConstpropOp.op_strength_reduction`. The cases are split over two functions
    because one match of this size exceeds the limits of Lean's case analysis;
    the operators of the two parts are different. -/
def op_strength_reduction [CompilerOptions] (op : Operation) (args : List reg)
    (vl : List aval) : Operation × List reg :=
  match op, args, vl with
  | .Oadd, [_r₁, r₂], [.I n₁, _v₂] => make_addimm n₁ r₂
  | .Oadd, [r₁, _r₂], [_v₁, .I n₂] => make_addimm n₂ r₁
  | .Oaddshift s a, [r₁, _r₂], [_v₁, .I n₂] => make_addimm (static_shift s n₂ a) r₁
  | .Osub, [r₁, _r₂], [_v₁, .I n₂] => make_addimm (I32.neg n₂) r₁
  | .Osubshift s a, [r₁, _r₂], [_v₁, .I n₂] => make_addimm (I32.neg (static_shift s n₂ a)) r₁
  | .Omul, [r₁, r₂], [.I n₁, _v₂] => make_mulimm n₁ r₂ r₁
  | .Omul, [r₁, r₂], [_v₁, .I n₂] => make_mulimm n₂ r₁ r₂
  | .Odiv, [r₁, r₂], [_v₁, .I n₂] => make_divimm n₂ r₁ r₂
  | .Odivu, [r₁, r₂], [_v₁, .I n₂] => make_divuimm n₂ r₁ r₂
  | .Oand, [_r₁, r₂], [.I n₁, v₂] => make_andimm n₁ r₂ v₂
  | .Oand, [r₁, _r₂], [v₁, .I n₂] => make_andimm n₂ r₁ v₁
  | .Oandshift s a, [r₁, _r₂], [v₁, .I n₂] => make_andimm (static_shift s n₂ a) r₁ v₁
  | .Oandimm n, [r₁], [v₁] => make_andimm n r₁ v₁
  | .Oor, [_r₁, r₂], [.I n₁, _v₂] => make_orimm n₁ r₂
  | .Oor, [r₁, _r₂], [_v₁, .I n₂] => make_orimm n₂ r₁
  | .Oorshift s a, [r₁, _r₂], [_v₁, .I n₂] => make_orimm (static_shift s n₂ a) r₁
  | .Oxor, [_r₁, r₂], [.I n₁, _v₂] => make_xorimm n₁ r₂
  | .Oxor, [r₁, _r₂], [_v₁, .I n₂] => make_xorimm n₂ r₁
  | .Oxorshift s a, [r₁, _r₂], [_v₁, .I n₂] => make_xorimm (static_shift s n₂ a) r₁
  | .Obic, [r₁, _r₂], [v₁, .I n₂] => make_andimm (I32.not n₂) r₁ v₁
  | .Obicshift s a, [r₁, _r₂], [v₁, .I n₂] => make_andimm (I32.not (static_shift s n₂ a)) r₁ v₁
  | .Oorn, [r₁, _r₂], [_v₁, .I n₂] => make_orimm (I32.not n₂) r₁
  | .Oornshift s a, [r₁, _r₂], [_v₁, .I n₂] => make_orimm (I32.not (static_shift s n₂ a)) r₁
  | .Oeqv, [r₁, _r₂], [_v₁, .I n₂] => make_xorimm (I32.not n₂) r₁
  | .Oeqvshift s a, [r₁, _r₂], [_v₁, .I n₂] => make_xorimm (I32.not (static_shift s n₂ a)) r₁
  | .Oshl, [r₁, r₂], [_v₁, .I n₂] => make_shlimm n₂ r₁ r₂
  | .Oshr, [r₁, r₂], [_v₁, .I n₂] => make_shrimm n₂ r₁ r₂
  | .Oshru, [r₁, r₂], [_v₁, .I n₂] => make_shruimm n₂ r₁ r₂
  | .Ozext s, [r₁], [v₁] => make_zext s r₁ v₁
  | .Osext s, [r₁], [v₁] => make_sext s r₁ v₁
  | _, _, _ => op_strength_reduction_long op args vl

/-! ## Addressing modes -/

/-- `ConstpropOp.addr_strength_reduction`. -/
def addr_strength_reduction [SelectOp.SymbolRelocationOracle] (addr : Addressing)
    (args : List reg) (vl : List aval) : Addressing × List reg :=
  match addr, args, vl with
  | .Aindexed n, [_r₁], [.Ptr (.Gl symb n₁)] =>
      if SelectOp.symbol_is_relocatable symb then (addr, args)
      else (.Aglobal symb (POfs.add n₁ (POfs.of_int64 n)), [])
  | .Aindexed n, [_r₁], [.Ptr (.Stk n₁)] => (.Ainstack (POfs.add n₁ (POfs.of_int64 n)), [])
  | .Aindexed2, [_r₁, _r₂], [.Ptr (.Stk n₁), .L n₂] =>
      (.Ainstack (POfs.add n₁ (POfs.of_int64 n₂)), [])
  | .Aindexed2, [_r₁, _r₂], [.L n₁, .Ptr (.Stk n₂)] =>
      (.Ainstack (POfs.add (POfs.of_int64 n₁) n₂), [])
  | .Aindexed2, [_r₁, r₂], [.L n₁, _v₂] => (.Aindexed n₁, [r₂])
  | .Aindexed2, [r₁, _r₂], [_v₁, .L n₂] => (.Aindexed n₂, [r₁])
  | .Aindexed2shift a, [_r₁, _r₂], [.Ptr (.Stk n₁), .L n₂] =>
      (.Ainstack (POfs.add n₁ (POfs.of_int64 (I64.shl' n₂ a))), [])
  | .Aindexed2shift a, [r₁, _r₂], [_v₁, .L n₂] => (.Aindexed (I64.shl' n₂ a), [r₁])
  | .Aindexed2ext x a, [_r₁, _r₂], [.Ptr (.Stk n₁), .I n₂] =>
      (.Ainstack (POfs.add n₁ (POfs.of_int64 (static_extend x n₂ a))), [])
  | .Aindexed2ext x a, [r₁, _r₂], [_v₁, .I n₂] => (.Aindexed (static_extend x n₂ a), [r₁])
  | _, _, _ => (addr, args)

end ConstpropOp
end LCC.AArch64
