/- CompCert aarch64/Op.v. Operator syntax, typing and static analyses. -/
import LCC.AArch64.Archi
import LCC.Common.AST

namespace LCC.AArch64

open Typ

/-- AArch64 and the shared AST agree on 64-bit pointer representation. -/
theorem ptr_type : Tptr = .Tlong := rfl
theorem ptr_chunk : Mptr = .Mint64 := rfl

abbrev Amount32 := { n : Int32 // n.toNat < 32 }
abbrev Amount64 := { n : Int32 // n.toNat < 64 }

def mk_amount32 (n : Int32) : Amount32 :=
  ⟨n.setWidth 5 |>.setWidth 32, by simp [BitVec.toNat_setWidth]; omega⟩
def mk_amount64 (n : Int32) : Amount64 :=
  ⟨n.setWidth 6 |>.setWidth 32, by simp [BitVec.toNat_setWidth]; omega⟩

theorem mk_amount32_eq (n : Int32) (h : n.toNat < 32) :
    (mk_amount32 n).val = n := by
  apply BitVec.eq_of_toNat_eq
  simp [mk_amount32, BitVec.toNat_setWidth]; omega

theorem mk_amount64_eq (n : Int32) (h : n.toNat < 64) :
    (mk_amount64 n).val = n := by
  apply BitVec.eq_of_toNat_eq
  simp [mk_amount64, BitVec.toNat_setWidth]; omega

inductive Shift where
  | Slsl
  | Slsr
  | Sasr
  | Sror
  deriving DecidableEq

inductive Extension where
  | Xsgn32
  | Xuns32
  deriving DecidableEq

inductive Condition where
  | Ccomp (c : Comparison)
  | Ccompu (c : Comparison)
  | Ccompimm (c : Comparison) (n : Int32)
  | Ccompuimm (c : Comparison) (n : Int32)
  | Ccompshift (c : Comparison) (s : Shift) (a : Amount32)
  | Ccompushift (c : Comparison) (s : Shift) (a : Amount32)
  | Cmaskzero (n : Int32)
  | Cmasknotzero (n : Int32)
  | Ccompl (c : Comparison)
  | Ccomplu (c : Comparison)
  | Ccomplimm (c : Comparison) (n : Int64)
  | Ccompluimm (c : Comparison) (n : Int64)
  | Ccomplshift (c : Comparison) (s : Shift) (a : Amount64)
  | Ccomplushift (c : Comparison) (s : Shift) (a : Amount64)
  | Cmasklzero (n : Int64)
  | Cmasklnotzero (n : Int64)
  | Ccompf (c : Comparison)
  | Cnotcompf (c : Comparison)
  | Ccompfzero (c : Comparison)
  | Cnotcompfzero (c : Comparison)
  | Ccompfs (c : Comparison)
  | Cnotcompfs (c : Comparison)
  | Ccompfszero (c : Comparison)
  | Cnotcompfszero (c : Comparison)
  deriving DecidableEq

inductive Operation where
  | Omove
  | Ointconst (n : Int32)
  | Olongconst (n : Int64)
  | Ofloatconst (n : Float)
  | Osingleconst (n : Float32')
  | Oaddrsymbol (id : Ident) (ofs : Ptrofs)
  | Oaddrstack (ofs : Ptrofs)
  | Oshift (s : Shift) (a : Amount32)
  | Oadd
  | Oaddshift (s : Shift) (a : Amount32)
  | Oaddimm (n : Int32)
  | Oneg
  | Onegshift (s : Shift) (a : Amount32)
  | Osub
  | Osubshift (s : Shift) (a : Amount32)
  | Omul
  | Omuladd
  | Omulsub
  | Odiv
  | Odivu
  | Oand
  | Oandshift (s : Shift) (a : Amount32)
  | Oandimm (n : Int32)
  | Oor
  | Oorshift (s : Shift) (a : Amount32)
  | Oorimm (n : Int32)
  | Oxor
  | Oxorshift (s : Shift) (a : Amount32)
  | Oxorimm (n : Int32)
  | Onot
  | Onotshift (s : Shift) (a : Amount32)
  | Obic
  | Obicshift (s : Shift) (a : Amount32)
  | Oorn
  | Oornshift (s : Shift) (a : Amount32)
  | Oeqv
  | Oeqvshift (s : Shift) (a : Amount32)
  | Oshl
  | Oshr
  | Oshru
  | Oshrximm (n : Int32)
  | Ozext (s : Int)
  | Osext (s : Int)
  | Oshlzext (s : Int) (a : Amount32)
  | Oshlsext (s : Int) (a : Amount32)
  | Ozextshr (a : Amount32) (s : Int)
  | Osextshr (a : Amount32) (s : Int)
  | Oshiftl (s : Shift) (a : Amount64)
  | Oextend (x : Extension) (a : Amount64)
  | Omakelong
  | Olowlong
  | Ohighlong
  | Oaddl
  | Oaddlshift (s : Shift) (a : Amount64)
  | Oaddlext (x : Extension) (a : Amount64)
  | Oaddlimm (n : Int64)
  | Onegl
  | Oneglshift (s : Shift) (a : Amount64)
  | Osubl
  | Osublshift (s : Shift) (a : Amount64)
  | Osublext (x : Extension) (a : Amount64)
  | Omull
  | Omulladd
  | Omullsub
  | Omullhs
  | Omullhu
  | Odivl
  | Odivlu
  | Oandl
  | Oandlshift (s : Shift) (a : Amount64)
  | Oandlimm (n : Int64)
  | Oorl
  | Oorlshift (s : Shift) (a : Amount64)
  | Oorlimm (n : Int64)
  | Oxorl
  | Oxorlshift (s : Shift) (a : Amount64)
  | Oxorlimm (n : Int64)
  | Onotl
  | Onotlshift (s : Shift) (a : Amount64)
  | Obicl
  | Obiclshift (s : Shift) (a : Amount64)
  | Oornl
  | Oornlshift (s : Shift) (a : Amount64)
  | Oeqvl
  | Oeqvlshift (s : Shift) (a : Amount64)
  | Oshll
  | Oshrl
  | Oshrlu
  | Oshrlximm (n : Int32)
  | Ozextl (s : Int)
  | Osextl (s : Int)
  | Oshllzext (s : Int) (a : Amount64)
  | Oshllsext (s : Int) (a : Amount64)
  | Ozextshrl (a : Amount64) (s : Int)
  | Osextshrl (a : Amount64) (s : Int)
  | Onegf
  | Oabsf
  | Oaddf
  | Osubf
  | Omulf
  | Odivf
  | Onegfs
  | Oabsfs
  | Oaddfs
  | Osubfs
  | Omulfs
  | Odivfs
  | Osingleoffloat
  | Ofloatofsingle
  | Ointoffloat
  | Ointuoffloat
  | Ofloatofint
  | Ofloatofintu
  | Ointofsingle
  | Ointuofsingle
  | Osingleofint
  | Osingleofintu
  | Olongoffloat
  | Olonguoffloat
  | Ofloatoflong
  | Ofloatoflongu
  | Olongofsingle
  | Olonguofsingle
  | Osingleoflong
  | Osingleoflongu
  | Ocmp (cond : Condition)
  | Osel (cond : Condition) (ty : Typ)
  deriving DecidableEq

inductive Addressing where
  | Aindexed (ofs : Int64)
  | Aindexed2
  | Aindexed2shift (a : Amount64)
  | Aindexed2ext (x : Extension) (a : Amount64)
  | Aglobal (id : Ident) (ofs : Ptrofs)
  | Ainstack (ofs : Ptrofs)
  deriving DecidableEq

def beq_operation (x y : Operation) : Bool := decide (x = y)

def type_of_condition : Condition → List Typ
  | .Ccomp _ => [Tint, Tint]
  | .Ccompu _ => [Tint, Tint]
  | .Ccompimm _ _ => [Tint]
  | .Ccompuimm _ _ => [Tint]
  | .Ccompshift _ _ _ => [Tint, Tint]
  | .Ccompushift _ _ _ => [Tint, Tint]
  | .Cmaskzero _ => [Tint]
  | .Cmasknotzero _ => [Tint]
  | .Ccompl _ => [Tlong, Tlong]
  | .Ccomplu _ => [Tlong, Tlong]
  | .Ccomplimm _ _ => [Tlong]
  | .Ccompluimm _ _ => [Tlong]
  | .Ccomplshift _ _ _ => [Tlong, Tlong]
  | .Ccomplushift _ _ _ => [Tlong, Tlong]
  | .Cmasklzero _ => [Tlong]
  | .Cmasklnotzero _ => [Tlong]
  | .Ccompf _ => [Tfloat, Tfloat]
  | .Cnotcompf _ => [Tfloat, Tfloat]
  | .Ccompfzero _ => [Tfloat]
  | .Cnotcompfzero _ => [Tfloat]
  | .Ccompfs _ => [Tsingle, Tsingle]
  | .Cnotcompfs _ => [Tsingle, Tsingle]
  | .Ccompfszero _ => [Tsingle]
  | .Cnotcompfszero _ => [Tsingle]

def type_of_operation : Operation → List Typ × Typ
  | .Omove => ([], Tint)
  | .Ointconst _ => ([], Tint)
  | .Olongconst _ => ([], Tlong)
  | .Ofloatconst _ => ([], Tfloat)
  | .Osingleconst _ => ([], Tsingle)
  | .Oaddrsymbol _ _ => ([], Tptr)
  | .Oaddrstack _ => ([], Tptr)
  | .Oshift _ _ => ([Tint], Tint)
  | .Oadd => ([Tint, Tint], Tint)
  | .Oaddshift _ _ => ([Tint, Tint], Tint)
  | .Oaddimm _ => ([Tint], Tint)
  | .Oneg => ([Tint], Tint)
  | .Onegshift _ _ => ([Tint], Tint)
  | .Osub => ([Tint, Tint], Tint)
  | .Osubshift _ _ => ([Tint, Tint], Tint)
  | .Omul => ([Tint, Tint], Tint)
  | .Omuladd => ([Tint, Tint, Tint], Tint)
  | .Omulsub => ([Tint, Tint, Tint], Tint)
  | .Odiv => ([Tint, Tint], Tint)
  | .Odivu => ([Tint, Tint], Tint)
  | .Oand => ([Tint, Tint], Tint)
  | .Oandshift _ _ => ([Tint, Tint], Tint)
  | .Oandimm _ => ([Tint], Tint)
  | .Oor => ([Tint, Tint], Tint)
  | .Oorshift _ _ => ([Tint, Tint], Tint)
  | .Oorimm _ => ([Tint], Tint)
  | .Oxor => ([Tint, Tint], Tint)
  | .Oxorshift _ _ => ([Tint, Tint], Tint)
  | .Oxorimm _ => ([Tint], Tint)
  | .Onot => ([Tint], Tint)
  | .Onotshift _ _ => ([Tint], Tint)
  | .Obic => ([Tint, Tint], Tint)
  | .Obicshift _ _ => ([Tint, Tint], Tint)
  | .Oorn => ([Tint, Tint], Tint)
  | .Oornshift _ _ => ([Tint, Tint], Tint)
  | .Oeqv => ([Tint, Tint], Tint)
  | .Oeqvshift _ _ => ([Tint, Tint], Tint)
  | .Oshl => ([Tint, Tint], Tint)
  | .Oshr => ([Tint, Tint], Tint)
  | .Oshru => ([Tint, Tint], Tint)
  | .Oshrximm _ => ([Tint], Tint)
  | .Ozext _ => ([Tint], Tint)
  | .Osext _ => ([Tint], Tint)
  | .Oshlzext _ _ => ([Tint], Tint)
  | .Oshlsext _ _ => ([Tint], Tint)
  | .Ozextshr _ _ => ([Tint], Tint)
  | .Osextshr _ _ => ([Tint], Tint)
  | .Oshiftl _ _ => ([Tlong], Tlong)
  | .Oextend _ _ => ([Tint], Tlong)
  | .Omakelong => ([Tint, Tint], Tlong)
  | .Olowlong => ([Tlong], Tint)
  | .Ohighlong => ([Tlong], Tint)
  | .Oaddl => ([Tlong, Tlong], Tlong)
  | .Oaddlshift _ _ => ([Tlong, Tlong], Tlong)
  | .Oaddlext _ _ => ([Tlong, Tint], Tlong)
  | .Oaddlimm _ => ([Tlong], Tlong)
  | .Onegl => ([Tlong], Tlong)
  | .Oneglshift _ _ => ([Tlong], Tlong)
  | .Osubl => ([Tlong, Tlong], Tlong)
  | .Osublshift _ _ => ([Tlong, Tlong], Tlong)
  | .Osublext _ _ => ([Tlong, Tint], Tlong)
  | .Omull => ([Tlong, Tlong], Tlong)
  | .Omulladd => ([Tlong, Tlong, Tlong], Tlong)
  | .Omullsub => ([Tlong, Tlong, Tlong], Tlong)
  | .Omullhs => ([Tlong, Tlong], Tlong)
  | .Omullhu => ([Tlong, Tlong], Tlong)
  | .Odivl => ([Tlong, Tlong], Tlong)
  | .Odivlu => ([Tlong, Tlong], Tlong)
  | .Oandl => ([Tlong, Tlong], Tlong)
  | .Oandlshift _ _ => ([Tlong, Tlong], Tlong)
  | .Oandlimm _ => ([Tlong], Tlong)
  | .Oorl => ([Tlong, Tlong], Tlong)
  | .Oorlshift _ _ => ([Tlong, Tlong], Tlong)
  | .Oorlimm _ => ([Tlong], Tlong)
  | .Oxorl => ([Tlong, Tlong], Tlong)
  | .Oxorlshift _ _ => ([Tlong, Tlong], Tlong)
  | .Oxorlimm _ => ([Tlong], Tlong)
  | .Onotl => ([Tlong], Tlong)
  | .Onotlshift _ _ => ([Tlong], Tlong)
  | .Obicl => ([Tlong, Tlong], Tlong)
  | .Obiclshift _ _ => ([Tlong, Tlong], Tlong)
  | .Oornl => ([Tlong, Tlong], Tlong)
  | .Oornlshift _ _ => ([Tlong, Tlong], Tlong)
  | .Oeqvl => ([Tlong, Tlong], Tlong)
  | .Oeqvlshift _ _ => ([Tlong, Tlong], Tlong)
  | .Oshll => ([Tlong, Tint], Tlong)
  | .Oshrl => ([Tlong, Tint], Tlong)
  | .Oshrlu => ([Tlong, Tint], Tlong)
  | .Oshrlximm _ => ([Tlong], Tlong)
  | .Ozextl _ => ([Tlong], Tlong)
  | .Osextl _ => ([Tlong], Tlong)
  | .Oshllzext _ _ => ([Tlong], Tlong)
  | .Oshllsext _ _ => ([Tlong], Tlong)
  | .Ozextshrl _ _ => ([Tlong], Tlong)
  | .Osextshrl _ _ => ([Tlong], Tlong)
  | .Onegf => ([Tfloat], Tfloat)
  | .Oabsf => ([Tfloat], Tfloat)
  | .Oaddf => ([Tfloat, Tfloat], Tfloat)
  | .Osubf => ([Tfloat, Tfloat], Tfloat)
  | .Omulf => ([Tfloat, Tfloat], Tfloat)
  | .Odivf => ([Tfloat, Tfloat], Tfloat)
  | .Onegfs => ([Tsingle], Tsingle)
  | .Oabsfs => ([Tsingle], Tsingle)
  | .Oaddfs => ([Tsingle, Tsingle], Tsingle)
  | .Osubfs => ([Tsingle, Tsingle], Tsingle)
  | .Omulfs => ([Tsingle, Tsingle], Tsingle)
  | .Odivfs => ([Tsingle, Tsingle], Tsingle)
  | .Osingleoffloat => ([Tfloat], Tsingle)
  | .Ofloatofsingle => ([Tsingle], Tfloat)
  | .Ointoffloat => ([Tfloat], Tint)
  | .Ointuoffloat => ([Tfloat], Tint)
  | .Ofloatofint => ([Tint], Tfloat)
  | .Ofloatofintu => ([Tint], Tfloat)
  | .Ointofsingle => ([Tsingle], Tint)
  | .Ointuofsingle => ([Tsingle], Tint)
  | .Osingleofint => ([Tint], Tsingle)
  | .Osingleofintu => ([Tint], Tsingle)
  | .Olongoffloat => ([Tfloat], Tlong)
  | .Olonguoffloat => ([Tfloat], Tlong)
  | .Ofloatoflong => ([Tlong], Tfloat)
  | .Ofloatoflongu => ([Tlong], Tfloat)
  | .Olongofsingle => ([Tsingle], Tlong)
  | .Olonguofsingle => ([Tsingle], Tlong)
  | .Osingleoflong => ([Tlong], Tsingle)
  | .Osingleoflongu => ([Tlong], Tsingle)
  | .Ocmp c => (type_of_condition c, Tint)
  | .Osel c ty => (ty :: ty :: type_of_condition c, ty)

def type_of_addressing : Addressing → List Typ
  | .Aindexed _ => [Tptr]
  | .Aindexed2 => [Tptr, Tlong]
  | .Aindexed2shift _ => [Tptr, Tlong]
  | .Aindexed2ext _ _ => [Tptr, Tint]
  | .Aglobal _ _ => []
  | .Ainstack _ => []

def negate_condition : Condition → Condition
  | .Ccomp c => .Ccomp (negateComparison c)
  | .Ccompu c => .Ccompu (negateComparison c)
  | .Ccompimm c n => .Ccompimm (negateComparison c) n
  | .Ccompuimm c n => .Ccompuimm (negateComparison c) n
  | .Ccompshift c s a => .Ccompshift (negateComparison c) s a
  | .Ccompushift c s a => .Ccompushift (negateComparison c) s a
  | .Cmaskzero n => .Cmasknotzero n
  | .Cmasknotzero n => .Cmaskzero n
  | .Ccompl c => .Ccompl (negateComparison c)
  | .Ccomplu c => .Ccomplu (negateComparison c)
  | .Ccomplimm c n => .Ccomplimm (negateComparison c) n
  | .Ccompluimm c n => .Ccompluimm (negateComparison c) n
  | .Ccomplshift c s a => .Ccomplshift (negateComparison c) s a
  | .Ccomplushift c s a => .Ccomplushift (negateComparison c) s a
  | .Cmasklzero n => .Cmasklnotzero n
  | .Cmasklnotzero n => .Cmasklzero n
  | .Ccompf c => .Cnotcompf c
  | .Cnotcompf c => .Ccompf c
  | .Ccompfzero c => .Cnotcompfzero c
  | .Cnotcompfzero c => .Ccompfzero c
  | .Ccompfs c => .Cnotcompfs c
  | .Cnotcompfs c => .Ccompfs c
  | .Ccompfszero c => .Cnotcompfszero c
  | .Cnotcompfszero c => .Ccompfszero c

def is_move_operation {α : Type} : Operation → List α → Option α
  | .Omove, [a] => some a
  | _, _ => none

theorem is_move_operation_correct {α : Type} {op : Operation} {args : List α} {a : α}
    (h : is_move_operation op args = some a) : op = .Omove ∧ args = [a] := by
  unfold is_move_operation at h
  split at h <;> simp_all

def shift_stack_addressing (delta : Int) : Addressing → Addressing
  | .Ainstack ofs => .Ainstack (I64.add ofs (I64.repr delta))
  | addr => addr

def shift_stack_operation (delta : Int) : Operation → Operation
  | .Oaddrstack ofs => .Oaddrstack (I64.add ofs (I64.repr delta))
  | op => op

theorem type_shift_stack_addressing (d : Int) (a : Addressing) :
    type_of_addressing (shift_stack_addressing d a) = type_of_addressing a := by
  cases a <;> rfl

theorem type_shift_stack_operation (d : Int) (op : Operation) :
    type_of_operation (shift_stack_operation d op) = type_of_operation op := by
  unfold shift_stack_operation
  split <;> rfl

def offset_addressing (a : Addressing) (d : Int) : Option Addressing :=
  match a with
  | .Aindexed n => some (.Aindexed (I64.add n (I64.repr d)))
  | .Aglobal s n => some (.Aglobal s (I64.add n (I64.repr d)))
  | .Ainstack n => some (.Ainstack (I64.add n (I64.repr d)))
  | _ => none

def is_trivial_op : Operation → Bool
  | .Omove | .Oaddrstack _ => true
  | .Ointconst n => I32.sign_ext 16 n == n
  | .Olongconst n => I64.sign_ext 16 n == n
  | _ => false

def cond_depends_on_memory : Condition → Bool
  | .Ccomplu _ | .Ccompluimm _ _ | .Ccomplushift _ _ _ => true
  | _ => false

def op_depends_on_memory : Operation → Bool
  | .Ocmp c | .Osel c _ => cond_depends_on_memory c
  | _ => false

def globals_addressing : Addressing → List Ident
  | .Aglobal s _ => [s]
  | _ => []

def globals_operation : Operation → List Ident
  | .Oaddrsymbol s _ => [s]
  | _ => []

def builtin_arg_ok_1 {α : Type} (ba : BuiltinArg α) (c : BuiltinArgConstraint) : Bool :=
  match c, ba with
  | .OK_all, _ => true
  | .OK_const, .BA_int _ | .OK_const, .BA_long _
  | .OK_const, .BA_float _ | .OK_const, .BA_single _ => true
  | .OK_addrstack, .BA_addrstack _ | .OK_addressing, .BA_addrstack _ => true
  | .OK_addressing, .BA_addptr (.BA _) (.BA_int _)
  | .OK_addressing, .BA_addptr (.BA _) (.BA_long _) => true
  | _, _ => false

def builtin_arg_ok {α : Type} (ba : BuiltinArg α) (c : BuiltinArgConstraint) : Bool :=
  match ba with
  | .BA _ | .BA_splitlong (.BA _) (.BA _) => true
  | _ => builtin_arg_ok_1 ba c

end LCC.AArch64
