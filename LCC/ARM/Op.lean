/-
  CompCert arm/Op.v. The generic AST's signatures, scalar types, floating
  formats, and register pairs are representation-independent. Its pointer
  offsets and Xptr projection are specialized to x86-64, so use ARM's here.
-/
import LCC.Common.AST

namespace LCC.ARM

abbrev Ptrofs := Int32
def Tptr : Typ := .Tint
def Mptr : MemoryChunk := .Mint32

def proj_xtype : Xtype → Typ
  | .Xptr => .Tint
  | t => LCC.proj_xtype t

def proj_sig_args (s : Signature) := s.sig_args.map proj_xtype
def proj_sig_res (s : Signature) := proj_xtype s.sig_res

theorem proj_inj_type (t : Typ) : proj_xtype (inj_type t) = t := by cases t <;> rfl

def ef_sig : ExternalFunction → Signature
  | .EF_malloc => ⟨[.Xint], .Xptr, cc_default⟩
  | ef => LCC.ef_sig ef

structure ShiftAmount where
  s_amount : Int32
  s_range : I32.ltu s_amount I32.iwordsize = true
  deriving DecidableEq, Repr

def mk_shift_amount (n : Int32) : ShiftAmount :=
  ⟨I32.modu n I32.iwordsize, by
    simp only [I32.modu, I32.ltu, BitVec.ult_eq_decide, decide_eq_true_eq,
      BitVec.toNat_umod]
    exact Nat.mod_lt _ (by decide)⟩

theorem mk_shift_amount_eq (n : Int32) (h : I32.ltu n I32.iwordsize = true) :
    (mk_shift_amount n).s_amount = n := by
  apply BitVec.eq_of_toNat_eq
  simp only [mk_shift_amount, I32.modu, BitVec.toNat_umod]
  exact Nat.mod_eq_of_lt (by simpa only [I32.ltu, BitVec.ult_eq_decide, decide_eq_true_eq] using h)

inductive Shift where
  | Slsl : ShiftAmount → Shift
  | Slsr : ShiftAmount → Shift
  | Sasr : ShiftAmount → Shift
  | Sror : ShiftAmount → Shift
  deriving DecidableEq, Repr

inductive Condition where
  | Ccomp : Comparison → Condition
  | Ccompu : Comparison → Condition
  | Ccompshift : Comparison → Shift → Condition
  | Ccompushift : Comparison → Shift → Condition
  | Ccompimm : Comparison → Int32 → Condition
  | Ccompuimm : Comparison → Int32 → Condition
  | Ccompf : Comparison → Condition
  | Cnotcompf : Comparison → Condition
  | Ccompfzero : Comparison → Condition
  | Cnotcompfzero : Comparison → Condition
  | Ccompfs : Comparison → Condition
  | Cnotcompfs : Comparison → Condition
  | Ccompfszero : Comparison → Condition
  | Cnotcompfszero : Comparison → Condition
  deriving DecidableEq, Repr

inductive Operation where
  | Omove
  | Ointconst : Int32 → Operation
  | Ofloatconst : Float → Operation
  | Osingleconst : Float32' → Operation
  | Oaddrsymbol : Ident → Ptrofs → Operation
  | Oaddrstack : Ptrofs → Operation
  | Ocast8signed
  | Ocast16signed
  | Oadd
  | Oaddshift : Shift → Operation
  | Oaddimm : Int32 → Operation
  | Osub
  | Osubshift : Shift → Operation
  | Orsubshift : Shift → Operation
  | Orsubimm : Int32 → Operation
  | Omul
  | Omla
  | Omulhs
  | Omulhu
  | Odiv
  | Odivu
  | Oand
  | Oandshift : Shift → Operation
  | Oandimm : Int32 → Operation
  | Oor
  | Oorshift : Shift → Operation
  | Oorimm : Int32 → Operation
  | Oxor
  | Oxorshift : Shift → Operation
  | Oxorimm : Int32 → Operation
  | Obic
  | Obicshift : Shift → Operation
  | Onot
  | Onotshift : Shift → Operation
  | Oshl
  | Oshr
  | Oshru
  | Oshift : Shift → Operation
  | Oshrximm : Int32 → Operation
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
  | Omakelong
  | Olowlong
  | Ohighlong
  | Ocmp : Condition → Operation
  | Osel : Condition → Typ → Operation
  deriving DecidableEq, Repr

inductive Addressing where
  | Aindexed : Int32 → Addressing
  | Aindexed2
  | Aindexed2shift : Shift → Addressing
  | Ainstack : Ptrofs → Addressing
  deriving DecidableEq, Repr

open Typ

def type_of_condition : Condition → List Typ
  | .Ccomp _ | .Ccompu _ | .Ccompshift .. | .Ccompushift .. => [Tint, Tint]
  | .Ccompimm .. | .Ccompuimm .. => [Tint]
  | .Ccompf _ | .Cnotcompf _ => [Tfloat, Tfloat]
  | .Ccompfzero _ | .Cnotcompfzero _ => [Tfloat]
  | .Ccompfs _ | .Cnotcompfs _ => [Tsingle, Tsingle]
  | .Ccompfszero _ | .Cnotcompfszero _ => [Tsingle]

def type_of_operation : Operation → List Typ × Typ
  | .Omove | .Ointconst _ | .Oaddrsymbol .. | .Oaddrstack _ => ([], Tint)
  | .Ofloatconst _ => ([], Tfloat)
  | .Osingleconst _ => ([], Tsingle)
  | .Ocast8signed | .Ocast16signed | .Oaddimm _ | .Orsubimm _ | .Oandimm _
  | .Oorimm _ | .Oxorimm _ | .Onot | .Onotshift _ | .Oshift _ | .Oshrximm _ =>
      ([Tint], Tint)
  | .Oadd | .Oaddshift _ | .Osub | .Osubshift _ | .Orsubshift _
  | .Omul | .Omulhs | .Omulhu | .Odiv | .Odivu | .Oand | .Oandshift _
  | .Oor | .Oorshift _ | .Oxor | .Oxorshift _ | .Obic | .Obicshift _
  | .Oshl | .Oshr | .Oshru => ([Tint, Tint], Tint)
  | .Omla => ([Tint, Tint, Tint], Tint)
  | .Onegf | .Oabsf => ([Tfloat], Tfloat)
  | .Oaddf | .Osubf | .Omulf | .Odivf => ([Tfloat, Tfloat], Tfloat)
  | .Onegfs | .Oabsfs => ([Tsingle], Tsingle)
  | .Oaddfs | .Osubfs | .Omulfs | .Odivfs => ([Tsingle, Tsingle], Tsingle)
  | .Osingleoffloat => ([Tfloat], Tsingle)
  | .Ofloatofsingle => ([Tsingle], Tfloat)
  | .Ointoffloat | .Ointuoffloat => ([Tfloat], Tint)
  | .Ofloatofint | .Ofloatofintu => ([Tint], Tfloat)
  | .Ointofsingle | .Ointuofsingle => ([Tsingle], Tint)
  | .Osingleofint | .Osingleofintu => ([Tint], Tsingle)
  | .Omakelong => ([Tint, Tint], Tlong)
  | .Olowlong | .Ohighlong => ([Tlong], Tint)
  | .Ocmp c => (type_of_condition c, Tint)
  | .Osel c ty => (ty :: ty :: type_of_condition c, ty)

def type_of_addressing : Addressing → List Typ
  | .Aindexed _ => [Tint]
  | .Aindexed2 | .Aindexed2shift _ => [Tint, Tint]
  | .Ainstack _ => []

def is_move_operation {A : Type} : Operation → List A → Option A
  | .Omove, [arg] => some arg
  | _, _ => none

theorem is_move_operation_correct {A : Type} (op : Operation) (args : List A) (a : A)
    (h : is_move_operation op args = some a) : op = .Omove ∧ args = [a] := by
  unfold is_move_operation at h
  split at h <;> simp_all

def negate_condition : Condition → Condition
  | .Ccomp c => .Ccomp (negateComparison c)
  | .Ccompu c => .Ccompu (negateComparison c)
  | .Ccompshift c s => .Ccompshift (negateComparison c) s
  | .Ccompushift c s => .Ccompushift (negateComparison c) s
  | .Ccompimm c n => .Ccompimm (negateComparison c) n
  | .Ccompuimm c n => .Ccompuimm (negateComparison c) n
  | .Ccompf c => .Cnotcompf c
  | .Cnotcompf c => .Ccompf c
  | .Ccompfzero c => .Cnotcompfzero c
  | .Cnotcompfzero c => .Ccompfzero c
  | .Ccompfs c => .Cnotcompfs c
  | .Cnotcompfs c => .Ccompfs c
  | .Ccompfszero c => .Cnotcompfszero c
  | .Cnotcompfszero c => .Ccompfszero c

theorem negate_condition_involutive : ∀ c, negate_condition (negate_condition c) = c := by
  intro c
  have h : ∀ a, negateComparison (negateComparison a) = a := by intro a; cases a <;> rfl
  cases c <;> simp [negate_condition, h]

def shift_stack_addressing (delta : Int) : Addressing → Addressing
  | .Ainstack ofs => .Ainstack (I32.add (I32.repr delta) ofs)
  | a => a

def shift_stack_operation (delta : Int) : Operation → Operation
  | .Oaddrstack ofs => .Oaddrstack (I32.add (I32.repr delta) ofs)
  | op => op

theorem type_shift_stack_addressing (d : Int) (a : Addressing) :
    type_of_addressing (shift_stack_addressing d a) = type_of_addressing a := by cases a <;> rfl

theorem type_shift_stack_operation (d : Int) (op : Operation) :
    type_of_operation (shift_stack_operation d op) = type_of_operation op := by cases op <;> rfl

def offset_addressing (a : Addressing) (delta : Int) : Option Addressing :=
  match a with
  | .Aindexed n => some (.Aindexed (I32.add n (I32.repr delta)))
  | .Ainstack n => some (.Ainstack (I32.add n (I32.repr delta)))
  | _ => none

def is_trivial_op : Operation → Bool
  | .Omove | .Ointconst _ | .Oaddrstack _ => true
  | _ => false

def condition_depends_on_memory : Condition → Bool
  | .Ccompu _ | .Ccompushift .. | .Ccompuimm .. => true
  | _ => false

def op_depends_on_memory : Operation → Bool
  | .Ocmp c | .Osel c _ => condition_depends_on_memory c
  | _ => false

def globals_operation : Operation → List Ident
  | .Oaddrsymbol id _ => [id]
  | _ => []

def globals_addressing (_ : Addressing) : List Ident := []

inductive BuiltinArg (A : Type u) : Type u where
  | BA (x : A)
  | BA_int (n : Int32)
  | BA_long (n : Int64)
  | BA_float (f : Float)
  | BA_single (f : Float32')
  | BA_loadstack (chunk : MemoryChunk) (ofs : Ptrofs)
  | BA_addrstack (ofs : Ptrofs)
  | BA_loadglobal (chunk : MemoryChunk) (id : Ident) (ofs : Ptrofs)
  | BA_addrglobal (id : Ident) (ofs : Ptrofs)
  | BA_splitlong (hi lo : BuiltinArg A)
  | BA_addptr (a1 a2 : BuiltinArg A)
  deriving DecidableEq, Repr


def builtin_arg_ok_1 {A : Type} (ba : BuiltinArg A) (c : BuiltinArgConstraint) : Bool :=
  match c, ba with
  | .OK_all, _ => true
  | .OK_const, .BA_int _ | .OK_const, .BA_long _ | .OK_const, .BA_float _
  | .OK_const, .BA_single _ => true
  | .OK_addrstack, .BA_addrstack _ | .OK_addressing, .BA_addrstack _
  | .OK_addressing, .BA_addptr (.BA _) (.BA_int _) => true
  | _, _ => false

def builtin_arg_ok {A : Type} (ba : BuiltinArg A) (c : BuiltinArgConstraint) : Bool :=
  match ba with
  | .BA _ | .BA_splitlong (.BA _) (.BA _) => true
  | _ => builtin_arg_ok_1 ba c

end LCC.ARM
