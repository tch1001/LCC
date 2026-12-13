/-
  LCC — port of the syntax and static typing tables from powerpc/Op.v.
  Symbol and stack offsets are PowerPC pointer offsets, including on e5500.
-/
import LCC.PowerPC.Archi

namespace LCC.PowerPC

inductive Condition where
  | Ccomp : Comparison → Condition
  | Ccompu : Comparison → Condition
  | Ccompimm : Comparison → Int32 → Condition
  | Ccompuimm : Comparison → Int32 → Condition
  | Ccompf : Comparison → Condition
  | Cnotcompf : Comparison → Condition
  | Cmaskzero : Int32 → Condition
  | Cmasknotzero : Int32 → Condition
  | Ccompl : Comparison → Condition
  | Ccomplu : Comparison → Condition
  | Ccomplimm : Comparison → Int64 → Condition
  | Ccompluimm : Comparison → Int64 → Condition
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
  | Oaddimm : Int32 → Operation
  | Oaddsymbol : Ident → Ptrofs → Operation
  | Osub
  | Osubimm : Int32 → Operation
  | Omul
  | Omulimm : Int32 → Operation
  | Omulhs
  | Omulhu
  | Odiv
  | Odivu
  | Oand
  | Oandimm : Int32 → Operation
  | Oor
  | Oorimm : Int32 → Operation
  | Oxor
  | Oxorimm : Int32 → Operation
  | Onot
  | Onand
  | Onor
  | Onxor
  | Oandc
  | Oorc
  | Oshl
  | Oshr
  | Oshrimm : Int32 → Operation
  | Oshrximm : Int32 → Operation
  | Oshru
  | Orolm : Int32 → Int32 → Operation
  | Oroli : Int32 → Int32 → Operation
  | Olongconst : Int64 → Operation
  | Ocast32signed
  | Ocast32unsigned
  | Oaddl
  | Oaddlimm : Int64 → Operation
  | Osubl
  | Onegl
  | Omull
  | Omullhs
  | Omullhu
  | Odivl
  | Odivlu
  | Oandl
  | Oandlimm : Int64 → Operation
  | Oorl
  | Oorlimm : Int64 → Operation
  | Oxorl
  | Oxorlimm : Int64 → Operation
  | Onotl
  | Oshll
  | Oshrl
  | Oshrlimm : Int32 → Operation
  | Oshrxlimm : Int32 → Operation
  | Oshrlu
  | Orolml : Int32 → Int64 → Operation
  | Olongoffloat
  | Ofloatoflong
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
  | Ofloatofwords
  | Omakelong
  | Olowlong
  | Ohighlong
  | Ocmp : Condition → Operation
  | Osel : Condition → Typ → Operation
  deriving DecidableEq, Repr

inductive Addressing where
  | Aindexed : Int32 → Addressing
  | Aindexed2
  | Aglobal : Ident → Ptrofs → Addressing
  | Abased : Ident → Ptrofs → Addressing
  | Ainstack : Ptrofs → Addressing
  deriving DecidableEq, Repr

open Typ

def type_of_condition : Condition → List Typ
  | .Ccomp _ => [Tint, Tint]
  | .Ccompu _ => [Tint, Tint]
  | .Ccompimm _ _ => [Tint]
  | .Ccompuimm _ _ => [Tint]
  | .Ccompf _ => [Tfloat, Tfloat]
  | .Cnotcompf _ => [Tfloat, Tfloat]
  | .Cmaskzero _ => [Tint]
  | .Cmasknotzero _ => [Tint]
  | .Ccompl _ => [Tlong, Tlong]
  | .Ccomplu _ => [Tlong, Tlong]
  | .Ccomplimm _ _ => [Tlong]
  | .Ccompluimm _ _ => [Tlong]

def type_of_operation : Operation → List Typ × Typ
  | .Omove => ([], Tint)
  | .Ointconst _ => ([], Tint)
  | .Ofloatconst _ => ([], Tfloat)
  | .Osingleconst _ => ([], Tsingle)
  | .Oaddrsymbol _ _ => ([], Tint)
  | .Oaddrstack _ => ([], Tint)
  | .Ocast8signed => ([Tint], Tint)
  | .Ocast16signed => ([Tint], Tint)
  | .Oadd => ([Tint, Tint], Tint)
  | .Oaddimm _ => ([Tint], Tint)
  | .Oaddsymbol _ _ => ([Tint], Tint)
  | .Osub => ([Tint, Tint], Tint)
  | .Osubimm _ => ([Tint], Tint)
  | .Omul => ([Tint, Tint], Tint)
  | .Omulimm _ => ([Tint], Tint)
  | .Omulhs => ([Tint, Tint], Tint)
  | .Omulhu => ([Tint, Tint], Tint)
  | .Odiv => ([Tint, Tint], Tint)
  | .Odivu => ([Tint, Tint], Tint)
  | .Oand => ([Tint, Tint], Tint)
  | .Oandimm _ => ([Tint], Tint)
  | .Oor => ([Tint, Tint], Tint)
  | .Oorimm _ => ([Tint], Tint)
  | .Oxor => ([Tint, Tint], Tint)
  | .Oxorimm _ => ([Tint], Tint)
  | .Onot => ([Tint], Tint)
  | .Onand => ([Tint, Tint], Tint)
  | .Onor => ([Tint, Tint], Tint)
  | .Onxor => ([Tint, Tint], Tint)
  | .Oandc => ([Tint, Tint], Tint)
  | .Oorc => ([Tint, Tint], Tint)
  | .Oshl => ([Tint, Tint], Tint)
  | .Oshr => ([Tint, Tint], Tint)
  | .Oshrimm _ => ([Tint], Tint)
  | .Oshrximm _ => ([Tint], Tint)
  | .Oshru => ([Tint, Tint], Tint)
  | .Orolm _ _ => ([Tint], Tint)
  | .Oroli _ _ => ([Tint, Tint], Tint)
  | .Olongconst _ => ([], Tlong)
  | .Ocast32signed => ([Tint], Tlong)
  | .Ocast32unsigned => ([Tint], Tlong)
  | .Oaddl => ([Tlong, Tlong], Tlong)
  | .Oaddlimm _ => ([Tlong], Tlong)
  | .Osubl => ([Tlong, Tlong], Tlong)
  | .Onegl => ([Tlong], Tlong)
  | .Omull => ([Tlong, Tlong], Tlong)
  | .Omullhs => ([Tlong, Tlong], Tlong)
  | .Omullhu => ([Tlong, Tlong], Tlong)
  | .Odivl => ([Tlong, Tlong], Tlong)
  | .Odivlu => ([Tlong, Tlong], Tlong)
  | .Oandl => ([Tlong, Tlong], Tlong)
  | .Oandlimm _ => ([Tlong], Tlong)
  | .Oorl => ([Tlong, Tlong], Tlong)
  | .Oorlimm _ => ([Tlong], Tlong)
  | .Oxorl => ([Tlong, Tlong], Tlong)
  | .Oxorlimm _ => ([Tlong], Tlong)
  | .Onotl => ([Tlong], Tlong)
  | .Oshll => ([Tlong, Tint], Tlong)
  | .Oshrl => ([Tlong, Tint], Tlong)
  | .Oshrlimm _ => ([Tlong], Tlong)
  | .Oshrxlimm _ => ([Tlong], Tlong)
  | .Oshrlu => ([Tlong, Tint], Tlong)
  | .Orolml _ _ => ([Tlong], Tlong)
  | .Olongoffloat => ([Tfloat], Tlong)
  | .Ofloatoflong => ([Tlong], Tfloat)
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
  | .Ofloatofwords => ([Tint, Tint], Tfloat)
  | .Omakelong => ([Tint, Tint], Tlong)
  | .Olowlong => ([Tlong], Tint)
  | .Ohighlong => ([Tlong], Tint)
  | .Ocmp c => (type_of_condition c, Tint)
  | .Osel c ty => (ty :: ty :: type_of_condition c, ty)

def type_of_addressing : Addressing → List Typ
  | .Aindexed _ => [Tint]
  | .Aindexed2 => [Tint, Tint]
  | .Aglobal _ _ => []
  | .Abased _ _ => [Tint]
  | .Ainstack _ => []

end LCC.PowerPC
