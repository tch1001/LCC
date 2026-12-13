/-
  The width-sensitive parts of Cop.classify_cast, Cop.classify_bool and
  Cshmgen. Keep C source types for classification and select the machine
  operations only after classification. Numeric helpers with no pointer or
  layout dependencies are those of LCC.Cshmgen.
-/
import LCC.Target.Signature
import LCC.Cfrontend.Cshmgen

namespace LCC.Target.Cshmgen

open Ctypes Cop LCC.Cshmgen
open LCC.Cminor (BinaryOperation)

def classifyCast (t : Target) (tfrom tto : Ctypes.type) : classify_cast_cases :=
  match tto, tfrom with
  | .Tvoid, _ => .cast_case_void
  | .Tint sz₂ si₂ _, .Tint _ _ _ =>
      match sz₂ with
      | .IBool => .cast_case_i2bool
      | .I32 =>
          if t.ptr64 then .cast_case_i2i sz₂ si₂
          else .cast_case_pointer
      | _ => .cast_case_i2i sz₂ si₂
  | .Tint sz₂ si₂ _, .Tlong _ _ =>
      if sz₂ = .IBool then .cast_case_l2bool else .cast_case_l2i sz₂ si₂
  | .Tint sz₂ si₂ _, .Tfloat .F64 _ =>
      if sz₂ = .IBool then .cast_case_f2bool else .cast_case_f2i sz₂ si₂
  | .Tint sz₂ si₂ _, .Tfloat .F32 _ =>
      if sz₂ = .IBool then .cast_case_s2bool else .cast_case_s2i sz₂ si₂
  | .Tint sz₂ si₂ _, .Tpointer _ _
  | .Tint sz₂ si₂ _, .Tarray _ _ _
  | .Tint sz₂ si₂ _, .Tfunction _ _ _ =>
      if t.ptr64 then
        if sz₂ = .IBool then .cast_case_l2bool else .cast_case_l2i sz₂ si₂
      else
        match sz₂ with
        | .IBool => .cast_case_i2bool
        | .I32 => .cast_case_pointer
        | _ => .cast_case_i2i sz₂ si₂
  | .Tlong _ _, .Tlong _ _ =>
      if t.ptr64 then .cast_case_pointer else .cast_case_l2l
  | .Tlong _ _, .Tint _ si₁ _ => .cast_case_i2l si₁
  | .Tlong si₂ _, .Tfloat .F64 _ => .cast_case_f2l si₂
  | .Tlong si₂ _, .Tfloat .F32 _ => .cast_case_s2l si₂
  | .Tlong si₂ _, .Tpointer _ _
  | .Tlong si₂ _, .Tarray _ _ _
  | .Tlong si₂ _, .Tfunction _ _ _ =>
      if t.ptr64 then .cast_case_pointer else .cast_case_i2l si₂
  | .Tfloat .F64 _, .Tint _ si₁ _ => .cast_case_i2f si₁
  | .Tfloat .F32 _, .Tint _ si₁ _ => .cast_case_i2s si₁
  | .Tfloat .F64 _, .Tlong si₁ _ => .cast_case_l2f si₁
  | .Tfloat .F32 _, .Tlong si₁ _ => .cast_case_l2s si₁
  | .Tfloat .F64 _, .Tfloat .F64 _ => .cast_case_f2f
  | .Tfloat .F32 _, .Tfloat .F32 _ => .cast_case_s2s
  | .Tfloat .F64 _, .Tfloat .F32 _ => .cast_case_s2f
  | .Tfloat .F32 _, .Tfloat .F64 _ => .cast_case_f2s
  | .Tpointer _ _, .Tint _ si _ =>
      if t.ptr64 then .cast_case_i2l si else .cast_case_pointer
  | .Tpointer _ _, .Tlong _ _ =>
      if t.ptr64 then .cast_case_pointer else .cast_case_l2i .I32 .Unsigned
  | .Tpointer _ _, .Tpointer _ _
  | .Tpointer _ _, .Tarray _ _ _
  | .Tpointer _ _, .Tfunction _ _ _ => .cast_case_pointer
  | .Tstruct id₂ _, .Tstruct id₁ _ => .cast_case_struct id₁ id₂
  | .Tunion id₂ _, .Tunion id₁ _ => .cast_case_union id₁ id₂
  | _, _ => .cast_case_default

def classifyBool (t : Target) (ty : Ctypes.type) : classify_bool_cases :=
  match typeconv ty with
  | .Tint _ _ _ => .bool_case_i
  | .Tpointer _ _ => if t.ptr64 then .bool_case_l else .bool_case_i
  | .Tfloat .F64 _ => .bool_case_f
  | .Tfloat .F32 _ => .bool_case_s
  | .Tlong _ _ => .bool_case_l
  | _ => .bool_default

def firstBit (t : Target) (sz : intsize) (pos width : Int) : Int :=
  if t.big_endian then bitsize_carrier sz - pos - width else pos

def ptrConst (t : Target) (n : Int) : expr :=
  if t.ptr64 then make_longconst (I64.repr n) else make_intconst (I32.repr n)

def makeCast (t : Target) (fromTy toTy : Ctypes.type) (e : expr) : Res expr :=
  match classifyCast t fromTy toTy with
  | .cast_case_pointer => .ok e
  | .cast_case_i2i sz si => .ok (make_cast_int e sz si)
  | .cast_case_f2f | .cast_case_s2s | .cast_case_l2l => .ok e
  | .cast_case_f2s => .ok (make_singleoffloat e)
  | .cast_case_s2f => .ok (make_floatofsingle e)
  | .cast_case_i2f si => .ok (make_floatofint e si)
  | .cast_case_i2s si => .ok (make_singleofint e si)
  | .cast_case_f2i sz si => .ok (make_cast_int (make_intoffloat e si) sz si)
  | .cast_case_s2i sz si => .ok (make_cast_int (make_intofsingle e si) sz si)
  | .cast_case_i2l si => .ok (make_longofint e si)
  | .cast_case_l2i sz si => .ok (make_cast_int (.Eunop .Ointoflong e) sz si)
  | .cast_case_l2f si => .ok (make_floatoflong e si)
  | .cast_case_l2s si => .ok (make_singleoflong e si)
  | .cast_case_f2l si => .ok (make_longoffloat e si)
  | .cast_case_s2l si => .ok (make_longofsingle e si)
  | .cast_case_i2bool => .ok (make_cmpu_ne_zero e)
  | .cast_case_f2bool =>
      .ok (.Ebinop (.Ocmpf .Cne) e (make_floatconst Float.zero))
  | .cast_case_s2bool =>
      .ok (.Ebinop (.Ocmpfs .Cne) e (make_singleconst Float32'.zero))
  | .cast_case_l2bool =>
      .ok (.Ebinop (.Ocmplu .Cne) e (make_longconst I64.zero))
  | .cast_case_struct .. | .cast_case_union .. | .cast_case_void => .ok e
  | .cast_case_default => .error (msg "Cshmgen.make_cast")

def makeBoolean (t : Target) (e : expr) (ty : Ctypes.type) : expr :=
  match classifyBool t ty with
  | .bool_case_i => make_cmpu_ne_zero e
  | .bool_case_f => .Ebinop (.Ocmpf .Cne) e (make_floatconst Float.zero)
  | .bool_case_s => .Ebinop (.Ocmpfs .Cne) e (make_singleconst Float32'.zero)
  | .bool_case_l => .Ebinop (.Ocmplu .Cne) e (make_longconst I64.zero)
  | .bool_default => e

def makeNotBool (t : Target) (e : expr) (ty : Ctypes.type) : Res expr :=
  match classifyBool t ty with
  | .bool_case_i => .ok (.Ebinop (.Ocmpu .Ceq) e (make_intconst I32.zero))
  | .bool_case_f => .ok (.Ebinop (.Ocmpf .Ceq) e (make_floatconst Float.zero))
  | .bool_case_s =>
      .ok (.Ebinop (.Ocmpfs .Ceq) e (make_singleconst Float32'.zero))
  | .bool_case_l => .ok (.Ebinop (.Ocmplu .Ceq) e (make_longconst I64.zero))
  | .bool_default => .error (msg "Cshmgen.make_notbool")

def cmpPtr (t : Target) (c : Comparison) (e₁ e₂ : expr) : expr :=
  .Ebinop (if t.ptr64 then .Ocmplu c else .Ocmpu c) e₁ e₂

def makeCmp (t : Target) (c : Comparison) (e₁ : expr) (ty₁ : Ctypes.type)
    (e₂ : expr) (ty₂ : Ctypes.type) : Res expr :=
  match classify_cmp ty₁ ty₂ with
  | .cmp_case_pp => .ok (cmpPtr t c e₁ e₂)
  | .cmp_case_pi si =>
      .ok (cmpPtr t c e₁ (if t.ptr64 then make_longofint e₂ si else e₂))
  | .cmp_case_ip si =>
      .ok (cmpPtr t c (if t.ptr64 then make_longofint e₁ si else e₁) e₂)
  | .cmp_case_pl =>
      .ok (cmpPtr t c e₁ (if t.ptr64 then e₂ else .Eunop .Ointoflong e₂))
  | .cmp_case_lp =>
      .ok (cmpPtr t c (if t.ptr64 then e₁ else .Eunop .Ointoflong e₁) e₂)
  | .cmp_default =>
      make_binarith (.Ocmp c) (.Ocmpu c) (.Ocmpf c) (.Ocmpfs c)
        (.Ocmpl c) (.Ocmplu c) e₁ ty₁ e₂ ty₂

def translUnop (t : Target) (op : Cop.unary_operation) (a : expr) (ty : Ctypes.type) :
    Res expr :=
  match op with
  | .Onotbool => makeNotBool t a ty
  | .Onotint => make_notint a ty
  | .Oneg => make_neg a ty
  | .Oabsfloat => make_absfloat a ty

theorem classifyCast_built : classifyCast built = Cop.classify_cast := by
  funext a b
  rfl

theorem classifyBool_built : classifyBool built = Cop.classify_bool := by
  funext ty
  rfl

theorem firstBit_built : firstBit built = Cop.first_bit := rfl

theorem firstBit_in_range (t : Target) (sz : intsize) (p w : Int)
    (hp : 0 ≤ p) (h : p + w ≤ bitsize_carrier sz) :
    0 ≤ firstBit t sz p w ∧ firstBit t sz p w + w ≤ bitsize_carrier sz := by
  unfold firstBit
  split <;> omega

theorem ptrConst_built : ptrConst built = LCC.Cshmgen.make_ptrofsconst := rfl

theorem makeCast_built : makeCast built = LCC.Cshmgen.make_cast := by
  rfl

theorem makeBoolean_built : makeBoolean built = LCC.Cshmgen.make_boolean := by
  rfl

theorem makeNotBool_built : makeNotBool built = LCC.Cshmgen.make_notbool := by
  rfl

theorem makeCmp_built : makeCmp built = LCC.Cshmgen.make_cmp := by
  funext c a ta b tb
  rfl

theorem translUnop_built : translUnop built = LCC.Cshmgen.transl_unop := by
  funext op e ty
  cases op <;> first | rfl | exact congrFun (congrFun makeNotBool_built e) ty

theorem pointer_boolean (t : Target) (ty : type) (a : attr) :
    classifyBool t (.Tpointer ty a) =
      (if t.ptr64 then .bool_case_l else .bool_case_i) := by cases t <;> rfl

theorem pointer_integer_cast (t : Target) (ty : type) (a : attr) (sg : signedness) (e : expr) :
    makeCast t (.Tpointer ty a) (.Tint .I32 sg a) e =
      .ok (if t.ptr64 then .Eunop .Ointoflong e else e) := by cases t <;> rfl

theorem integer_pointer_cast (t : Target) (ty : type) (a : attr) (sg : signedness) (e : expr) :
    makeCast t (.Tint .I32 sg a) (.Tpointer ty a) e =
      .ok (if t.ptr64 then make_longofint e sg else e) := by cases t <;> rfl

theorem normalizeResult_built : built.normalizeResult = return_value_needs_normalization := by
  funext ty
  cases ty <;> rfl

theorem normalizeParameter_built : built.normalizeParameter = parameter_needs_normalization := rfl

end LCC.Target.Cshmgen
