/-
  Target-dependent Cshmgen pointer operators and memory accesses. A
  Layout t is required for operations involving object size or alignment.
-/
import LCC.Target.CshmgenOps

namespace LCC.Target.Cshmgen

open Ctypes Cop LCC.Cshmgen
open LCC.Cminor (BinaryOperation)
variable {t : Target}

def checkedSize (ce : Layout t) (ty : type) : Res Int :=
  if ce.complete ty then .ok (ce.size ty) else .error (msg "incomplete type")

def checkedAlign (ce : Layout t) (ty : type) : Res Int :=
  if ce.complete ty then .ok (ce.alignment ty) else .error (msg "incomplete type")

def addPtrInt (ce : Layout t) (ty : Ctypes.type)
    (si : signedness) (e₁ e₂ : expr) : Res expr := do
  let sz ← checkedSize ce ty
  if t.ptr64 then
    .ok (.Ebinop .Oaddl e₁
      (.Ebinop .Omull (make_longconst (I64.repr sz)) (make_longofint e₂ si)))
  else
    .ok (.Ebinop .Oadd e₁ (.Ebinop .Omul (make_intconst (I32.repr sz)) e₂))

def addPtrLong (ce : Layout t) (ty : Ctypes.type)
    (e₁ e₂ : expr) : Res expr := do
  let sz ← checkedSize ce ty
  if t.ptr64 then
    .ok (.Ebinop .Oaddl e₁ (.Ebinop .Omull (make_longconst (I64.repr sz)) e₂))
  else
    .ok (.Ebinop .Oadd e₁
      (.Ebinop .Omul (make_intconst (I32.repr sz)) (.Eunop .Ointoflong e₂)))

def makeAdd (ce : Layout t) (e₁ : expr) (ty₁ : Ctypes.type)
    (e₂ : expr) (ty₂ : Ctypes.type) : Res expr :=
  match classify_add ty₁ ty₂ with
  | .add_case_pi ty si => addPtrInt ce ty si e₁ e₂
  | .add_case_pl ty => addPtrLong ce ty e₁ e₂
  | .add_case_ip si ty => addPtrInt ce ty si e₂ e₁
  | .add_case_lp ty => addPtrLong ce ty e₂ e₁
  | .add_default =>
      make_binarith .Oadd .Oadd .Oaddf .Oaddfs .Oaddl .Oaddl e₁ ty₁ e₂ ty₂

def makeSub (ce : Layout t) (e₁ : expr) (ty₁ : Ctypes.type)
    (e₂ : expr) (ty₂ : Ctypes.type) : Res expr :=
  match classify_sub ty₁ ty₂ with
  | .sub_case_pi ty si => do
      let sz ← checkedSize ce ty
      if t.ptr64 then
        .ok (.Ebinop .Osubl e₁
          (.Ebinop .Omull (make_longconst (I64.repr sz)) (make_longofint e₂ si)))
      else
        .ok (.Ebinop .Osub e₁ (.Ebinop .Omul (make_intconst (I32.repr sz)) e₂))
  | .sub_case_pp ty => do
      let sz ← checkedSize ce ty
      if t.ptr64 then
        .ok (.Ebinop .Odivl (.Ebinop .Osubl e₁ e₂) (make_longconst (I64.repr sz)))
      else
        .ok (.Ebinop .Odiv (.Ebinop .Osub e₁ e₂) (make_intconst (I32.repr sz)))
  | .sub_case_pl ty => do
      let sz ← checkedSize ce ty
      if t.ptr64 then
        .ok (.Ebinop .Osubl e₁ (.Ebinop .Omull (make_longconst (I64.repr sz)) e₂))
      else
        .ok (.Ebinop .Osub e₁ (.Ebinop .Omul (make_intconst (I32.repr sz))
          (.Eunop .Ointoflong e₂)))
  | .sub_default =>
      make_binarith .Osub .Osub .Osubf .Osubfs .Osubl .Osubl e₁ ty₁ e₂ ty₂

def extractBits (t : Target) (sz : intsize) (sg : signedness) (pos width : Int)
    (addr : expr) : Res expr :=
  if 0 ≤ pos && 0 < width && pos + width ≤ bitsize_carrier sz then
    let amount₁ := I32.repr ((I32.wordsize : Int) - firstBit t sz pos width - width)
    let amount₂ := I32.repr ((I32.wordsize : Int) - width)
    let e₁ := Csharpminor.Expr.Eload (chunk_for_carrier sz) addr
    let e₂ := Csharpminor.Expr.Ebinop .Oshl e₁ (make_intconst amount₁)
    let op := if sz = .IBool || sg = .Unsigned then .Oshru else .Oshr
    .ok (.Ebinop op e₂ (make_intconst amount₂))
  else .error (msg "Cshmgen.extract_bitfield")

def makeLoad (t : Target) (addr : expr) (ty : Ctypes.type) (bf : bitfield) : Res expr :=
  match bf with
  | .Full =>
      match t.access_mode ty with
      | .By_value chunk => .ok (.Eload chunk addr)
      | .By_reference | .By_copy => .ok addr
      | .By_nothing => .error (msg "Cshmgen.make_load")
  | .Bits sz sg pos width => extractBits t sz sg pos width addr

def storeBits (t : Target) (sz : intsize) (_sg : signedness) (pos width : Int)
    (addr value : expr) : Res stmt :=
  if 0 ≤ pos && 0 < width && pos + width ≤ bitsize_carrier sz then
    let amount := firstBit t sz pos width
    let mask := I32.shl (I32.repr ((2 : Int) ^ width.toNat - 1))
      (I32.repr amount)
    let e₁ := Csharpminor.Expr.Eload (chunk_for_carrier sz) addr
    let e₂ := Csharpminor.Expr.Ebinop .Oshl value (make_intconst (I32.repr amount))
    let e₃ := Csharpminor.Expr.Ebinop .Oor
      (.Ebinop .Oand e₂ (make_intconst mask))
      (.Ebinop .Oand e₁ (make_intconst (I32.not mask)))
    .ok (.Sstore (chunk_for_carrier sz) addr e₃)
  else .error (msg "Cshmgen.make_store_bitfield")

def makeCopy (ce : Layout t) (dst src : expr) (ty : Ctypes.type) :
    Res stmt := do
  let sz ← checkedSize ce ty
  .ok (.Sbuiltin none (.EF_memcpy sz (ce.copyAlign ty)) [dst, src])

def makeStore (ce : Layout t) (addr : expr) (ty : Ctypes.type)
    (bf : bitfield) (rhs : expr) : Res stmt :=
  match bf with
  | .Full =>
      match t.access_mode ty with
      | .By_value chunk => .ok (.Sstore chunk addr rhs)
      | .By_copy => makeCopy ce addr rhs ty
      | _ => .error (msg "Cshmgen.make_store")
  | .Bits sz sg pos width => storeBits t sz sg pos width addr rhs

def translBinop (ce : Layout t) (op : Cop.binary_operation)
    (a : expr) (ta : Ctypes.type) (b : expr) (tb : Ctypes.type) : Res expr :=
  match op with
  | .Oadd => makeAdd ce a ta b tb
  | .Osub => makeSub ce a ta b tb
  | .Omul => make_mul a ta b tb
  | .Odiv => make_div a ta b tb
  | .Omod => make_mod a ta b tb
  | .Oand => make_and a ta b tb
  | .Oor => make_or a ta b tb
  | .Oxor => make_xor a ta b tb
  | .Oshl => make_shl a ta b tb
  | .Oshr => make_shr a ta b tb
  | .Oeq => makeCmp t .Ceq a ta b tb
  | .One => makeCmp t .Cne a ta b tb
  | .Olt => makeCmp t .Clt a ta b tb
  | .Ogt => makeCmp t .Cgt a ta b tb
  | .Ole => makeCmp t .Cle a ta b tb
  | .Oge => makeCmp t .Cge a ta b tb

def makeField (ce : Layout t) (ty : type) (field : Ident) (a : expr) :
    Res (expr × bitfield) := do
  let (ofs, bf) ←
    match ty with
    | .Tstruct id _ => ce.memberOffset id field false
    | .Tunion id _ => ce.memberOffset id field true
    | _ => .error (msg "Cshmgen.make_field_access")
  let a' := if t.ptr64 then
    Csharpminor.Expr.Ebinop .Oaddl a (make_longconst (I64.repr ofs))
  else Csharpminor.Expr.Ebinop .Oadd a (make_intconst (I32.repr ofs))
  .ok (a', bf)

variable (l : Layout built)

theorem checkedSize_built : checkedSize l = LCC.Cshmgen.sizeof l.builtEnv := by
  funext ty
  rw [checkedSize, Layout.size_built]
  rfl

theorem checkedAlign_built : checkedAlign l = LCC.Cshmgen.alignof l.builtEnv := by
  funext ty
  rw [checkedAlign, Layout.alignment_built]
  rfl

theorem addPtrInt_built : addPtrInt l = make_add_ptr_int l.builtEnv := by
  funext ty si a b
  rw [addPtrInt, checkedSize_built]
  rfl

theorem addPtrLong_built : addPtrLong l = make_add_ptr_long l.builtEnv := by
  funext ty a b
  rw [addPtrLong, checkedSize_built]
  rfl

theorem makeAdd_built : makeAdd l = make_add l.builtEnv := by
  funext a ta b tb
  unfold makeAdd
  rw [addPtrInt_built, addPtrLong_built]
  rfl

theorem makeSub_built : makeSub l = make_sub l.builtEnv := by
  funext a ta b tb
  unfold makeSub
  rw [checkedSize_built]
  rfl

theorem translBinop_built : translBinop l = transl_binop l.builtEnv := by
  funext op a ta b tb
  unfold translBinop
  rw [makeAdd_built, makeSub_built]
  rfl

theorem extractBits_built : extractBits built = make_extract_bitfield := rfl
theorem storeBits_built : storeBits built = make_store_bitfield := rfl

theorem makeLoad_built : makeLoad built = make_load := by
  funext a ty bf
  unfold makeLoad
  rw [built_access.1]
  rfl

theorem makeCopy_built : makeCopy l = make_memcpy l.builtEnv := by
  funext dst src ty
  unfold makeCopy
  rw [checkedSize_built, Layout.copyAlign_built]
  rfl

theorem makeStore_built : makeStore l = make_store l.builtEnv := by
  funext a ty bf rhs
  unfold makeStore
  rw [built_access.1, makeCopy_built]
  rfl

theorem makeField_built : makeField l = make_field_access l.builtEnv := by
  funext ty field a
  unfold makeField make_field_access
  cases ty <;> try rfl
  all_goals
    rename_i tag attr
    unfold Layout.memberOffset
    cases h : PTree.get tag l.builtEnv <;> simp [Layout.builtEnv] at h <;> simp [Layout.builtEnv, h] <;> rfl

theorem pointer_load (t : Target) (a : expr) (ty : type) (attr : attr) :
    makeLoad t a (.Tpointer ty attr) .Full = .ok (.Eload t.Mptr a) := rfl

theorem pointer_store (ce : Layout t) (a rhs : expr) (ty : type) (attr : attr) :
    makeStore ce a (.Tpointer ty attr) .Full rhs = .ok (.Sstore t.Mptr a rhs) := rfl

end LCC.Target.Cshmgen
