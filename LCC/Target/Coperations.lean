/-
  C unary and binary operations on a selected machine. Use the common
  numeric operators for exact-width values. Pointer differences are signed
  at the selected pointer width. Every public input/output uses Value t.
-/
import LCC.Target.Conversions
import LCC.Target.Operators

namespace LCC.Target.Coperations

open Ctypes Cop

private def cast (t : Target) (v : Val) (a b : type) (m : Mem) : Option Val :=
  (Conversions.semCast (Value.ofVal t v) a b ⟨m⟩).map Value.toVal

private theorem cast_built : cast built = sem_cast := by
  funext v a b m
  rw [cast, Conversions.semCast_built, Value.toVal_ofVal_built]

private def notBool (t : Target) (v : Val) (ty : type) (m : Mem) : Option Val :=
  (Conversions.boolVal (Value.ofVal t v) ty ⟨m⟩).map fun b => Val.of_bool (!b)

private theorem notBool_built : notBool built = sem_notbool := by
  funext v ty m
  rw [notBool, Conversions.boolVal_built, Value.toVal_ofVal_built]
  rfl

/-- Width-correct integer constants for sizeof, alignof and ptrdiff_t. -/
def ptrInt (t : Target) (n : Int) : Value t :=
  if t.ptr64 then .long (I64.repr n) else .int (I32.repr n)

private theorem vptrofs_long : Vptrofs = Val.Vlong := by
  funext n
  exact congrArg Val.Vlong (I64.repr_unsigned n)

theorem ptrInt_built (n : Int) : (ptrInt built n).toVal = Vptrofs (POfs.repr n) := by
  rw [vptrofs_long]
  rfl

private def ptrValue (t : Target) (n : Int64) : Val :=
  if t.ptr64 then .Vlong n else .Vint (I32.repr (I64.unsigned n))

private def wrap (t : Target) (x : Int64) : Int64 :=
  if t.ptr64 then x else (x.setWidth 32).setWidth 64

private def diff (t : Target) (x y : Int64) (sz : Int) : Option Val :=
  if t.ptr64 then
    if 0 < sz ∧ sz ≤ I64.max_signed then
      some (.Vlong (I64.divs (I64.sub x y) (I64.repr sz)))
    else none
  else
    if 0 < sz ∧ sz ≤ I32.max_signed then
      some (.Vint (I32.divs (I32.sub (x.setWidth 32) (y.setWidth 32)) (I32.repr sz)))
    else none

private def cmpPtr (t : Target) (m : Mem) (c : Comparison) (v w : Val) : Option Val :=
  let a := Value.ofVal t v
  let b := Value.ofVal t w
  (if t.ptr64 then Value.cmplu_bool (Mem.valid_pointer m) c a b
   else Value.cmpu_bool (Mem.valid_pointer m) c a b).map Val.of_bool

private theorem cmpPtr_built : cmpPtr built = cmp_ptr := by
  funext m c v w
  simp only [cmpPtr, show built.ptr64 = true from rfl, ↓reduceIte, Value.cmplu_built,
    Value.toVal_ofVal_built]
  rfl

private def absFloat (t : Target) (v : Val) (ty : Ctypes.type) : Option Val :=
  match classify_neg ty with
  | .neg_case_i sg =>
      match v with
      | .Vint n => some (.Vfloat (Float.abs (cast_int_float sg n)))
      | _ => none
  | .neg_case_f =>
      match v with
      | .Vfloat f => some (.Vfloat (Float.abs f))
      | _ => none
  | .neg_case_s =>
      match v with
      | .Vsingle f => some (.Vfloat (Float.abs (t.of_single f)))
      | _ => none
  | .neg_case_l sg =>
      match v with
      | .Vlong n => some (.Vfloat (Float.abs (cast_long_float sg n)))
      | _ => none
  | .neg_default => none

private def binarith (t : Target)
    (semInt : signedness → Int32 → Int32 → Option Val)
    (semLong : signedness → Int64 → Int64 → Option Val)
    (semFloat : Float → Float → Option Val)
    (semSingle : Float32' → Float32' → Option Val)
    (v₁ : Val) (t₁ : Ctypes.type) (v₂ : Val) (t₂ : Ctypes.type)
    (m : Mem) : Option Val := do
  let c := classify_binarith t₁ t₂
  let common := binarith_type c
  let v₁' ← cast t v₁ t₁ common m
  let v₂' ← cast t v₂ t₂ common m
  match c, v₁', v₂' with
  | .bin_case_i sg, .Vint n₁, .Vint n₂ => semInt sg n₁ n₂
  | .bin_case_l sg, .Vlong n₁, .Vlong n₂ => semLong sg n₁ n₂
  | .bin_case_f, .Vfloat n₁, .Vfloat n₂ => semFloat n₁ n₂
  | .bin_case_s, .Vsingle n₁, .Vsingle n₂ => semSingle n₁ n₂
  | _, _, _ => none

private def addPtrInt (t : Target) (cenv : Layout t) (ty : Ctypes.type)
    (si : signedness) (v₁ v₂ : Val) : Option Val :=
  match v₁, v₂ with
  | .Vptr b₁ ofs₁, .Vint n₂ =>
      let n₂ := ptrofs_of_int si n₂
      some (.Vptr b₁
        (wrap t (I64.add ofs₁ (I64.mul (I64.repr (cenv.size ty)) n₂))))
  | .Vint n₁, .Vint n₂ =>
      if t.ptr64 then none
      else some (.Vint (I32.add n₁ (I32.mul (I32.repr (cenv.size ty)) n₂)))
  | .Vlong n₁, .Vint n₂ =>
      let n₂ := cast_int_long si n₂
      if t.ptr64 then
        some (.Vlong (I64.add n₁ (I64.mul (I64.repr (cenv.size ty)) n₂)))
      else none
  | _, _ => none

private def addPtrLong (t : Target) (cenv : Layout t) (ty : Ctypes.type)
    (v₁ v₂ : Val) : Option Val :=
  match v₁, v₂ with
  | .Vptr b₁ ofs₁, .Vlong n₂ =>
      let n₂ := POfs.of_int64 n₂
      some (.Vptr b₁
        (wrap t (I64.add ofs₁ (I64.mul (I64.repr (cenv.size ty)) n₂))))
  | .Vint n₁, .Vlong n₂ =>
      let n₂ := I32.repr (I64.unsigned n₂)
      if t.ptr64 then none
      else some (.Vint (I32.add n₁ (I32.mul (I32.repr (cenv.size ty)) n₂)))
  | .Vlong n₁, .Vlong n₂ =>
      if t.ptr64 then
        some (.Vlong (I64.add n₁ (I64.mul (I64.repr (cenv.size ty)) n₂)))
      else none
  | _, _ => none

private def add (t : Target) (cenv : Layout t) (v₁ : Val) (t₁ : Ctypes.type)
    (v₂ : Val) (t₂ : Ctypes.type) (m : Mem) : Option Val :=
  match classify_add t₁ t₂ with
  | .add_case_pi ty si => addPtrInt t cenv ty si v₁ v₂
  | .add_case_pl ty => addPtrLong t cenv ty v₁ v₂
  | .add_case_ip si ty => addPtrInt t cenv ty si v₂ v₁
  | .add_case_lp ty => addPtrLong t cenv ty v₂ v₁
  | .add_default =>
      binarith t
        (fun _ n₁ n₂ => some (.Vint (I32.add n₁ n₂)))
        (fun _ n₁ n₂ => some (.Vlong (I64.add n₁ n₂)))
        (fun n₁ n₂ => some (.Vfloat (fp64.add t n₁ n₂)))
        (fun n₁ n₂ => some (.Vsingle (fp32.add t n₁ n₂)))
        v₁ t₁ v₂ t₂ m

private def sub (t : Target) (cenv : Layout t) (v₁ : Val) (t₁ : Ctypes.type)
    (v₂ : Val) (t₂ : Ctypes.type) (m : Mem) : Option Val :=
  match classify_sub t₁ t₂ with
  | .sub_case_pi ty si =>
      match v₁, v₂ with
      | .Vptr b₁ ofs₁, .Vint n₂ =>
          let n₂ := ptrofs_of_int si n₂
          some (.Vptr b₁
            (wrap t (I64.sub ofs₁ (I64.mul (I64.repr (cenv.size ty)) n₂))))
      | .Vint n₁, .Vint n₂ =>
          if t.ptr64 then none
          else some (.Vint
            (I32.sub n₁ (I32.mul (I32.repr (cenv.size ty)) n₂)))
      | .Vlong n₁, .Vint n₂ =>
          let n₂ := cast_int_long si n₂
          if t.ptr64 then some (.Vlong
            (I64.sub n₁ (I64.mul (I64.repr (cenv.size ty)) n₂)))
          else none
      | _, _ => none
  | .sub_case_pl ty =>
      match v₁, v₂ with
      | .Vptr b₁ ofs₁, .Vlong n₂ =>
          let n₂ := POfs.of_int64 n₂
          some (.Vptr b₁
            (wrap t (I64.sub ofs₁ (I64.mul (I64.repr (cenv.size ty)) n₂))))
      | .Vint n₁, .Vlong n₂ =>
          let n₂ := I32.repr (I64.unsigned n₂)
          if t.ptr64 then none
          else some (.Vint
            (I32.sub n₁ (I32.mul (I32.repr (cenv.size ty)) n₂)))
      | .Vlong n₁, .Vlong n₂ =>
          if t.ptr64 then some (.Vlong
            (I64.sub n₁ (I64.mul (I64.repr (cenv.size ty)) n₂)))
          else none
      | _, _ => none
  | .sub_case_pp ty =>
      match v₁, v₂ with
      | .Vptr b₁ ofs₁, .Vptr b₂ ofs₂ =>
          if b₁ = b₂ then
            diff t ofs₁ ofs₂ (cenv.size ty)
          else none
      | _, _ => none
  | .sub_default =>
      binarith t
        (fun _ n₁ n₂ => some (.Vint (I32.sub n₁ n₂)))
        (fun _ n₁ n₂ => some (.Vlong (I64.sub n₁ n₂)))
        (fun n₁ n₂ => some (.Vfloat (fp64.sub t n₁ n₂)))
        (fun n₁ n₂ => some (.Vsingle (fp32.sub t n₁ n₂)))
        v₁ t₁ v₂ t₂ m

private def mul (t : Target) (v₁ : Val) (t₁ : Ctypes.type) (v₂ : Val)
    (t₂ : Ctypes.type) (m : Mem) : Option Val :=
  binarith t
    (fun _ n₁ n₂ => some (.Vint (I32.mul n₁ n₂)))
    (fun _ n₁ n₂ => some (.Vlong (I64.mul n₁ n₂)))
    (fun n₁ n₂ => some (.Vfloat (fp64.mul t n₁ n₂)))
    (fun n₁ n₂ => some (.Vsingle (fp32.mul t n₁ n₂)))
    v₁ t₁ v₂ t₂ m

private def div (t : Target) (v₁ : Val) (t₁ : Ctypes.type) (v₂ : Val)
    (t₂ : Ctypes.type) (m : Mem) : Option Val :=
  binarith t
    (fun sg n₁ n₂ =>
      match sg with
      | .Signed =>
          if I32.eq n₂ I32.zero ||
              (I32.eq n₁ (I32.repr I32.min_signed) && I32.eq n₂ I32.mone)
          then none else some (.Vint (I32.divs n₁ n₂))
      | .Unsigned =>
          if I32.eq n₂ I32.zero then none else some (.Vint (I32.divu n₁ n₂)))
    (fun sg n₁ n₂ =>
      match sg with
      | .Signed =>
          if I64.eq n₂ I64.zero ||
              (I64.eq n₁ (I64.repr I64.min_signed) && I64.eq n₂ I64.mone)
          then none else some (.Vlong (I64.divs n₁ n₂))
      | .Unsigned =>
          if I64.eq n₂ I64.zero then none else some (.Vlong (I64.divu n₁ n₂)))
    (fun n₁ n₂ => some (.Vfloat (fp64.div t n₁ n₂)))
    (fun n₁ n₂ => some (.Vsingle (fp32.div t n₁ n₂)))
    v₁ t₁ v₂ t₂ m

private def mod (t : Target) (v₁ : Val) (t₁ : Ctypes.type) (v₂ : Val)
    (t₂ : Ctypes.type) (m : Mem) : Option Val :=
  binarith t
    (fun sg n₁ n₂ =>
      match sg with
      | .Signed =>
          if I32.eq n₂ I32.zero ||
              (I32.eq n₁ (I32.repr I32.min_signed) && I32.eq n₂ I32.mone)
          then none else some (.Vint (I32.mods n₁ n₂))
      | .Unsigned =>
          if I32.eq n₂ I32.zero then none else some (.Vint (I32.modu n₁ n₂)))
    (fun sg n₁ n₂ =>
      match sg with
      | .Signed =>
          if I64.eq n₂ I64.zero ||
              (I64.eq n₁ (I64.repr I64.min_signed) && I64.eq n₂ I64.mone)
          then none else some (.Vlong (I64.mods n₁ n₂))
      | .Unsigned =>
          if I64.eq n₂ I64.zero then none else some (.Vlong (I64.modu n₁ n₂)))
    (fun _ _ => none) (fun _ _ => none) v₁ t₁ v₂ t₂ m

private def bitAnd (t : Target) (v₁ : Val) (t₁ : Ctypes.type) (v₂ : Val)
    (t₂ : Ctypes.type) (m : Mem) : Option Val :=
  binarith t
    (fun _ n₁ n₂ => some (.Vint (I32.and n₁ n₂)))
    (fun _ n₁ n₂ => some (.Vlong (I64.and n₁ n₂)))
    (fun _ _ => none) (fun _ _ => none) v₁ t₁ v₂ t₂ m

private def bitOr (t : Target) (v₁ : Val) (t₁ : Ctypes.type) (v₂ : Val)
    (t₂ : Ctypes.type) (m : Mem) : Option Val :=
  binarith t
    (fun _ n₁ n₂ => some (.Vint (I32.or n₁ n₂)))
    (fun _ n₁ n₂ => some (.Vlong (I64.or n₁ n₂)))
    (fun _ _ => none) (fun _ _ => none) v₁ t₁ v₂ t₂ m

private def bitXor (t : Target) (v₁ : Val) (t₁ : Ctypes.type) (v₂ : Val)
    (t₂ : Ctypes.type) (m : Mem) : Option Val :=
  binarith t
    (fun _ n₁ n₂ => some (.Vint (I32.xor n₁ n₂)))
    (fun _ n₁ n₂ => some (.Vlong (I64.xor n₁ n₂)))
    (fun _ _ => none) (fun _ _ => none) v₁ t₁ v₂ t₂ m

private def cmp (t : Target) (c : Comparison) (v₁ : Val) (t₁ : Ctypes.type)
    (v₂ : Val) (t₂ : Ctypes.type) (m : Mem) : Option Val :=
  match classify_cmp t₁ t₂ with
  | .cmp_case_pp => cmpPtr t m c v₁ v₂
  | .cmp_case_pi si =>
      match v₂ with
      | .Vint n₂ => cmpPtr t m c v₁ (ptrValue t (ptrofs_of_int si n₂))
      | .Vptr _ _ => if t.ptr64 then none else cmpPtr t m c v₁ v₂
      | _ => none
  | .cmp_case_ip si =>
      match v₁ with
      | .Vint n₁ => cmpPtr t m c (ptrValue t (ptrofs_of_int si n₁)) v₂
      | .Vptr _ _ => if t.ptr64 then none else cmpPtr t m c v₁ v₂
      | _ => none
  | .cmp_case_pl =>
      match v₂ with
      | .Vlong n₂ => cmpPtr t m c v₁ (ptrValue t (POfs.of_int64 n₂))
      | .Vptr _ _ => if t.ptr64 then cmpPtr t m c v₁ v₂ else none
      | _ => none
  | .cmp_case_lp =>
      match v₁ with
      | .Vlong n₁ => cmpPtr t m c (ptrValue t (POfs.of_int64 n₁)) v₂
      | .Vptr _ _ => if t.ptr64 then cmpPtr t m c v₁ v₂ else none
      | _ => none
  | .cmp_default =>
      binarith t
        (fun sg n₁ n₂ => some (Val.of_bool
          (match sg with | .Signed => I32.cmp c n₁ n₂
                         | .Unsigned => I32.cmpu c n₁ n₂)))
        (fun sg n₁ n₂ => some (Val.of_bool
          (match sg with | .Signed => I64.cmp c n₁ n₂
                         | .Unsigned => I64.cmpu c n₁ n₂)))
        (fun n₁ n₂ => some (Val.of_bool (Float.cmp c n₁ n₂)))
        (fun n₁ n₂ => some (Val.of_bool (Float32'.cmp c n₁ n₂)))
        v₁ t₁ v₂ t₂ m

private def rawUnary (t : Target) (op : unary_operation) (v : Val)
    (ty : Ctypes.type) (m : Mem) : Option Val :=
  match op with
  | .Onotbool => notBool t v ty m
  | .Onotint => sem_notint v ty
  | .Oneg => sem_neg v ty
  | .Oabsfloat => absFloat t v ty

private def rawBinary (t : Target) (cenv : Layout t) (op : binary_operation)
    (v₁ : Val) (t₁ : Ctypes.type) (v₂ : Val) (t₂ : Ctypes.type)
    (m : Mem) : Option Val :=
  match op with
  | .Oadd => add t cenv v₁ t₁ v₂ t₂ m
  | .Osub => sub t cenv v₁ t₁ v₂ t₂ m
  | .Omul => mul t v₁ t₁ v₂ t₂ m
  | .Odiv => div t v₁ t₁ v₂ t₂ m
  | .Omod => mod t v₁ t₁ v₂ t₂ m
  | .Oand => bitAnd t v₁ t₁ v₂ t₂ m
  | .Oor => bitOr t v₁ t₁ v₂ t₂ m
  | .Oxor => bitXor t v₁ t₁ v₂ t₂ m
  | .Oshl => sem_shl v₁ t₁ v₂ t₂
  | .Oshr => sem_shr v₁ t₁ v₂ t₂
  | .Oeq => cmp t .Ceq v₁ t₁ v₂ t₂ m
  | .One => cmp t .Cne v₁ t₁ v₂ t₂ m
  | .Olt => cmp t .Clt v₁ t₁ v₂ t₂ m
  | .Ogt => cmp t .Cgt v₁ t₁ v₂ t₂ m
  | .Ole => cmp t .Cle v₁ t₁ v₂ t₂ m
  | .Oge => cmp t .Cge v₁ t₁ v₂ t₂ m

variable {t : Target}

def unary (op : unary_operation) (v : Value t) (ty : type) (m : Memory t) :
    Option (Value t) :=
  (rawUnary t op v.toVal ty m.raw).map (Value.ofVal t)

def binary (ce : Layout t) (op : binary_operation) (v : Value t) (ty : type)
    (w : Value t) (ty' : type) (m : Memory t) : Option (Value t) :=
  (rawBinary t ce op v.toVal ty w.toVal ty' m.raw).map (Value.ofVal t)

private theorem absFloat_built : absFloat built = sem_absfloat := by
  funext v ty
  unfold absFloat
  rw [built_fp64.2.2.2.2.2.2.1]
  rfl

private theorem binarith_built : binarith built = sem_binarith := by
  funext si sl sf ss a ta b tb m
  unfold binarith
  rw [cast_built]
  rfl

private theorem rawUnary_built : rawUnary built = sem_unary_operation := by
  funext op v ty m
  unfold rawUnary
  rw [absFloat_built, notBool_built]
  rfl

private theorem cmp_built : cmp built = sem_cmp := by
  funext c v a w b m
  unfold cmp sem_cmp
  rw [cmpPtr_built, binarith_built, vptrofs_long]
  rfl

variable (l : Layout built)

private theorem addPtrInt_built : addPtrInt built l = sem_add_ptr_int l.builtEnv := by
  funext ty sg v w
  unfold addPtrInt
  rw [Layout.size_built]
  rfl

private theorem addPtrLong_built : addPtrLong built l = sem_add_ptr_long l.builtEnv := by
  funext ty v w
  unfold addPtrLong
  rw [Layout.size_built]
  rfl

private theorem add_built : add built l = sem_add l.builtEnv := by
  funext v a w b m
  unfold add
  rw [addPtrInt_built, addPtrLong_built, binarith_built]
  rfl

private theorem sub_built : sub built l = sem_sub l.builtEnv := by
  funext v a w b m
  unfold sub sem_sub
  simp only [Layout.size_built, binarith_built, vptrofs_long]
  rfl

private theorem rawBinary_built : rawBinary built l = sem_binary_operation l.builtEnv := by
  funext op a ta b tb m
  unfold rawBinary mul div mod bitAnd bitOr bitXor
  rw [add_built, sub_built, cmp_built, binarith_built]
  rfl

theorem unary_built (op : unary_operation) (v : Value built) (ty : type) (m : Memory built) :
    (unary op v ty m).map Value.toVal = sem_unary_operation op v.toVal ty m.raw := by
  rw [unary, rawUnary_built]
  simp [Function.comp_def, Value.toVal_ofVal_built]

theorem binary_built (op : binary_operation) (v : Value built) (ty : type)
    (w : Value built) (ty' : type) (m : Memory built) :
    (binary l op v ty w ty' m).map Value.toVal =
      sem_binary_operation l.builtEnv op v.toVal ty w.toVal ty' m.raw := by
  rw [binary, rawBinary_built]
  simp [Function.comp_def, Value.toVal_ofVal_built]

private theorem wrap_value (t : Target) (b : Block) (x : Int64) :
    Value.ofVal t (.Vptr b (wrap t x)) = .ptr b (x.setWidth t.pointerBits) := by
  have he : Val.Vptr b (wrap t x) =
      (Value.ptr (t := t) b (x.setWidth t.pointerBits)).toVal := by cases t <;> rfl
  rw [he, Value.ofVal_toVal]

/-- Scale an index and add modulo the target's pointer width, independently
    of the width of the common Val fields used by the shared syntax. -/
theorem pointer_add (ce : Layout t) (ty : type) (b : Block) (x : t.Ptrofs)
    (n : Int32) (sg : signedness) (m : Memory t) :
    binary ce .Oadd (.ptr b x) (.Tpointer ty noattr) (.int n) (.Tint .I32 sg noattr) m =
      some (.ptr b (x + (I64.repr (ce.size ty)).setWidth t.pointerBits *
        (ptrofs_of_int sg n).setWidth t.pointerBits)) := by
  have hw : t.pointerBits ≤ 64 := by rcases t.pointerBits_range with h | h <;> omega
  change some (Value.ofVal t (.Vptr b (wrap t (x.setWidth 64 +
    I64.repr (ce.size ty) * ptrofs_of_int sg n)))) = _
  rw [wrap_value, BitVec.setWidth_add _ _ hw, BitVec.setWidth_mul _ _ hw,
    BitVec.setWidth_setWidth_of_le x hw, BitVec.setWidth_eq]

theorem different_blocks (ce : Layout t) (ty : type) (b c : Block) (x y : t.Ptrofs)
    (m : Memory t) (hne : b ≠ c) :
    binary ce .Osub (.ptr b x) (.Tpointer ty noattr) (.ptr c y) (.Tpointer ty noattr) m =
      none := by
  change (if b = c then diff t (x.setWidth 64) (y.setWidth 64) (ce.size ty)
    else none).map (Value.ofVal t) = none
  rw [if_neg hne]
  rfl

end LCC.Target.Coperations
