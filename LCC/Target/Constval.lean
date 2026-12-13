/-
  Compile-time expressions for global initializers. Use Val to share the
  source AST and error paths, converting to Value t at each operation.
  Only typed results are exposed for use by the initializer translator.
-/
import LCC.Target.Coperations
import LCC.Target.InitData

namespace LCC.Target.Initializers

open Ctypes Cop Csyntax LCC.Initializers
variable {t : Target}

private def doCast (t : Target) (v : Val) (a b : type) : Res Val :=
  match (Conversions.semCast (Value.ofVal t v) a b (Memory.empty t)).map Value.toVal with
  | some v' => .ok v'
  | none => .error (msg "undefined cast")

private def bool (t : Target) (v : Val) (ty : type) : Option Bool :=
  Conversions.boolVal (Value.ofVal t v) ty (Memory.empty t)

private def unary (t : Target) (op : unary_operation) (v : Val) (ty : type) : Option Val :=
  (Coperations.unary op (Value.ofVal t v) ty (Memory.empty t)).map Value.toVal

private def binary (ce : Layout t) (op : binary_operation)
    (x : Val) (a : type) (y : Val) (b : type) : Option Val :=
  (Coperations.binary ce op (Value.ofVal t x) a (Value.ofVal t y) b
    (Memory.empty t)).map Value.toVal

private def field (ce : Layout t) (ty : type) (f : Ident) : Res (Int × bitfield) :=
  match ty with
  | .Tstruct id _ =>
    if ce.complete ty then ce.memberOffset id f false
    else .error [.MSG "Undefined struct or union ", .CTX id]
  | .Tunion id _ =>
    if ce.complete ty then ce.memberOffset id f true
    else .error [.MSG "Undefined struct or union ", .CTX id]
  | _ => .error (msg "ill-typed field access")

private def offset (t : Target) (v : Val) (delta : Int) : Val :=
  if t.ptr64 then
    ((Value.ofVal t v).addl (.long (I64.repr delta))).toVal
  else ((Value.ofVal t v).add (.int (I32.repr delta))).toVal

private def rawConst (ce : Layout t) : expr → Res Val
  | .Eval v _ =>
      match v with
      | .Vint _ | .Vfloat _ | .Vsingle _ | .Vlong _ => .ok v
      | .Vptr _ _ | .Vundef => .error (msg "illegal constant")
  | .Evalof l ty =>
      match t.access_mode ty with
      | .By_reference | .By_copy => rawConst ce l
      | _ => .error (msg "dereferencing of an l-value")
  | .Eaddrof l _ => rawConst ce l
  | .Eunop op r₁ _ => do
      let v₁ ← rawConst ce r₁
      match unary t op v₁ (typeof r₁) with
      | some v => .ok v
      | none => .error (msg "undefined unary operation")
  | .Ebinop op r₁ r₂ _ => do
      let v₁ ← rawConst ce r₁
      let v₂ ← rawConst ce r₂
      match binary ce op v₁ (typeof r₁) v₂ (typeof r₂) with
      | some v => .ok v
      | none => .error (msg "undefined binary operation")
  | .Ecast r ty => do
      let v ← rawConst ce r
      doCast t v (typeof r) ty
  | .Esizeof ty _ => .ok ((Coperations.ptrInt t (ce.size ty)).toVal)
  | .Ealignof ty _ => .ok ((Coperations.ptrInt t (ce.alignment ty)).toVal)
  | .Eseqand r₁ r₂ _ => do
      let v₁ ← rawConst ce r₁
      let v₂ ← rawConst ce r₂
      match bool t v₁ (typeof r₁) with
      | some true => doCast t v₂ (typeof r₂) type_bool
      | some false => .ok (.Vint I32.zero)
      | none => .error (msg "undefined && operation")
  | .Eseqor r₁ r₂ _ => do
      let v₁ ← rawConst ce r₁
      let v₂ ← rawConst ce r₂
      match bool t v₁ (typeof r₁) with
      | some false => doCast t v₂ (typeof r₂) type_bool
      | some true => .ok (.Vint I32.one)
      | none => .error (msg "undefined || operation")
  | .Econdition r₁ r₂ r₃ ty => do
      let v₁ ← rawConst ce r₁
      let v₂ ← rawConst ce r₂
      let v₃ ← rawConst ce r₃
      match bool t v₁ (typeof r₁) with
      | some true => doCast t v₂ (typeof r₂) ty
      | some false => doCast t v₃ (typeof r₃) ty
      | none => .error (msg "condition is undefined")
  | .Ecomma r₁ r₂ _ => do
      let _ ← rawConst ce r₁
      rawConst ce r₂
  | .Evar x _ => .ok (.Vptr x POfs.zero)
  | .Ederef r _ => rawConst ce r
  | .Efield l f _ => do
      let (delta, bf) ← field ce (typeof l) f
      let v ← rawConst ce l
      match bf with
      | .Full => .ok (offset t v delta)
      | .Bits .. => .error (msg "taking the address of a bitfield")
  | .Eparen r tycast _ => do
      let v ← rawConst ce r
      doCast t v (typeof r) tycast
  | _ => .error (msg "not a compile-time constant")

private def rawCast (ce : Layout t) (a : expr) (ty : Ctypes.type) :
    Res Val := do
  let v ← rawConst ce a
  doCast t v (typeof a) ty

def constval (ce : Layout t) (a : Csyntax.expr) : Res (Value t) := do
  let v ← rawConst ce a
  .ok (Value.ofVal t v)

def constvalCast (ce : Layout t) (a : Csyntax.expr) (ty : type) : Res (Value t) := do
  let v ← rawCast ce a ty
  .ok (Value.ofVal t v)

def single (ce : Layout t) (ty : type) (a : Csyntax.expr) : Res InitData := do
  let v ← constvalCast ce a ty
  singleData t v ty

theorem single_size {ce : Layout t} {ty : type} {a : Csyntax.expr} {i : InitData}
    (h : single ce ty a = .ok i) : t.initSize i = ce.size ty := by
  obtain ⟨v, _, hv⟩ := Res.bind_inversion h
  exact singleData_size ce hv

variable (l : Layout built)

private theorem doCast_built : doCast built = do_cast := by
  funext v a b
  rw [doCast, Conversions.semCast_built, Value.toVal_ofVal_built]
  rfl

private theorem bool_built (v : Val) (ty : type) :
    bool built v ty = bool_val v ty Mem.empty := by
  rw [bool, Conversions.boolVal_built, Value.toVal_ofVal_built]
  rfl

private theorem unary_built (op : unary_operation) (v : Val) (ty : type) :
    unary built op v ty = sem_unary_operation op v ty Mem.empty := by
  rw [unary, Coperations.unary_built, Value.toVal_ofVal_built]
  rfl

private theorem binary_built (op : binary_operation) (x : Val) (a : type) (y : Val) (b : type) :
    binary l op x a y b = sem_binary_operation l.builtEnv op x a y b Mem.empty := by
  rw [binary, Coperations.binary_built, Value.toVal_ofVal_built, Value.toVal_ofVal_built]
  rfl

private theorem offset_built (v : Val) (n : Int) :
    offset built v n = Val.addl v (.Vlong (I64.repr n)) := by
  rw [offset, if_pos (show built.ptr64 = true from rfl), Value.addl_built, Value.toVal_ofVal_built]
  rfl

private theorem field_built (ty : type) (f : Ident) :
    field l ty f =
      match ty with
      | .Tstruct id _ => do
          let co ← lookup_composite l.builtEnv id
          field_offset l.builtEnv f co.co_members
      | .Tunion id _ => do
          let co ← lookup_composite l.builtEnv id
          union_field_offset l.builtEnv f co.co_members
      | _ => .error (msg "ill-typed field access") := by
  cases ty <;> try rfl
  all_goals
    rename_i id a
    cases h : PTree.get id l.builtEnv <;> simp [Layout.builtEnv] at h <;>
      simp [field, Layout.memberOffset, Layout.complete, complete_type, Layout.builtEnv,
        lookup_composite, h]

private theorem rawConst_built (a : Csyntax.expr) :
    rawConst l a = LCC.Initializers.constval l.builtEnv a := by
  apply Csyntax.expr.rec
    (motive_1 := fun x => rawConst l x = LCC.Initializers.constval l.builtEnv x)
    (motive_2 := fun _ => True)
  case Enil => trivial
  case Econs => intros; trivial
  all_goals
    intros
    simp_all only [rawConst, LCC.Initializers.constval, built_access.1, doCast_built,
      unary_built, binary_built, bool_built, field_built, offset_built,
      Coperations.ptrInt_built, Layout.size_built, Layout.alignment_built, Archi.ptr64,
      ↓reduceIte]
  case Efield =>
    rename_i record field ty ih
    cases typeof record <;> try rfl
    all_goals
      rename_i id a
      cases h : lookup_composite l.builtEnv id <;> simp only [h] <;> rfl
  all_goals rfl

theorem constval_built (a : Csyntax.expr) :
    (do let v ← constval l a; Res.ok v.toVal) = LCC.Initializers.constval l.builtEnv a := by
  rw [constval, rawConst_built]
  cases LCC.Initializers.constval l.builtEnv a <;> simp [Value.toVal_ofVal_built]

theorem constvalCast_built (a : Csyntax.expr) (ty : type) :
    (do let v ← constvalCast l a ty; Res.ok v.toVal) = constval_cast l.builtEnv a ty := by
  rw [constvalCast, rawCast, rawConst_built, doCast_built]
  unfold constval_cast
  cases LCC.Initializers.constval l.builtEnv a with
  | error => rfl
  | ok v =>
    cases h : do_cast v (typeof a) ty <;> simp [h, Value.toVal_ofVal_built]

theorem single_built (ty : type) (a : Csyntax.expr) :
    single l ty a = transl_init_single l.builtEnv ty a := by
  rw [single, transl_init_single, ← constvalCast_built]
  cases constvalCast l a ty with
  | error => rfl
  | ok v => exact singleData_built v ty

end LCC.Target.Initializers
