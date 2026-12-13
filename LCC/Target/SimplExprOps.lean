/-
  Target-sensitive decisions made while extracting Csyntax side effects.
  Keep the original SimplExpr generator and monad, and reuse only those
  syntax constructors that are independent of layout and representation.
-/
import LCC.Target.Conversions
import LCC.Cfrontend.SimplExpr

namespace LCC.Target.SimplExpr

open Ctypes Cop LCC.SimplExpr
variable {t : Target}

def evalSimplExpr (t : Target) : expr → Option (Value t)
  | .Econst_int value _ => some (.int value)
  | .Econst_float value _ => some (.float value)
  | .Econst_single value _ => some (.single value)
  | .Econst_long value _ => some (.long value)
  | .Ecast arg ty => do
      let value ← evalSimplExpr t arg
      Conversions.semCast value (Clight.typeof arg) ty (Memory.empty t)
  | _ => none

def makeIf (t : Target) (arg : expr) (ifso ifnot : statement) : statement :=
  match evalSimplExpr t arg with
  | some value =>
      match Conversions.boolVal value (Clight.typeof arg) (Memory.empty t) with
      | some true => ifso
      | some false => ifnot
      | none => .Sifthenelse arg ifso ifnot
  | none => .Sifthenelse arg ifso ifnot

def fieldBits (ce : Layout t) (id field : Ident) (union : Bool) : mon bitfield :=
  if ce.complete (.Tstruct id noattr) then
    match ce.memberOffset id field union with
    | .ok (_, bf) => ret bf
    | .error _ => error [.MSG "unknown field ", .CTX field]
  else error [.MSG "unknown composite ", .CTX id]

def bitfieldAccess (ce : Layout t) (lvalue : expr) : mon bitfield :=
  match lvalue with
  | .Efield record field _ =>
      match Clight.typeof record with
      | .Tstruct id _ => fieldBits ce id field false
      | .Tunion id _ => fieldBits ce id field true
      | _ => error (msg "is_bitfield_access")
  | _ => ret .Full

def volatileChunk (t : Target) (ty : Ctypes.type)
    (bf : bitfield) : Option MemoryChunk :=
  if type_is_volatile ty then
    match t.access_mode ty with
    | .By_value chunk =>
        match bf with
        | .Full => some chunk
        | .Bits .. => none
    | _ => none
  else none

def makeSet (t : Target) (bf : bitfield) (id : Ident) (lvalue : expr) : statement :=
  match volatileChunk t (Clight.typeof lvalue) bf with
  | none => .Sset id lvalue
  | some chunk =>
      let ptrTy := .Tpointer (Clight.typeof lvalue) noattr
      .Sbuiltin (some id) (.EF_vload chunk) [ptrTy]
        [.Eaddrof lvalue ptrTy]

def translValof (ce : Layout t) (ty : Ctypes.type) (lvalue : expr) : mon (List statement × expr) :=
  if type_is_volatile ty then do
    let temp ← gensym ty
    let bf ← bitfieldAccess ce lvalue
    ret ([makeSet t bf temp lvalue], .Etempvar temp ty)
  else
    ret ([], lvalue)

def makeAssign (t : Target) (bf : bitfield) (left right : expr) : statement :=
  match volatileChunk t (Clight.typeof left) bf with
  | none => .Sassign left right
  | some chunk =>
      let ty := Clight.typeof left
      let ptrTy := .Tpointer ty noattr
      .Sbuiltin none (.EF_vstore chunk) [ptrTy, ty]
        [.Eaddrof left ptrTy, right]

theorem type_is_volatile_eq (t : Target) (ty : type) :
    type_is_volatile ty = match t.access_mode ty with
    | .By_value _ => (attr_of_type ty).attr_volatile
    | _ => false := by
  cases ty <;> rfl

theorem volatile_pointer (t : Target) (ty : type) (a : attr) :
    volatileChunk t (.Tpointer ty a) .Full = if a.attr_volatile then some t.Mptr else none := rfl

/-- Integer-to-pointer conversion precedes the truth test. Dropping the
    upper half on a 32-bit machine can change the branch. -/
theorem long_pointer_branch (t : Target) (n : Int64) (sg : signedness)
    (ty : type) (x y : attr) (yes no : statement) :
    makeIf t (.Ecast (.Econst_long n (.Tlong sg x)) (.Tpointer ty y)) yes no =
      if t.ptr64 then (if I64.eq n I64.zero then no else yes)
      else (if I32.eq (I32.repr (I64.unsigned n)) I32.zero then no else yes) := by
  cases t <;> simp only [makeIf, evalSimplExpr, Conversions.semCast, Cshmgen.classifyCast,
    Conversions.boolVal, Cshmgen.classifyBool, ptr64, Clight.typeof, typeconv,
    remove_attributes, change_attributes, cast_int_int, Option.bind_eq_bind,
    Option.bind_some, Bool.false_eq_true, ↓reduceIte] <;>
    first | cases I64.eq n I64.zero <;> rfl |
      cases I32.eq (I32.repr (I64.unsigned n)) I32.zero <;> rfl

theorem evalSimplExpr_built (e : expr) :
    (evalSimplExpr built e).map Value.toVal = eval_simpl_expr e := by
  induction e <;> try rfl
  case Ecast e ty ih =>
    rw [evalSimplExpr, eval_simpl_expr, ← ih]
    cases evalSimplExpr built e with
    | none => rfl
    | some v => exact Conversions.semCast_built v _ _ (Memory.empty built)

theorem makeIf_built : makeIf built = makeif := by
  funext a x y
  rw [makeIf, makeif, ← evalSimplExpr_built]
  cases evalSimplExpr built a with
  | none => rfl
  | some v =>
    simp only [Option.map_some, Conversions.boolVal_built]
    rfl

theorem volatileChunk_built : volatileChunk built = chunk_for_volatile_type := by
  funext ty bf
  unfold volatileChunk
  rw [built_access.1]
  rfl

theorem makeSet_built : makeSet built = make_set := by
  funext bf id lv
  unfold makeSet
  rw [volatileChunk_built]
  rfl

theorem makeAssign_built : makeAssign built = make_assign := by
  funext bf lv rv
  unfold makeAssign
  rw [volatileChunk_built]
  rfl

variable (l : Layout built)

theorem fieldBits_built (id field : Ident) (u : Bool) :
    fieldBits l id field u = is_bitfield_access_aux l.builtEnv
      (if u then union_field_offset else field_offset) id field := by
  unfold fieldBits is_bitfield_access_aux Layout.complete Layout.memberOffset
  cases h : PTree.get id l.builtEnv <;> simp [Layout.builtEnv] at h <;>
    cases u <;> simp [Layout.builtEnv, complete_type, h] <;> rfl

theorem bitfieldAccess_built : bitfieldAccess l = is_bitfield_access l.builtEnv := by
  funext lv
  cases lv <;> try rfl
  case Efield record field ty =>
    simp only [bitfieldAccess, is_bitfield_access]
    cases Clight.typeof record <;> first | rfl | exact fieldBits_built l _ field false |
      exact fieldBits_built l _ field true

theorem translValof_built : translValof l = transl_valof l.builtEnv := by
  funext ty lv
  unfold translValof
  rw [bitfieldAccess_built, makeSet_built]
  rfl

end LCC.Target.SimplExpr
