/-
  Machine-dependent casts and truth tests from Cop. A pointer carries
  exactly the selected number of bits, even in an untyped input program.
-/
import LCC.Target.CshmgenOps
import LCC.Target.Memory
import LCC.Target.Float

namespace LCC.Target.Conversions

open Ctypes Cop
variable {t : Target}

def semCast (v : Value t) (t₁ t₂ : type) (m : Memory t) : Option (Value t) :=
  match Cshmgen.classifyCast t t₁ t₂ with
  | .cast_case_pointer =>
      match v with
      | .ptr _ _ => some v
      | .int _ => if t.ptr64 then none else some v
      | .long _ => if t.ptr64 then some v else none
      | _ => none
  | .cast_case_i2i sz₂ si₂ =>
      match v with
      | .int i => some (.int (cast_int_int sz₂ si₂ i))
      | _ => none
  | .cast_case_f2f =>
      match v with
      | .float f => some (.float f)
      | _ => none
  | .cast_case_s2s =>
      match v with
      | .single f => some (.single f)
      | _ => none
  | .cast_case_s2f =>
      match v with
      | .single f => some (.float (t.of_single f))
      | _ => none
  | .cast_case_f2s =>
      match v with
      | .float f => some (.single (t.to_single f))
      | _ => none
  | .cast_case_i2f si₁ =>
      match v with
      | .int i => some (.float (cast_int_float si₁ i))
      | _ => none
  | .cast_case_i2s si₁ =>
      match v with
      | .int i => some (.single (cast_int_single si₁ i))
      | _ => none
  | .cast_case_f2i sz₂ si₂ =>
      match v with
      | .float f => (cast_float_int si₂ f).map fun i =>
          .int (cast_int_int sz₂ si₂ i)
      | _ => none
  | .cast_case_s2i sz₂ si₂ =>
      match v with
      | .single f => (cast_single_int si₂ f).map fun i =>
          .int (cast_int_int sz₂ si₂ i)
      | _ => none
  | .cast_case_i2bool =>
      match v with
      | .int n =>
          some (.int (if I32.eq n I32.zero then I32.zero else I32.one))
      | .ptr b ofs =>
          if t.ptr64 then none
          else if Mem.weak_valid_pointer m.raw b ofs.toNat then
            some (.int I32.one)
          else none
      | _ => none
  | .cast_case_l2bool =>
      match v with
      | .long n =>
          some (.int (if I64.eq n I64.zero then I32.zero else I32.one))
      | .ptr b ofs =>
          if !t.ptr64 then none
          else if Mem.weak_valid_pointer m.raw b ofs.toNat then
            some (.int I32.one)
          else none
      | _ => none
  | .cast_case_f2bool =>
      match v with
      | .float f =>
          some (.int (if Float.cmp .Ceq f Float.zero then I32.zero else I32.one))
      | _ => none
  | .cast_case_s2bool =>
      match v with
      | .single f =>
          some (.int
            (if Float32'.cmp .Ceq f Float32'.zero then I32.zero else I32.one))
      | _ => none
  | .cast_case_l2l =>
      match v with
      | .long n => some (.long n)
      | _ => none
  | .cast_case_i2l si =>
      match v with
      | .int n => some (.long (cast_int_long si n))
      | _ => none
  | .cast_case_l2i sz si =>
      match v with
      | .long n => some (.int (cast_int_int sz si (I32.repr (I64.unsigned n))))
      | _ => none
  | .cast_case_l2f si₁ =>
      match v with
      | .long i => some (.float (cast_long_float si₁ i))
      | _ => none
  | .cast_case_l2s si₁ =>
      match v with
      | .long i => some (.single (cast_long_single si₁ i))
      | _ => none
  | .cast_case_f2l si₂ =>
      match v with
      | .float f => (cast_float_long si₂ f).map Value.long
      | _ => none
  | .cast_case_s2l si₂ =>
      match v with
      | .single f => (cast_single_long si₂ f).map Value.long
      | _ => none
  | .cast_case_struct id₁ id₂ =>
      match v with
      | .ptr _ _ => if id₁ = id₂ then some v else none
      | _ => none
  | .cast_case_union id₁ id₂ =>
      match v with
      | .ptr _ _ => if id₁ = id₂ then some v else none
      | _ => none
  | .cast_case_void => some v
  | .cast_case_default => none

def boolVal (v : Value t) (ty : type) (m : Memory t) : Option Bool :=
  match Cshmgen.classifyBool t ty with
  | .bool_case_i =>
      match v with
      | .int n => some (!(I32.eq n I32.zero))
      | .ptr b ofs =>
          if t.ptr64 then none
          else if Mem.weak_valid_pointer m.raw b ofs.toNat then some true
          else none
      | _ => none
  | .bool_case_l =>
      match v with
      | .long n => some (!(I64.eq n I64.zero))
      | .ptr b ofs =>
          if !t.ptr64 then none
          else if Mem.weak_valid_pointer m.raw b ofs.toNat then some true
          else none
      | _ => none
  | .bool_case_f =>
      match v with
      | .float f => some (!(Float.cmp .Ceq f Float.zero))
      | _ => none
  | .bool_case_s =>
      match v with
      | .single f => some (!(Float32'.cmp .Ceq f Float32'.zero))
      | _ => none
  | .bool_default => none

theorem boolVal_built (v : Value built) (ty : type) (m : Memory built) :
    boolVal v ty m = bool_val v.toVal ty m.raw := by
  unfold boolVal bool_val
  rw [Cshmgen.classifyBool_built]
  cases classify_bool ty <;> cases v <;> rfl

theorem semCast_built (v : Value built) (a b : type) (m : Memory built) :
    (semCast v a b m).map Value.toVal = sem_cast v.toVal a b m.raw := by
  unfold semCast sem_cast
  rw [Cshmgen.classifyCast_built, built_fp64.2.2.2.2.2.2.1, built_fp64.2.2.2.2.2.2.2]
  cases classify_cast a b <;> cases v <;> try rfl
  all_goals simp only [Option.map_map, Function.comp_def, Value.toVal]
  case cast_case_l2bool.ptr =>
    rename_i block offset
    change (if Mem.weak_valid_pointer m.raw block offset.toNat then
        some (Value.int (t := built) I32.one) else none).map Value.toVal =
      (if Mem.weak_valid_pointer m.raw block offset.toNat then some Vone else none)
    split <;> rfl
  all_goals first | rfl | split <;> rfl

theorem cast_pointer (v : t.Ptrofs) (b : Block) (a c : type) (x y : attr) (m : Memory t) :
    semCast (.ptr b v) (.Tpointer a x) (.Tpointer c y) m = some (.ptr b v) := rfl

theorem pointer_truth (v : t.Ptrofs) (b : Block) (a : type) (x : attr) (m : Memory t) :
    boolVal (.ptr b v) (.Tpointer a x) m =
      if Mem.weak_valid_pointer m.raw b v.toNat then some true else none := by
  cases t <;> rfl

theorem pointer_to_bool (v : t.Ptrofs) (b : Block) (a : type) (x y : attr)
    (sg : signedness) (m : Memory t) :
    semCast (.ptr b v) (.Tpointer a x) (.Tint .IBool sg y) m =
      if Mem.weak_valid_pointer m.raw b v.toNat then some (.int I32.one) else none := by
  cases t <;> rfl

end LCC.Target.Conversions
