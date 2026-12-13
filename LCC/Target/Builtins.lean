/-
  Common/Builtins and the per-architecture Builtins1 tables. A platform
  builtin carries its target, so it cannot be selected on another ISA.
-/
import LCC.Target.Operators
import LCC.Target.Float
import LCC.Common.Builtins

namespace LCC.Target.Builtins

open Typ Xtype

inductive PowerBuiltin where
  | isel | uisel | isel64 | uisel64 | bsel
  | mulhw | mulhwu | mulhd | mulhdu
  deriving DecidableEq

namespace PowerBuiltin

def table : List (String × PowerBuiltin) :=
  [("__builtin_isel", .isel), ("__builtin_uisel", .uisel),
   ("__builtin_isel64", .isel64), ("__builtin_uisel64", .uisel64),
   ("__builtin_bsel", .bsel), ("__builtin_mulhw", .mulhw),
   ("__builtin_mulhwu", .mulhwu), ("__builtin_mulhd", .mulhd),
   ("__builtin_mulhdu", .mulhdu)]

def sig : PowerBuiltin → Signature
  | .isel | .uisel => ⟨[Xint, Xint, Xint], Xint, cc_default⟩
  | .isel64 | .uisel64 => ⟨[Xint, Xlong, Xlong], Xlong, cc_default⟩
  | .bsel => ⟨[Xint, Xint, Xint], Xbool, cc_default⟩
  | .mulhw | .mulhwu => ⟨[Xint, Xint], Xint, cc_default⟩
  | .mulhd | .mulhdu => ⟨[Xlong, Xlong], Xlong, cc_default⟩

def select {α : Type} (c : Int32) (x y : α) : α := if I32.eq c I32.zero then y else x

def selectBool (c x y : Int32) : { n : Int32 // n = I32.zero ∨ n = I32.one } :=
  if I32.eq (select c x y) I32.zero then ⟨I32.zero, .inl rfl⟩
  else ⟨I32.one, .inr rfl⟩

/-- Reuse the proved numerical builtin constructors, including their
    semantic type and value-injection obligations. -/
def sem (b : PowerBuiltin) : builtin_sem b.sig.sig_res :=
  match b with
  | .isel | .uisel => mkbuiltin_n3t Tint Tint Tint Xint select
  | .isel64 | .uisel64 => mkbuiltin_n3t Tint Tlong Tlong Xlong select
  | .bsel => mkbuiltin_n3t Tint Tint Tint Xbool selectBool
  | .mulhw => mkbuiltin_n2t Tint Tint Xint I32.mulhs
  | .mulhwu => mkbuiltin_n2t Tint Tint Xint I32.mulhu
  | .mulhd => mkbuiltin_n2t Tlong Tlong Xlong I64.mulhs
  | .mulhdu => mkbuiltin_n2t Tlong Tlong Xlong I64.mulhu

theorem sem_inject (b : PowerBuiltin) {j : Meminj} {xs ys : List Val}
    (h : Val.inject_list j xs ys) : val_opt_inject j (b.sem xs) (b.sem ys) :=
  b.sem.bs_inject j xs ys h

end PowerBuiltin

inductive Known : Target → Type where
  | standard {t} (b : standard_builtin) : Known t
  | x86_32 {os} (b : platform_builtin) : Known (.x86_32 os)
  | x86_64 {os} (b : platform_builtin) : Known (.x86_64 os)
  | powerpc {model system} (b : PowerBuiltin) : Known (.powerpc model system)

def Known.sig {t : Target} : Known t → Signature
  | .standard b => standard_builtin_sig b
  | .x86_32 b | .x86_64 b => platform_builtin_sig b
  | .powerpc b => b.sig

def lookupPlatform (name : String) (sg : Signature) : (t : Target) → Option (Known t)
  | .x86_32 _ => (lookup_builtin platform_builtin_sig name sg platform_builtin_table).map .x86_32
  | .x86_64 _ => (lookup_builtin platform_builtin_sig name sg platform_builtin_table).map .x86_64
  | .powerpc .. => (lookup_builtin PowerBuiltin.sig name sg PowerBuiltin.table).map .powerpc
  | .arm .. | .aarch64 .. | .rv32 | .rv64 => none

def lookup (t : Target) (name : String) (sg : Signature) : Option (Known t) :=
  match lookup_builtin standard_builtin_sig name sg standard_builtin_table with
  | some b => some (.standard b)
  | none => lookupPlatform name sg t

theorem lookup_sig {t : Target} {name : String} {sg : Signature} {b : Known t}
    (h : lookup t name sg = some b) : b.sig = sg := by
  unfold lookup at h
  split at h
  · rename_i hs
    cases h
    exact lookup_builtin_sig standard_builtin_sig _ _ _ _ hs
  · cases t <;> simp only [lookupPlatform] at h <;> try contradiction
    all_goals
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
      have hh := lookup_builtin_sig _ _ _ _ _ hx
      exact hh

def ofBuiltin : builtin_function → Known built
  | .BI_standard b => .standard b
  | .BI_platform b => .x86_64 b

theorem lookup_built (name : String) (sg : Signature) :
    lookup built name sg = (lookup_builtin_function name sg).map ofBuiltin := by
  unfold lookup lookup_builtin_function
  cases lookup_builtin standard_builtin_sig name sg standard_builtin_table <;>
    cases hp : lookup_builtin platform_builtin_sig name sg platform_builtin_table <;>
    simp [built, lookupPlatform, ofBuiltin, hp]

/-- The byte-swap builtins are defined via target byte encodings. Reversal
    commutes with changing byte order. -/
theorem swap_int (t : Target) (n : Nat) (x : Int) :
    t.decode_int (t.encode_int n x).reverse =
    LCC.decode_int (LCC.encode_int n x).reverse := by
  unfold decode_int encode_int rev_if_be LCC.decode_int LCC.encode_int LCC.rev_if_be
  cases t.big_endian <;> simp [Archi.big_endian]

def normalize (t : Target) (ty : Typ) (v : Val) : Val :=
  let v := (Value.ofVal t v).toVal
  match v, ty with
  | Vptr .., .Tint | Vptr .., .Tany32 => if t.ptr64 then Vundef else v
  | Vptr .., .Tlong => if t.ptr64 then v else Vundef
  | _, _ => Val.normalize v ty

theorem normalize_built (ty : Typ) (v : Val) : normalize built ty v = Val.normalize v ty := by
  simp only [normalize, Value.toVal_ofVal_built]
  cases v <;> cases ty <;> rfl

theorem normalize_pointer (t : Target) (b : Block) (d : t.Ptrofs) :
    normalize t t.Tptr (Vptr b (d.setWidth 64)) = Vptr b (d.setWidth 64) := by
  change normalize t t.Tptr (Value.ptr (t := t) b d).toVal = _
  unfold normalize
  rw [Value.ofVal_toVal]
  cases t <;> rfl

def standard (t : Target) (b : standard_builtin) : List Val → Option Val :=
  match b with
  | .BI_select ty => fun args =>
    match args with
    | [Vint n, x, y] => some (normalize t ty (if I32.eq n I32.zero then y else x))
    | _ => none
  | .BI_fsqrt => (mkbuiltin_n1t Tfloat Xfloat (fp64.sqrt t)).bs_sem
  | .BI_addl => fun args =>
    match args with
    | [x,y] => some ((Value.ofVal t x).addl (Value.ofVal t y)).toVal
    | _ => none
  | .BI_subl => fun args =>
    match args with
    | [x,y] => some ((Value.ofVal t x).subl (Value.ofVal t y)).toVal
    | _ => none
  | .BI_fabs | .BI_fabsf | .BI_negl | .BI_mull
  | .BI_i16_bswap | .BI_i32_bswap | .BI_i64_bswap | .BI_unreachable
  | .BI_i64_umulh | .BI_i64_smulh | .BI_i64_sdiv | .BI_i64_udiv
  | .BI_i64_smod | .BI_i64_umod | .BI_i64_shl | .BI_i64_shr | .BI_i64_sar
  | .BI_i64_dtos | .BI_i64_dtou | .BI_i64_stod | .BI_i64_utod
  | .BI_i64_stof | .BI_i64_utof => (standard_builtin_sem b).bs_sem

theorem standard_built (b : standard_builtin) (args : List Val) :
    standard built b args = standard_builtin_sem b args := by
  cases b <;> try rfl
  case BI_select ty =>
    simp only [standard, normalize_built]
    rfl
  case BI_addl =>
    simp only [standard, Value.addl_built, Value.toVal_ofVal_built]
    rfl
  case BI_subl =>
    simp only [standard, Value.subl_built, Value.toVal_ofVal_built]
    rfl

def Known.eval {t : Target} : Known t → List Val → Option Val
  | .standard b => Builtins.standard t b
  | .x86_32 b | .x86_64 b => (platform_builtin_sem b).bs_sem
  | .powerpc b => b.sem.bs_sem

theorem eval_built (b : builtin_function) (args : List Val) :
    (ofBuiltin b).eval args = builtin_function_sem b args := by
  cases b with
  | BI_standard b => exact standard_built b args
  | BI_platform b => rfl

end LCC.Target.Builtins
