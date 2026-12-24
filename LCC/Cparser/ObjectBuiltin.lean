/-
  Builtin functions in a model of the library. Those with a semantics in
  CompCert have this semantics. The others count zeros or do nothing.
-/
import LCC.Cparser.ObjectModel

namespace LCC.Cparser.CSemantics.Objects

def Arg.value : Arg → Option Val
  | .int n => some (.Vint n)
  | .long n => some (.Vlong n)
  | .float x => some (.Vfloat x)
  | .single x => some (.Vsingle x)
  | .pointer => none

theorem Arg.value_of {v w : Val} {a : Arg} (h : Arg.of v = some a) (k : a.value = some w) :
    w = v := by
  cases v <;> cases h <;> cases k <;> rfl

theorem args_value : ∀ {vs ws : List Val} {as : List Arg}, vs.mapM Arg.of = some as →
    as.mapM Arg.value = some ws → ws = vs
  | [], _, _, h, k => by cases h; cases k; rfl
  | v :: vs, _, _, h, k => by
      simp only [List.mapM_cons, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨a, ha, as, has, rfl⟩ := h
      simp only [List.mapM_cons, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at k
      obtain ⟨w, hw, ws, hws, rfl⟩ := k
      rw [Arg.value_of ha hw, args_value has hws]

/-- The zero bits above the highest one. -/
def leading (width n : Nat) : Reader Answer :=
  if n = 0 then .fail else .done { value := .Vint (I32.repr (width - 1 - Nat.log2 n)) }

/-- The zero bits below the lowest one. -/
def trailing (width n : Nat) : Reader Answer :=
  match (List.range width).find? n.testBit with
  | some i => .done { value := .Vint (I32.repr i) }
  | none => .fail

/-- Builtin functions that CompCert treats as unknown. -/
def counting : Library := fun name _ args =>
  match name, args with
  | "__builtin_clz", [.int n] => leading 32 n.toNat
  | "__builtin_clzl", [.long n] | "__builtin_clzll", [.long n] => leading 64 n.toNat
  | "__builtin_ctz", [.int n] => trailing 32 n.toNat
  | "__builtin_ctzl", [.long n] | "__builtin_ctzll", [.long n] => trailing 64 n.toNat
  | "__builtin_expect", [.long n, .long _] => .done { value := .Vlong n }
  | "__builtin_membar", [] => .done { value := .Vundef }
  | _, _ => .fail

/-- `L` with all builtin functions. -/
def Library.builtins (L : Library) : Library := fun name sg args =>
  match lookup_builtin_function name sg with
  | some f =>
      match (args.mapM Arg.value).bind fun vs => builtin_function_sem f vs with
      | some v => .done { value := v }
      | none => .fail
  | none => if builtinNames.contains name then counting name sg args else L name sg args

/-- A builtin function that CompCert knows has CompCert's meaning. -/
theorem Library.builtins_known {L : Library} {name : String} {sg : Signature}
    {f : builtin_function} (known : lookup_builtin_function name sg = some f)
    {vs : List Val} {m m' : Mem} {v : Val} {X : Log}
    (h : L.builtins.model name sg vs m = some (v, m', X)) :
    builtin_function_sem f vs = some v ∧ m' = m ∧ X = [] := by
  obtain ⟨as, a, Y, has, hr, -, rfl, rfl, rfl⟩ := Library.model_iff.mp h
  simp only [Library.builtins, known] at hr
  split at hr
  · rename_i w hw
    obtain ⟨ws, hws, hw⟩ := Option.bind_eq_some_iff.mp hw
    cases args_value has hws
    cases hr
    exact ⟨hw, rfl, rfl⟩
  · cases hr

/-! ## Functions of math.h -/

/-- The functions whose results the C library defines exactly. A square root of
    a negative number would also set `errno`. -/
def exact : Library := fun name _ args =>
  match name, args with
  | "fabs", [.float x] => .done { value := .Vfloat x.abs }
  | "fabsf", [.single x] => .done { value := .Vsingle x.abs }
  | "sqrt", [.float x] =>
      if Float.cmp .Cge x Float.zero then .done { value := .Vfloat x.sqrt } else .fail
  | "sqrtf", [.single x] =>
      if Float32'.cmp .Cge x Float32'.zero then .done { value := .Vsingle x.sqrt } else .fail
  | _, _ => .fail

/-- `L` with these functions. -/
def Library.math (L : Library) : Library := fun name sg args =>
  if ["fabs", "fabsf", "sqrt", "sqrtf"].contains name then exact name sg args else L name sg args

/-- They have the meaning of the builtin functions. -/
theorem exact_builtin {sg : Signature} {x : Float} {y : Float32'} {a : Answer} :
    (exact "fabs" sg [.float x] = .done a →
      builtin_function_sem (.BI_standard .BI_fabs) [.Vfloat x] = some a.value) ∧
    (exact "fabsf" sg [.single y] = .done a →
      builtin_function_sem (.BI_standard .BI_fabsf) [.Vsingle y] = some a.value) ∧
    (exact "sqrt" sg [.float x] = .done a →
      builtin_function_sem (.BI_standard .BI_fsqrt) [.Vfloat x] = some a.value) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · cases h; rfl
  · cases h; rfl
  · simp only [exact] at h
    split at h
    · cases h; rfl
    · cases h

end LCC.Cparser.CSemantics.Objects
