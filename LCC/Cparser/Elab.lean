/-
  LCC — Lean C Compiler
  Port of cparser/Elab.ml (OCaml, unverified in CompCert too):
  elaboration from the `Cabs` parse tree to the C simplified, typed
  syntax tree (`LCC.C`).  Numbered references in doc-comments are to
  sections of the ISO C99 standard, as in the OCaml source.

  Deviations from the OCaml original (see `docs/progress/Elab.md`):
  - All of OCaml's global mutable state (`top_declarations`,
    `top_environment`, `global_defines`, the `Env` stamp counter, the
    `Diagnostics` counters) lives in `ElabState`/`DiagState`; the
    elaborator runs in `ElabM := StateT ElabState Diagnostics.Diag`.
  - The two forward references `elab_expr_f` / `elab_funbody_f` (OCaml
    `ref`s filled in later) become explicit function parameters
    (`ExprElab`, `FunbodyElab`) of the sections that need them; the knot
    is tied in `elab_expr` and `elab_definition`.
  - OCaml exceptions: `Env.Error` → `wrap` on `Env.M` results;
    `Wrong_attr_arg`, `Exit`, `No_default_init`, `Overflow`/`Bad_digit`
    → local `Except`/`Option` results.  `Abort` is the `Diag` monad's
    exception.
  - `Debug.insert_*_declaration` (DWARF debug-info bookkeeping) has no
    counterpart; the `debuginfo` flag of `emit_elab` is kept but unused.
  - Byte strings (`CStr`) are Lean `String`s whose characters are the
    byte values 0..255 (Latin-1 view), so `String.length` is the byte
    count as in OCaml.
  - `Env.initial ()` / `Env.is_builtin` read the builtins from
    `ElabState.initial` (an `Env.Initial` produced by `Env.set_builtins`)
    instead of OCaml's global `Env.Init`.
-/
import Std.Data.TreeSet
import LCC.Cparser.Cabs
import LCC.Cparser.Cabshelper
import LCC.Cparser.C
import LCC.Cparser.Diagnostics
import LCC.Cparser.Machine
import LCC.Cparser.Env
import LCC.Cparser.Cutil
import LCC.Cparser.Ceval
import LCC.Cparser.Cprint
import LCC.Cparser.Cflow
import LCC.Cparser.Checks
import LCC.Cparser.Cleanup

namespace LCC.Cparser.Elab

open LCC.C
open LCC.Cparser
open LCC.Cparser.Cutil
open LCC.Cparser.Diagnostics (warning_type)

/-! Name-resolution note: the `Cabs` types live directly in
`LCC.Cparser`, the enclosing namespace, so a bare `storage`, `constant`,
`attribute'`, `asm_operand`, `unary_operator`, `binary_operator` resolves
to the *Cabs* type; the `C` ones are always written `C.storage` etc. -/

/-! ## The elaboration monad (OCaml's global state) -/

/-- The former global `ref`s of `Elab.ml`, plus the `Env` stamp counter
    and the builtins. -/
structure ElabState : Type where
  /-- OCaml `Env.gensym` (threaded through `Env.fresh_ident`). -/
  gensym : Env.Gensym := {}
  /-- OCaml `Env.Init` (the builtins), read by `Env.initial`/`is_builtin`. -/
  initial : Env.Initial := {}
  /-- OCaml `top_declarations`: buffering of the result (reversed). -/
  top_declarations : List globdecl := []
  /-- OCaml `top_environment`: records the top declarations of functions
      and variables with external or internal linkage; used for analyzing
      "extern" declarations. -/
  top_environment : Env.t := Env.empty
  /-- OCaml `global_defines`: set of all globals with a definition. -/
  global_defines : Std.TreeSet String compare := {}

instance : Inhabited ElabState := ⟨{}⟩

/-- The elaboration monad: `ElabState` on top of the diagnostics monad. -/
abbrev ElabM (α : Type) : Type := StateT ElabState Diagnostics.Diag α

instance : Inhabited (ElabM α) := ⟨throw (default : Diagnostics.Abort)⟩

/-- `Env.fresh_ident`/`Env.new_scope` find the stamp counter here.  Low
    priority so that a bare `get`/`modify` keeps addressing `ElabState`. -/
instance (priority := low) : MonadStateOf Env.Gensym ElabM where
  get := return (← getThe ElabState).gensym
  set g := modifyThe ElabState fun s => { s with gensym := g }
  modifyGet f := do
    let s ← getThe ElabState
    let (a, g) := f s.gensym
    set { s with gensym := g }
    return a

/-! ## Utility functions -/

/-- OCaml `elab_loc`: translation of locations. -/
def elab_loc (l : loc) : location := (l.filename, Int.ofNat l.lineno)

/-- OCaml `fatal_error loc fmt` (the `Elab.ml` wrapper over
    `Diagnostics.fatal_error`). -/
def fatal_error (l : loc) (msg : String) : ElabM α :=
  Diagnostics.fatal_error (elab_loc l) msg

/-- OCaml `error loc fmt`. -/
def error (l : loc) (msg : String) : ElabM Unit :=
  Diagnostics.error (elab_loc l) msg

/-- OCaml `warning loc ty fmt`. -/
def warning (l : loc) (ty : warning_type) (msg : String) : ElabM Unit :=
  Diagnostics.warning (elab_loc l) ty msg

/-- OCaml `print_typ env fmt ty`: a type in quotes, with its expansion
    for typedef names and `<anonymous>` for anonymous composites. -/
def print_typ (env : Env.t) (ty : typ) : String :=
  let raw (t : typ) : String := Cprint.typ_raw {} t
  match ty with
  | .TNamed _ _ =>
      let ty' := unroll env ty
      if is_anonymous_type ty' then s!"'{raw ty}'"
      else s!"'{raw ty}' (aka '{raw ty'}')"
  | .TStruct id _ => if id.name == "" then "'struct <anonymous>'" else s!"'{raw ty}'"
  | .TUnion id _ => if id.name == "" then "'union <anonymous>'" else s!"'{raw ty}'"
  | .TEnum id _ => if id.name == "" then "'enum <anonymous>'" else s!"'{raw ty}'"
  | _ => s!"'{raw ty}'"

/-- OCaml `pp_field`. -/
def pp_field (id : String) : String := if id != "" then id else "<anonymous>"

/-- OCaml `wrap fn loc env arg` / `wrap2`: run an `Env` lookup, turning
    `Env.Error` into a fatal error.  (Lean's `Env` functions return
    `Env.M`, so the wrapper takes the result.) -/
def wrap (l : loc) (r : Env.M α) : ElabM α :=
  match r with
  | .ok a => pure a
  | .error msg => fatal_error l (Env.error_message msg)

/-- OCaml `add_global_define`. -/
def add_global_define (l : loc) (name : String) : ElabM Unit := do
  if (← getThe ElabState).global_defines.contains name then
    error l s!"redefinition of '{name}'"
  modifyThe ElabState fun s => { s with global_defines := s.global_defines.insert name }

/-- OCaml `is_global_defined`. -/
def is_global_defined (name : String) : ElabM Bool :=
  return (← getThe ElabState).global_defines.contains name

/-- OCaml `emit_elab ?debuginfo ?linkage env loc td`: buffer a global
    declaration; with `linkage`, also record it in `top_environment`.
    (`env` and `debuginfo` only served `Debug`, which has no
    counterpart.) -/
def emit_elab (_env : Env.t) (l : loc) (td : globdecl_desc)
    (_debuginfo : Bool := true) (linkage : Bool := false) : ElabM Unit := do
  let dec : globdecl := { gdesc := td, gloc := elab_loc l }
  modifyThe ElabState fun s =>
    let s := { s with top_declarations := dec :: s.top_declarations }
    if linkage then
      match td with
      | .Gdecl (.mk sto id ty _) =>
          { s with top_environment := Env.add_ident s.top_environment id sto ty }
      | .Gfundef f =>
          { s with top_environment :=
              Env.add_ident s.top_environment f.fd_name f.fd_storage (fundef_typ f) }
      | _ => s
    else s

/-- OCaml `reset ()`. -/
def reset : ElabM Unit :=
  modifyThe ElabState fun s =>
    { s with top_declarations := [], top_environment := Env.empty, global_defines := {} }

/-- OCaml `elaborated_program ()`: take the buffered declarations,
    reverse them and eliminate unreferenced declarations. -/
def elaborated_program : ElabM program := do
  let p := (← getThe ElabState).top_declarations
  modifyThe ElabState fun s => { s with top_declarations := [] }
  return Cleanup.program p

/-- OCaml `mmap`: monadic map for functions `env -> 'a -> 'b * env`. -/
def mmap (f : Env.t → α → ElabM (β × Env.t)) (env : Env.t) :
    List α → ElabM (List β × Env.t)
  | [] => return ([], env)
  | hd :: tl => do
      let (hd', env1) ← f env hd
      let (tl', env2) ← mmap f env1 tl
      return (hd' :: tl', env2)

/-- OCaml `mmap2_filter` (the `invalid_arg` case on lists of different
    lengths, impossible for our callers, stops at the shorter list). -/
def mmap2_filter (f : Env.t → α → β → ElabM (Option γ × Env.t)) (env : Env.t) :
    List α → List β → ElabM (List γ × Env.t)
  | a1 :: l1, a2 :: l2 => do
      let (opt_hd, env1) ← f env a1 a2
      let (tl, env2) ← mmap2_filter f env1 l1 l2
      return ((match opt_hd with | some hd => hd :: tl | none => tl), env2)
  | _, _ => return ([], env)

/-- OCaml `previous_def fn env arg`: a lookup that may fail (`Env.Error`
    ↦ `none`). -/
def previous_def (fn : Env.t → String → Env.M (ident × α)) (env : Env.t) (arg : String) :
    Option (ident × α) :=
  match fn env arg with
  | .ok r => some r
  | .error _ => none

/-- OCaml `redef fn env arg`: to detect redefinitions within the same
    scope. -/
def redef (fn : Env.t → String → Env.M (ident × α)) (env : Env.t) (arg : String) : Bool :=
  match previous_def fn env arg with
  | none => false
  | some (id, _) => Env.in_current_scope env id

/-! ## Auxiliaries for handling declarations and redeclarations -/

/-- OCaml `name_of_storage_class`. -/
def name_of_storage_class : C.storage → String
  | .Storage_default => "<default>"
  | .Storage_extern => "'extern'"
  | .Storage_static => "'static'"
  | .Storage_auto => "'auto'"
  | .Storage_register => "'register'"

/-- OCaml `combine_toplevel_definitions loc env s old_sto old_ty sto ty`. -/
def combine_toplevel_definitions (l : loc) (env : Env.t) (s : String)
    (old_sto : C.storage) (old_ty : typ) (sto : C.storage) (ty : typ) :
    ElabM (C.storage × typ) := do
  let new_ty ←
    match combine_types .AttrCompat env old_ty ty with
    | some new_ty => pure new_ty
    | none => do
        error l s!"redefinition of '{s}' with a different type: {print_typ env old_ty} vs {print_typ env ty}"
        pure ty
  if ← is_global_defined s then
    let old_attrs := attributes_of_type env old_ty
    let new_attrs := attributes_of_type env ty
    if !incl_attributes new_attrs old_attrs then
      warning l .Ignored_attributes "attribute declaration must precede definition"
  let new_sto ←
    -- The only case not allowed is removing static
    match old_sto, sto with
    | .Storage_static, .Storage_static
    | .Storage_extern, .Storage_extern
    | .Storage_default, .Storage_default => pure sto
    | _, .Storage_static => do
        error l s!"static declaration of '{s}' follows non-static declaration"
        pure sto
    | .Storage_static, _ => pure .Storage_static  -- Static stays static
    | .Storage_extern, _ =>
        pure (if is_function_type env new_ty then .Storage_extern else sto)
    | .Storage_default, .Storage_extern => do
        if (← is_global_defined s) && is_function_type env ty then
          warning l .Extern_after_definition
            "this extern declaration follows a non-extern definition and is ignored"
        pure .Storage_extern
    | _, .Storage_extern => pure old_sto
    -- "auto" and "register" don't appear in toplevel definitions.
    -- Normally this was checked earlier.  Generate error message
    -- instead of "assert false", just in case.
    | _, .Storage_auto | .Storage_auto, _
    | _, .Storage_register | .Storage_register, _ => do
        error l s!"unexpected {name_of_storage_class sto} declaration of '{s}'"
        pure sto
  return (new_sto, new_ty)

/-- OCaml `enter_or_refine_ident_base local loc env new_id sto ty`.
    Returns `(ident, storage, env, type, has linkage?)`. -/
def enter_or_refine_ident_base (loc_al : Bool) (l : loc) (env : Env.t) (new_id : ident)
    (sto : C.storage) (ty : typ) : ElabM (ident × C.storage × Env.t × typ × Bool) := do
  let s := new_id.name
  -- Check for illegal redefinitions:
  --   - a name that was previously a typedef
  --   - a variable that was already declared in the same local scope
  --     (unless both old and new declarations are extern)
  --   - an enum that was already declared in the same scope.
  -- Redefinition of a variable at global scope (or extern) is treated below.
  if redef Env.lookup_typedef env s then
    error l s!"redefinition of '{s}' as different kind of symbol"
  match previous_def Env.lookup_ident env s with
  | some (old_id, .II_ident old_sto _) =>
      if loc_al && Env.in_current_scope env old_id
         && !(sto == .Storage_extern && old_sto == .Storage_extern) then
        error l s!"redefinition of '{s}'"
  | some (old_id, .II_enum _) =>
      if Env.in_current_scope env old_id then
        error l s!"redefinition of '{s}' as different kind of symbol"
  | _ => pure ()
  -- For a block-scoped, "static" or "auto" or "register" variable,
  -- a new declaration is entered, and it has no linkage.
  if loc_al && (sto == .Storage_auto || sto == .Storage_register || sto == .Storage_static) then
    return (new_id, sto, Env.add_ident env new_id sto ty, ty, false)
  else
    -- For a file-scoped or "extern" variable, we need to check against
    -- prior declarations of this variable with internal or external linkage.
    -- The variable has linkage.
    let top := (← getThe ElabState).top_environment
    match previous_def Env.lookup_ident top s with
    | some (old_id, .II_ident old_sto old_ty) =>
        let (new_sto, new_ty) ← combine_toplevel_definitions l env s old_sto old_ty sto ty
        return (old_id, new_sto, Env.add_ident env old_id new_sto new_ty, new_ty, true)
    | _ =>
        return (new_id, sto, Env.add_ident env new_id sto ty, ty, true)

/-- OCaml `enter_or_refine_ident local loc env s sto ty`: for all
    declarations, block-scoped (`local = true`) or top-level. -/
def enter_or_refine_ident (loc_al : Bool) (l : loc) (env : Env.t) (s : String)
    (sto : C.storage) (ty : typ) : ElabM (ident × C.storage × Env.t × typ × Bool) := do
  enter_or_refine_ident_base loc_al l env (← Env.fresh_ident s) sto ty

/-- OCaml `enter_or_refine_function loc env id sto ty`: for function
    definitions (always global; the identifier is created in advance by
    the caller so that it is scoped to file scope). -/
def enter_or_refine_function (l : loc) (env : Env.t) (id : ident) (sto : C.storage) (ty : typ) :
    ElabM (ident × C.storage × Env.t × typ × Bool) :=
  enter_or_refine_ident_base false l env id sto ty

/-! ## Forward declarations (OCaml `elab_expr_f`, `elab_funbody_f`) -/

/-- Type of OCaml's `!elab_expr_f`: the expression elaborator, in
    constant-expression context. -/
abbrev ExprElab : Type := loc → Env.t → expression → ElabM (exp × Env.t)

/-- Type of OCaml's `!elab_funbody_f`: `elab_funbody return_typ vararg
    nonstatic_inline env body`. -/
abbrev FunbodyElab : Type := typ → Bool → Bool → Env.t → statement → ElabM stmt

/-! ## Elaboration of constants - C99 section 6.4.4 -/

/-- Signed 64-bit normalization (OCaml `int64` wraparound). -/
def signed64 (n : Int) : Int :=
  let r := n % 18446744073709551616
  if r ≥ 9223372036854775808 then r - 18446744073709551616 else r

/-- OCaml `has_suffix`. -/
def has_suffix (s suff : String) : Bool := s.endsWith suff
/-- OCaml `chop_last`. -/
def chop_last (s : String) (n : Nat) : String := (s.dropEnd n).toString
/-- OCaml `has_prefix`. -/
def has_prefix (s pref : String) : Bool := s.startsWith pref
/-- OCaml `chop_first`. -/
def chop_first (s : String) (n : Nat) : String := (s.drop n).toString

/-- OCaml `exception Overflow` / `exception Bad_digit` of `parse_int`. -/
inductive ParseIntError : Type where
  | Overflow
  | Bad_digit
deriving Repr, DecidableEq

/-- OCaml `parse_int base s`: parse the digits of an integer literal as
    an unsigned 64-bit number (returned as its signed 64-bit bit
    pattern, like OCaml's `int64`). -/
def parse_int (base : Nat) (s : String) : Except ParseIntError Int := do
  let max_val : Nat := -- (2^64-1) / base, unsigned
    match base with
    | 8 => 2305843009213693951
    | 10 => 1844674407370955161
    | _ => 1152921504606846975
  let mut v : Nat := 0
  for c in s.toList do
    let digit ←
      if '0' ≤ c && c ≤ '9' then pure (c.toNat - 48)
      else if 'A' ≤ c && c ≤ 'F' then pure (c.toNat - 55)
      else throw .Bad_digit
    if digit ≥ base then throw .Bad_digit
    if v > max_val then throw .Overflow
    -- because (2^64 - 1) % 10 = 5, not 9
    if base == 10 && v == max_val && digit > 5 then throw .Overflow
    v := v * base + digit
  return signed64 (Int.ofNat v)

/-- OCaml `integer_representable v ik` (`v` in signed 64-bit form). -/
def integer_representable (v : Int) (ik : ikind) : Bool :=
  let bitsize := sizeof_ikind ik * 8
  let signed := is_signed_ikind ik
  if bitsize ≥ 64 then
    !signed || (v ≥ 0 && v ≤ 0x7FFFFFFFFFFFFFFF)
  else if !signed then
    v ≥ 0 && v < (2 : Int) ^ bitsize
  else
    v ≥ 0 && v < (2 : Int) ^ (bitsize - 1)

/-- OCaml `elab_int_constant loc s0`. -/
def elab_int_constant (l : loc) (s0 : String) : ElabM (Int × ikind) := do
  let s := s0.toUpper
  -- Determine possible types and chop type suffix
  let (s, dec_kinds, hex_kinds) : String × List ikind × List ikind :=
    if has_suffix s "ULL" || has_suffix s "LLU" then
      (chop_last s 3, [.IULongLong], [.IULongLong])
    else if has_suffix s "LL" then
      (chop_last s 2, [.ILongLong], [.ILongLong, .IULongLong])
    else if has_suffix s "UL" || has_suffix s "LU" then
      (chop_last s 2, [.IULong, .IULongLong], [.IULong, .IULongLong])
    else if has_suffix s "L" then
      (chop_last s 1, [.ILong, .ILongLong], [.ILong, .IULong, .ILongLong, .IULongLong])
    else if has_suffix s "U" then
      (chop_last s 1, [.IUInt, .IULong, .IULongLong], [.IUInt, .IULong, .IULongLong])
    else
      (s, [.IInt, .ILong, .ILongLong], [.IInt, .IUInt, .ILong, .IULong, .ILongLong, .IULongLong])
  -- Determine base
  let (s, base) : String × Nat :=
    if has_prefix s "0X" then (chop_first s 2, 16)
    else if has_prefix s "0" then (chop_first s 1, 8)
    else (s, 10)
  -- Parse digits
  let v ←
    match parse_int base s with
    | .ok v => pure v
    | .error .Overflow => do
        error l s!"integer literal '{s0}' is too large to be represented in any integer type"
        pure 0
    | .error .Bad_digit =>
        -- error loc "bad digit in integer literal '%s'" s0;  (Is caught earlier)
        pure 0
  -- Find smallest allowable type that fits
  let ty ←
    match (if base == 10 then dec_kinds else hex_kinds).find? (integer_representable v) with
    | some ty => pure ty
    | none => do
        error l s!"integer literal '{s0}' is too large to be represented in a signed integer type.  Consider marking it as unsigned, or writing it in hexadecimal."
        pure .IInt
  return (v, ty)

/-- OCaml `elab_float_constant f`.  (The lexer only produces the
    suffixes `l`/`L`/`f`/`F`; anything else is treated as `double`, where
    OCaml has `assert false`.) -/
def elab_float_constant (f : floatInfo) : float_cst × fkind :=
  let ty : fkind :=
    match f.suffix_FI with
    | some "l" | some "L" => .FLongDouble
    | some "f" | some "F" => .FFloat
    | _ => .FDouble
  let v : float_cst := {
    hex := f.isHex_FI
    intPart := f.integer_FI.getD "0"
    fracPart := f.fraction_FI.getD "0"
    exp := f.exponent_FI.getD "0" }
  (v, ty)

/-- Uppercase hexadecimal rendering (OCaml `%LX`). -/
def hexUpper (n : Nat) : String := (String.ofList (Nat.toDigits 16 n)).toUpper

/-- OCaml `check_char_range loc ikind chars`. -/
def check_char_range (l : loc) (ik : ikind) (chars : List char_code) : ElabM Unit := do
  let max : Nat := 2 ^ (sizeof_ikind ik * 8)
  for c in chars do
    if c ≥ max then error l s!"escape sequence 0x{hexUpper c} is out of range"

/-- OCaml `ikind_of_encoding`. -/
def ikind_of_encoding : encoding → ikind
  | .EncNone => .IChar
  | .EncWide => wchar_ikind ()
  | .EncU16 => .IUShort
  | .EncU32 => .IUInt
  | .EncUTF8 => .IChar

/-- Is the encoding `EncNone`? (`Cabs.encoding` has no `DecidableEq`.) -/
def encoding.isNone : encoding → Bool
  | .EncNone => true
  | _ => false

/-- OCaml `elab_char_constant loc enc chars`. -/
def elab_char_constant (l : loc) (enc : encoding) (chars : List char_code) : ElabM (Int × ikind) := do
  let len := chars.length
  -- We support multi-character constants for EncNone character literals only.
  -- We treat them as big-endian numbers in base 256.
  let v : Int ←
    match chars, enc with
    | [], _ => do error l "empty character constant"; pure 0
    | [c], _ => pure (signed64 (Int.ofNat c))
    | _, .EncNone =>
        if len > Machine.config.sizeof_int then do
          error l s!"{len}-character constant too long, overflows its type"
          pure 0
        else do
          check_char_range l .IUChar chars
          pure (signed64 (Int.ofNat (chars.foldl (fun acc d => acc * 256 + d) 0)))
    | _, _ => do error l s!"{len}-character constant not supported"; pure 0
  -- C11 6.4.4.4 items 10 and 11:
  --   normal single-character constant -> represent at type char
  --   multi-character constant -> represent at type int
  --   L character constant -> represent at type wchar_t
  --   u character constant -> represent at type char16_t
  --   U character constant -> represent at type char32_t
  let ik := if encoding.isNone enc && len > 1 then .IInt else ikind_of_encoding enc
  let v' := Ceval.normalize_int v ik
  if v' != v then
    warning l .Constant_conversion
      s!"overflow in character constant, changes value from {v} to {v'}"
  return (v', ik)

/-- OCaml `elab_string_literal loc enc chars`.  Narrow strings become a
    `CStr` whose characters are the byte values (see the header). -/
def elab_string_literal (l : loc) (enc : encoding) (chars : List char_code) : ElabM C.constant := do
  let ik := ikind_of_encoding enc
  check_char_range l ik chars
  match enc with
  | .EncNone | .EncUTF8 =>
      return .CStr (String.ofList (chars.map fun c => Char.ofNat (c % 256)))
  | .EncWide | .EncU16 | .EncU32 =>
      return .CWStr (chars.map fun c => signed64 (Int.ofNat c)) ik

/-- OCaml `warn_C11_literals loc enc kind`. -/
def warn_C11_literals (l : loc) (enc : encoding) (kind : String) : ElabM Unit :=
  let warn (e : String) := warning l .Celeven_extension s!"'{e}' {kind} are a C11 extension"
  match enc with
  | .EncNone | .EncWide => pure ()
  | .EncUTF8 => warn "u8"
  | .EncU16 => warn "u"
  | .EncU32 => warn "U"

/-- OCaml `elab_constant loc cst`. -/
def elab_constant (l : loc) : constant → ElabM C.constant
  | .CONST_INT s => do
      let (v, ik) ← elab_int_constant l s
      return .CInt v ik s
  | .CONST_FLOAT f =>
      let (v, fk) := elab_float_constant f
      return .CFloat v fk
  | .CONST_CHAR enc s => do
      warn_C11_literals l enc "character constants"
      let ik : ikind :=
        match enc with
        | .EncNone => .IInt
        | .EncWide => wchar_ikind ()
        | .EncU16 => .IUShort
        | .EncU32 => .IUInt
        | .EncUTF8 => .IInt  -- OCaml: assert false (the lexer never produces it)
      let (v, _) ← elab_char_constant l enc s
      return .CInt v ik ""
  | .CONST_STRING wide s => do
      warn_C11_literals l wide "string literals"
      elab_string_literal l wide s

/-- OCaml `elab_simple_string loc enc chars`. -/
def elab_simple_string (l : loc) (enc : encoding) (chars : List char_code) : ElabM String := do
  match ← elab_string_literal l enc chars with
  | .CStr s => pure s
  | _ => do error l "cannot use wide string literal in 'asm'"; pure ""

/-! ## Elaboration and checking of static assertions -/

/-- OCaml `elab_static_assert env exp loc_exp msg loc_msg loc`. -/
def elab_static_assert (ee : ExprElab) (env : Env.t) (e : expression) (loc_exp : loc)
    (msg : constant) (loc_msg : loc) (l : loc) : ElabM Unit := do
  let (e, env) ← ee loc_exp env e
  match Ceval.integer_expr env e with
  | none =>
      error loc_exp "expression in static assertion is not an integer constant"
  | some n =>
      if n == 0 then
        match ← elab_constant loc_msg msg with
        | .CStr s => error l s!"static assertion failed: \"{s}\""
        | _ =>
            -- This can happen with a wide string literal
            error l "static assertion failed (cannot display associated message)"

/-! ## Elaboration of type expressions, type specifiers, name declarations -/

/-! ### Elaboration of attributes -/

/-- OCaml `elab_attr_arg loc env a`; `none` ↔ `raise Wrong_attr_arg`. -/
def elab_attr_arg (ee : ExprElab) (l : loc) (env : Env.t) (a : expression) :
    ElabM (Option attr_arg) := do
  match a with
  | .VARIABLE s =>
      match Env.lookup_ident env s with
      | .ok (_, .II_ident _ _) => return some (.AIdent s)
      | .ok (_, .II_enum v) => return some (.AInt v)
      | .error _ => return some (.AIdent s)
  | _ =>
      let (b, env) ← ee l env a
      match Ceval.constant_expr env b.etyp b with
      | some (.CInt n _ _) => return some (.AInt n)
      | some (.CStr s) => return some (.AString s)
      | _ => return none

/-- OCaml `elab_gcc_attr_word`. -/
def elab_gcc_attr_word : gcc_attribute_word → String
  | .GCC_ATTR_IDENT s => s
  | .GCC_ATTR_CONST => "const"
  | .GCC_ATTR_PACKED => "__packed__"

/-- OCaml `elab_gcc_attr loc env a`. -/
def elab_gcc_attr (ee : ExprElab) (l : loc) (env : Env.t) : gcc_attribute → ElabM attributes
  | .GCC_ATTR_EMPTY => return []
  | .GCC_ATTR_NOARGS w =>
      let v := elab_gcc_attr_word w
      return [.Attr v []]
  | .GCC_ATTR_ARGS w args => do
      let v := elab_gcc_attr_word w
      let mut ok := true
      let mut res : List attr_arg := []
      for a in args do
        match ← elab_attr_arg ee l env a with
        | some x => res := res ++ [x]
        | none => ok := false
      if ok then return [.Attr v res]
      else do
        warning l .Unknown_attribute s!"unknown attribute '{v}' ignored"
        return []

/-- OCaml `is_power_of_two`. -/
def is_power_of_two (n : Int) : Bool := n > 0 && Int.land n (n - 1) == 0

/-- OCaml `check_alignment loc n`: check an alignment parameter. -/
def check_alignment (l : loc) (n : Int) : ElabM Bool := do
  if !(is_power_of_two n || n == 0) then
    error l s!"requested alignment {n} is not a power of 2"
    return false
  -- OCaml: `n <> Int64.of_int (Int64.to_int n)` (63-bit OCaml ints)
  else if n < -4611686018427387904 || n > 4611686018427387903 then
    error l s!"requested alignment {n} is too large"
    return false
  else
    return true

/-- OCaml `enter_gcc_attr loc a`: process GCC attributes that have
    special significance ("aligned" and "packed"). -/
def enter_gcc_attr (l : loc) (a : C.attribute') : ElabM attributes := do
  match a with
  | .Attr "aligned" args | .Attr "__aligned__" args =>
      match args with
      | [.AInt n] => return (if ← check_alignment l n then [a] else [])
      | [_] => do error l "requested alignment is not an integer constant"; return []
      | [] => return []  -- Use default alignment, like gcc does
      | _ => do error l "'aligned' attribute takes no more than 1 argument"; return []
  | .Attr "packed" args | .Attr "__packed__" args =>
      match args with
      | [] => return [a]
      | [.AInt n] => return (if ← check_alignment l n then [a] else [])
      | [.AInt n, .AInt p] =>
          return (if (← check_alignment l n) && (← check_alignment l p) then [a] else [])
      | [.AInt n, .AInt p, .AInt q] =>
          if q == 0 || q == 1 then
            return (if (← check_alignment l n) && (← check_alignment l p) then [a] else [])
          else do error l "ill-formed 'packed' attribute"; return []
      | _ => do error l "ill-formed 'packed' attribute"; return []
  | _ => return [a]

/-- OCaml `elab_attribute env a`. -/
def elab_attribute (ee : ExprElab) (env : Env.t) : attribute' → ElabM attributes
  | .GCC_ATTR al l => do
      let mut res : attributes := []
      for ga in al do
        for a in ← elab_gcc_attr ee l env ga do
          res := add_attributes res (← enter_gcc_attr l a)
      return res
  | .PACKED_ATTR args l => do
      let mut ok := true
      let mut res : List attr_arg := []
      for a in args do
        match ← elab_attr_arg ee l env a with
        | some x => res := res ++ [x]
        | none => ok := false
      if ok then enter_gcc_attr l (.Attr "__packed__" res)
      else do error l "ill-formed 'packed' attribute"; return []
  | .ALIGNAS_ATTR [a] l => do
      warning l .Celeven_extension "'_Alignas' is a C11 extension"
      match ← elab_attr_arg ee l env a with
      | some (.AInt n) =>
          return (if ← check_alignment l n then [.AAlignas n] else [])
      | some _ => do error l "requested alignment is not an integer constant"; return []
      | none => do error l "bad _Alignas value"; return []
  | .ALIGNAS_ATTR _ l => do
      error l "_Alignas takes no more than 1 argument"
      return []

/-- OCaml `elab_attributes env al`. -/
def elab_attributes (ee : ExprElab) (env : Env.t) (al : List attribute') : ElabM attributes := do
  let mut res : attributes := []
  for a in al do
    res := add_attributes res (← elab_attribute ee env a)
  return res

/-- OCaml `warn_if_reduced_alignment loc ~actual ~natural`: warning for
    alignment requests that reduce the alignment below the natural
    alignment. -/
def warn_if_reduced_alignment (l : loc) (actual natural : Option Nat) : ElabM Unit :=
  match actual, natural with
  | some act, some nat =>
      if act < nat then
        warning l .Reduced_alignment
          s!"requested alignment ({act}) is less than natural alignment ({nat})"
      else pure ()
  | _, _ => pure ()

/-- OCaml `check_reduced_alignment loc env typ`. -/
def check_reduced_alignment (l : loc) (env : Env.t) (ty : typ) : ElabM Unit :=
  warn_if_reduced_alignment l (alignof env ty) (alignof env (erase_attributes_type env ty))

/-! ### Auxiliaries for typespec / declarator elaboration -/

/-- OCaml `typespec_rank` ("Don't change this"). -/
def typespec_rank : typeSpecifier → Nat
  | .Tvoid => 0
  | .Tsigned => 1
  | .Tunsigned => 2
  | .Tchar => 3
  | .Tshort => 4
  | .Tlong => 5
  | .Tint => 6
  | .Tfloat => 8
  | .Tdouble => 9
  | .T_Bool => 10
  | _ => 11  -- There should be at most one of the others

/-- OCaml `typespec_order` as a `≤` test for the stable `List.mergeSort`. -/
def typespec_le (t1 t2 : typeSpecifier) : Bool := typespec_rank t1 ≤ typespec_rank t2

/-- OCaml `get_nontype_attrs env ty`: remove the non-type-related
    attributes from the given type and return those attributes
    separately.  If the type is a function type, keep function-related
    attributes attached to the type. -/
def get_nontype_attrs (env : Env.t) (ty : typ) : typ × attributes :=
  let to_be_removed (a : C.attribute') : Bool :=
    match class_of_attribute a with
    | .Attr_type => false
    | .Attr_function => !is_function_type env ty
    | _ => true
  let nta := (attributes_of_type_no_expand ty).filter to_be_removed
  (remove_attributes_type env nta ty, nta)

/-- OCaml `check_bitfield loc env id ty ik n`: auxiliary for elaborating
    bitfield declarations. -/
def check_bitfield (l : loc) (env : Env.t) (id : String) (ty : typ) (ik : ikind) (n : Int) :
    ElabM (Option Int) := do
  let max : Int := Int.ofNat (sizeof_ikind ik * 8)
  if n < 0 then
    error l s!"bit-field '{pp_field id}' has negative width ({n})"
    return none
  else if n > max then
    error l s!"size of bit-field '{pp_field id}' ({n} bits) exceeds its type ({max} bits)"
    return none
  else if n == 0 && id != "" then
    error l s!"named bit-field '{pp_field id}' has zero width"
    return none
  else
    match unroll env ty with
    | .TEnum eid _ =>
        let info ← wrap l (Env.find_enum env eid)
        let w := n.toNat
        let representable (sg : Bool) : Bool :=
          info.ei_members.all fun (_, v, _) => Cutil.int_representable v w sg
        if !(representable false || representable true) then
          warning l .Unnamed
            s!"not all values of type 'enum {eid.name}' can be represented in bit-field '{pp_field id}' ({w} bits are not enough)"
    | _ => pure ()
    return some n

-- TODO(elab-next): elab_specifier / elab_type_declarator / struct-union-enum
-- TODO(elab-next): initializers
-- TODO(elab-next): elab_expr
-- TODO(elab-next): declarations / elab_fundef
-- TODO(elab-next): statements / elab_file

end LCC.Cparser.Elab
