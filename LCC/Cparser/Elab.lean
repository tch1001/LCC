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
  - `Debug.insert_*_declaration` updates an explicit
    `DebugInformation.State` when `ElabState.debugEnabled` is true.  This
    replaces the source's process-global callback implementation and lets the
    caller thread declaration and scope state into later frontend passes.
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
import LCC.Debug.DebugInformation

namespace LCC.Cparser.Elab

open LCC.C
open LCC.Cparser
open LCC.Cparser.Cutil
open LCC.Cparser.Diagnostics (warning_type)

deriving instance Repr for floatInfo, encoding, structOrUnion, typeSpecifier,
  storage, cvspec, funspec, spec_elem, decl_type, parameter, field_group, name,
  init_name, Cparser.binary_operator, Cparser.unary_operator, expression,
  constant, init_expression, initwhat, attribute', gcc_attribute,
  gcc_attribute_word, Cparser.asm_operand, definition, statement, for_clause
deriving instance Repr for type_name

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
  /-- Immutable counterpart of the custom attribute table initialized by
      upstream `Frontend.init`.  Callers can replace or extend it per run. -/
  attributeRegistry : attribute_registry := frontend_attribute_registry
  /-- Whether source `Debug.insert_*_declaration` callbacks are active.  The
      default preserves the former no-op behavior and CompCert's `-g0` path. -/
  debugEnabled : Bool := false
  /-- Persistent declaration/type/local/scope state shared with C2C and the
      later debug pipeline.  Existing scope records are preserved while Elab
      appends its declaration effects. -/
  debugState : LCC.Debug.DebugInformation.State :=
    LCC.Debug.DebugInformation.initial_state
  /-- Ordered callbacks emitted by the cleanup pass that produced the current
      elaborated program.  The order is exactly `Cleanup.programWithEvents`'s
      traversal order so later frontend stages can replay the real removals. -/
  cleanupRemovalEvents : List Cleanup.RemovalEvent := []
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

/-- Read the explicit debug collector state for handoff to later frontend
    passes. -/
def getDebugState : ElabM LCC.Debug.DebugInformation.State :=
  return (← getThe ElabState).debugState

/-- Replace the explicit debug collector state, e.g. with compiler-unit or
    pre-Elab scope metadata prepared by a driver. -/
def setDebugState (debugState : LCC.Debug.DebugInformation.State) : ElabM Unit :=
  modifyThe ElabState fun state => { state with debugState }

/-- Enable or disable the declaration callbacks without discarding collector
    state already produced by another frontend phase. -/
def setDebugEnabled (enabled : Bool) : ElabM Unit :=
  modifyThe ElabState fun state => { state with debugEnabled := enabled }

/-- Replace the per-run custom attribute registry without process-global
    mutation. -/
def setAttributeRegistry (registry : attribute_registry) : ElabM Unit :=
  modifyThe ElabState fun state => { state with attributeRegistry := registry }

/-- Apply top-level attributes with the current per-run classification. -/
private def addAttributesType (attrs : attributes) (ty : typ) : ElabM typ := do
  return add_attributes_type_in (← getThe ElabState).attributeRegistry attrs ty

/-! ## Utility functions -/

/-- OCaml `elab_loc`: translation of locations. -/
def elab_loc (l : loc) : location := (l.filename, Int.ofNat l.lineno)

/-- OCaml `fatal_error loc fmt` (the `Elab.ml` wrapper over
    `Diagnostics.fatal_error`). -/
def fatal_error (l : loc) (msg : String) : ElabM α :=
  Diagnostics.fatal_error (elab_loc l) msg

/-- A conservative recursion budget derived from the complete source subtree.
    The multiplier covers the small, fixed number of elaborator helper calls
    made for each source constructor; the budget therefore grows with input
    nesting instead of imposing a fixed limit on valid C programs. -/
private def sourceRecursionFuel (sourceSize : Nat) : Nat :=
  64 * (sourceSize + 1)

/-- Consume one unit of elaboration fuel.  Exhaustion is an explicit fatal
    diagnostic, never a successful truncated elaboration.  Returning the
    predecessor together with its proof lets Lean check every recursive SCC. -/
private def takeRecursionFuel (l : loc) (what : String) :
    (fuel : Nat) → ElabM { next : Nat // next < fuel }
  | 0 => fatal_error l s!"{what} recursion exceeded its source-derived bound"
  | fuel + 1 => pure ⟨fuel, Nat.lt_succ_self fuel⟩

/-! Executable source-derived bounds for recursive elaboration.  The generated
    `SizeOf` functions for the mutually recursive `Cabs` family are useful to
    the termination checker but are not code-generated.  The textual
    representation is executable and contains every constructor and child, so
    its length is a conservative recursion-depth bound after multiplication by
    `sourceRecursionFuel`. -/

private def representedSourceSize [Repr α] (source : α) : Nat :=
  (reprStr source).length + 1

private def sourceSizeSpecElems (specs : List spec_elem) : Nat := representedSourceSize specs
private def sourceSizeDecl (decl : decl_type) : Nat := representedSourceSize decl
private def sourceSizeParameter (param : parameter) : Nat := representedSourceSize param
private def sourceSizeParameters (params : List parameter) : Nat := representedSourceSize params
private def sourceSizeNames (names : List name) : Nat := representedSourceSize names
private def sourceSizeFieldGroup (group : field_group) : Nat := representedSourceSize group
private def sourceSizeFieldGroups (groups : List field_group) : Nat := representedSourceSize groups
private def sourceSizeExpression (expr : expression) : Nat := representedSourceSize expr
private def sourceSizeGenericAssocs
    (assocs : List (Option type_name × expression)) : Nat := representedSourceSize assocs
private def sourceSizeInit (init : init_expression) : Nat := representedSourceSize init
private def sourceSizeInitItems
    (items : List (List initwhat × init_expression)) : Nat := representedSourceSize items
private def sourceSizeInitWhats (items : List initwhat) : Nat := representedSourceSize items
private def sourceSizeDefinition (definition : definition) : Nat := representedSourceSize definition
private def sourceSizeDefinitions (definitions : List definition) : Nat :=
  representedSourceSize definitions
private def sourceSizeStatement (statement : statement) : Nat := representedSourceSize statement
private def sourceSizeStatements (statements : List statement) : Nat :=
  representedSourceSize statements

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
    declaration; when enabled, run `Debug.insert_global_declaration`; with
    `linkage`, also record it in `top_environment`. -/
def emit_elab (env : Env.t) (l : loc) (td : globdecl_desc)
    (debuginfo : Bool := true) (linkage : Bool := false) : ElabM Unit := do
  let dec : globdecl := { gdesc := td, gloc := elab_loc l }
  modifyThe ElabState fun s =>
    let debugState :=
      if s.debugEnabled && debuginfo then
        LCC.Debug.DebugInformation.insert_global_declaration env dec s.debugState
      else s.debugState
    let s := { s with
      top_declarations := dec :: s.top_declarations
      debugState := debugState }
    if linkage then
      match td with
      | .Gdecl (.mk sto id ty _) =>
          { s with top_environment := Env.add_ident s.top_environment id sto ty }
      | .Gfundef f =>
          { s with top_environment :=
              Env.add_ident s.top_environment f.fd_name f.fd_storage (fundef_typ f) }
      | _ => s
    else s

/-- Source `Debug.insert_local_declaration`, routed through Elab's explicit
    collector state. -/
private def insertLocalDebugDeclaration (declaration : decl) (loc : location) :
    ElabM Unit :=
  modifyThe ElabState fun state =>
    if state.debugEnabled then
      let debugState :=
        LCC.Debug.DebugInformation.insert_local_declaration declaration.sto
          declaration.id declaration.ty loc state.debugState
      { state with debugState := debugState }
    else state

/-- OCaml `reset ()`. -/
def reset : ElabM Unit :=
  modifyThe ElabState fun s =>
    { s with
      cleanupRemovalEvents := []
      top_declarations := []
      top_environment := Env.empty
      global_defines := {} }

/-- OCaml `elaborated_program ()`: take the buffered declarations,
    reverse them, eliminate unreferenced declarations, and retain the exact
    ordered debug-removal callbacks for the frontend handoff. -/
def elaborated_program : ElabM program := do
  let p := (← getThe ElabState).top_declarations
  let result := Cleanup.programWithEvents p
  modifyThe ElabState fun s =>
    { s with
      cleanupRemovalEvents := result.removalEvents
      top_declarations := [] }
  return result.cleanedProgram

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
def is_power_of_two (n : Int) : Bool :=
  n > 0 && Nat.land n.toNat (n.toNat - 1) == 0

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
def get_nontype_attrs_in (registry : attribute_registry) (env : Env.t)
    (ty : typ) : typ × attributes :=
  let to_be_removed (a : C.attribute') : Bool :=
    match class_of_attribute_in registry a with
    | .Attr_type => false
    | .Attr_function => !is_function_type env ty
    | _ => true
  let nta := (attributes_of_type_no_expand ty).filter to_be_removed
  (remove_attributes_type env nta ty, nta)

/-- Stateless wrapper using the attributes installed by upstream
    `Frontend.init`.  Elaboration itself uses the registry in `ElabState`. -/
def get_nontype_attrs (env : Env.t) (ty : typ) : typ × attributes :=
  get_nontype_attrs_in frontend_attribute_registry env ty

private def getNontypeAttrs (env : Env.t) (ty : typ) : ElabM (typ × attributes) := do
  return get_nontype_attrs_in (← getThe ElabState).attributeRegistry env ty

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

/-! ### Elaboration of type specifiers, declarators, struct/union/enum

C99 sections 6.7.2, 6.7.5.  In OCaml this is one big `let rec … and …`;
here it is one total, source-fuelled `mutual` block.  The OCaml optional
arguments `?only`, `?fundef`, `?param` become explicit `Bool`
parameters, and the forward reference `!elab_expr_f` becomes the
explicit `ee : ExprElab` parameter. -/

/-- Is this declarator `Cabs.JUSTBASE`?  (`Cabs.decl_type` has no
    `DecidableEq`, so the OCaml `d = Cabs.JUSTBASE` tests need this.) -/
def decl_type_is_JUSTBASE : decl_type → Bool
  | .JUSTBASE => true
  | _ => false

/-- The `duplicate` local function of OCaml `elab_struct_or_union_info`:
    check that no member name occurs twice, looking through anonymous
    members (`env'` of the OCaml code is `envp` here). -/
private def compositeBindingCount (env : Env.t) : Nat :=
  env.env_tag.toList.foldl (fun n (_, bindings) => n + bindings.length) 0

/-- Number of member slots reached by the OCaml anonymous-member expansion.
    The depth bound contains every composite binding, hence covers every
    acyclic (well-formed) C environment; cyclic hand-built environments are
    cut off before this sizing pass can recurse forever. -/
private def expandedMemberCount (env envp : Env.t) : Nat → List field → Nat
  | 0, fields => fields.length
  | depth + 1, fields =>
      fields.foldl (fun count fld =>
        let nested :=
          if fld.fld_anonymous then
            match unroll env fld.fld_typ with
            | .TStruct id _ =>
                match Env.find_struct envp id with
                | .ok ci => expandedMemberCount env envp depth ci.ci_members
                | .error _ => 0
            | .TUnion id _ =>
                match Env.find_union envp id with
                | .ok ci => expandedMemberCount env envp depth ci.ci_members
                | .error _ => 0
            | _ => 0
          else 0
        count + nested + 1) 0

private def checkDuplicateMembersFuel (fuel : Nat) (l : loc) (env envp : Env.t)
    (acc : List String) (fields : List field) : ElabM Unit := do
  let nextFuel ← takeRecursionFuel l "recursive declarator member" fuel
  match fields with
  | [] => pure ()
  | fld :: rest =>
      if fld.fld_anonymous then
        let rest ←
          match unroll env fld.fld_typ with
          | .TStruct id _ => do
              warning l .Celeven_extension "anonymous structs/unions are a C11 extension"
              let str ← wrap l (Env.find_struct envp id)
              pure (str.ci_members ++ rest)
          | .TUnion id _ => do
              warning l .Celeven_extension "anonymous structs/unions are a C11 extension"
              let un ← wrap l (Env.find_union envp id)
              pure (un.ci_members ++ rest)
          | _ => pure rest
        checkDuplicateMembersFuel nextFuel.val l env envp acc rest
      else if fld.fld_name != "" then do
        if acc.contains fld.fld_name then
          error l s!"duplicate member '{pp_field fld.fld_name}'"
        checkDuplicateMembersFuel nextFuel.val l env envp (fld.fld_name :: acc) rest
      else
        checkDuplicateMembersFuel nextFuel.val l env envp acc rest
termination_by fuel
decreasing_by all_goals exact nextFuel.property

/-- Public OCaml-compatible duplicate-member check. -/
def check_duplicate_members (l : loc) (env envp : Env.t)
    (acc : List String) (fields : List field) : ElabM Unit :=
  let depth := compositeBindingCount envp + 1
  checkDuplicateMembersFuel (expandedMemberCount env envp depth fields + 1)
    l env envp acc fields

/-- The `check_incomplete` local function of OCaml
    `elab_struct_or_union_info`.  C99: `ty[]` is allowed as the last
    field of a struct, provided it is not the only field. -/
def check_incomplete_members (kind : struct_or_union) (l : loc) (env envp : Env.t)
    (only : Bool) (fields : List field) : ElabM Unit := do
  match fields with
  | [] => pure ()
  | fld :: rem =>
      let flexible :=
        rem.isEmpty && kind == .Struct &&
          (match fld.fld_typ with | .TArray _ none _ => true | _ => false)
      if flexible then do
        if only then
          error l
            s!"flexible array member '{pp_field fld.fld_name}' not allowed in otherwise empty struct"
        check_reduced_alignment l envp fld.fld_typ
      else do
        if incomplete_type envp fld.fld_typ then
          -- Must be fatal, otherwise we get problems constructing the init
          fatal_error l
            s!"member '{pp_field fld.fld_name}' has incomplete type {print_typ env fld.fld_typ}"
        if contains_flex_array_mem envp fld.fld_typ && kind == .Struct then
          warning l .Flexible_array_extensions
            s!"{print_typ env fld.fld_typ} may not be used as a struct member due to flexible array member"
        check_reduced_alignment l envp fld.fld_typ
        check_incomplete_members kind l env envp false rem

/-- Give the anonymous members of a composite the names `<anon>_0`,
    `<anon>_1`, … (OCaml's `mmap` over a counter). -/
def name_anonymous_members (fields : List field) : List field :=
  go fields 0
where
  go : List field → Nat → List field
  | [], _ => []
  | fld :: rest, c =>
      if fld.fld_anonymous then { fld with fld_name := s!"<anon>_{c}" } :: go rest (c + 1)
      else fld :: go rest c

mutual

/-- OCaml `elab_specifier ?(only = false) loc env specifier`:
    elaboration of a type specifier.  Returns the 6-tuple
    `(storage class, "inline" flag, "noreturn" flag, "typedef" flag,
    elaborated type, new env)`.  `only` is true if this is a standalone
    struct or union declaration, without variable names.
    C99 section 6.7.2. -/
private def elabSpecifierFuel (fuel : Nat) (ee : ExprElab) (only : Bool)
    (l : loc) (env : Env.t)
    (specifier : List spec_elem) :
    ElabM (C.storage × Bool × Bool × Bool × typ × Env.t) := do
  let nextFuel ← takeRecursionFuel l "declarator" fuel
  let attributeRegistry := (← getThe ElabState).attributeRegistry
  -- We first divide the parts of the specifier as follows:
  --   - a storage class
  --   - a set of attributes (const, volatile, restrict)
  --   - a list of type specifiers
  let mut rSto : C.storage := .Storage_default
  let mut rInline := false
  let mut rNoreturn := false
  let mut rRestrict := false
  let mut rAttr : attributes := []
  let mut rTyspecs : List typeSpecifier := []
  let mut rTypedef := false
  for sp in specifier do
    match sp with
    | .SpecCV cv => do
        rRestrict := (match cv with | .CV_RESTRICT => true | _ => false)
        rAttr := add_attributes (← elab_cvspec ee env cv) rAttr
    | .SpecStorage st => do
        if rSto != .Storage_default && !(match st with | .TYPEDEF => true | _ => false) then
          error l "multiple storage classes in declaration specifier"
        match st with
        | .AUTO => rSto := .Storage_auto
        | .STATIC => rSto := .Storage_static
        | .EXTERN => rSto := .Storage_extern
        | .REGISTER => rSto := .Storage_register
        | .TYPEDEF => do
            if rTypedef then error l "multiple uses of 'typedef'"
            rTypedef := true
    | .SpecFunction .INLINE => rInline := true
    | .SpecFunction .NORETURN => rNoreturn := true
    | .SpecType tys => rTyspecs := tys :: rTyspecs
  -- Freeze the "refs" of the OCaml code.
  let sto := rSto
  let inline := rInline
  let noreturn := rNoreturn
  let restrict := rRestrict
  let attr := rAttr
  let tyspecs := rTyspecs
  let typedef := rTypedef
  let restrict_check (ty : typ) : ElabM Unit := do
    if restrict then
      if !is_pointer_type env ty then
        error l s!"restrict requires a pointer type ({print_typ env ty} is invalid)"
      else if is_function_pointer_type env ty then
        error l
          s!"pointer to function type {print_typ env ty} may not be 'restrict' qualified"
  let simple (ty : typ) : ElabM (C.storage × Bool × Bool × Bool × typ × Env.t) := do
    restrict_check ty
    return (sto, inline, noreturn, typedef,
      add_attributes_type_in attributeRegistry attr ty, env)
  -- Partition `attr` into name- and struct-related attributes, which are
  -- applied to the struct/union/enum being defined, and other attributes,
  -- which are applied to the variable being defined.  If `optmembers` is
  -- `none`, name-related attributes are not returned but kept in `attr`.
  let get_definition_attrs (has_members : Bool) : attributes × attributes :=
    attr.partition fun a =>
      match class_of_attribute_in attributeRegistry a with
      | .Attr_struct => true
      | .Attr_name => has_members
      | _ => false
  -- Now interpret the list of type specifiers.  Much of this code is
  -- stolen from CIL.
  match tyspecs.reverse.mergeSort typespec_le with
  | [.Tvoid] => simple (.TVoid [])
  | [.T_Bool] => simple (.TInt .IBool [])
  | [.Tchar] => simple (.TInt .IChar [])
  | [.Tsigned, .Tchar] => simple (.TInt .ISChar [])
  | [.Tunsigned, .Tchar] => simple (.TInt .IUChar [])
  | [.Tshort] => simple (.TInt .IShort [])
  | [.Tsigned, .Tshort] => simple (.TInt .IShort [])
  | [.Tshort, .Tint] => simple (.TInt .IShort [])
  | [.Tsigned, .Tshort, .Tint] => simple (.TInt .IShort [])
  | [.Tunsigned, .Tshort] => simple (.TInt .IUShort [])
  | [.Tunsigned, .Tshort, .Tint] => simple (.TInt .IUShort [])
  | [] => simple (.TInt .IInt [])
  | [.Tint] => simple (.TInt .IInt [])
  | [.Tsigned] => simple (.TInt .IInt [])
  | [.Tsigned, .Tint] => simple (.TInt .IInt [])
  | [.Tunsigned] => simple (.TInt .IUInt [])
  | [.Tunsigned, .Tint] => simple (.TInt .IUInt [])
  | [.Tlong] => simple (.TInt .ILong [])
  | [.Tsigned, .Tlong] => simple (.TInt .ILong [])
  | [.Tlong, .Tint] => simple (.TInt .ILong [])
  | [.Tsigned, .Tlong, .Tint] => simple (.TInt .ILong [])
  | [.Tunsigned, .Tlong] => simple (.TInt .IULong [])
  | [.Tunsigned, .Tlong, .Tint] => simple (.TInt .IULong [])
  | [.Tlong, .Tlong] => simple (.TInt .ILongLong [])
  | [.Tsigned, .Tlong, .Tlong] => simple (.TInt .ILongLong [])
  | [.Tlong, .Tlong, .Tint] => simple (.TInt .ILongLong [])
  | [.Tsigned, .Tlong, .Tlong, .Tint] => simple (.TInt .ILongLong [])
  | [.Tunsigned, .Tlong, .Tlong] => simple (.TInt .IULongLong [])
  | [.Tunsigned, .Tlong, .Tlong, .Tint] => simple (.TInt .IULongLong [])
  | [.Tfloat] => simple (.TFloat .FFloat [])
  | [.Tfloat16] => simple (.TFloat .FFloat16 [])
  | [.Tdouble] => simple (.TFloat .FDouble [])
  | [.Tlong, .Tdouble] => simple (.TFloat .FLongDouble [])
  -- Now the other type specifiers
  | [.Tnamed id] => do
      let (id', _) ← wrap l (Env.lookup_typedef env id)
      simple (.TNamed id' [])
  | [.Tstruct_union .STRUCT id optmembers a] => do
      let (ta, attr') := get_definition_attrs optmembers.isSome
      let a' := add_attributes ta (← elab_attributes ee env a)
      let (id', env') ←
        elabStructOrUnionFuel nextFuel.val ee only .Struct l id optmembers a' env
      let ty : typ := .TStruct id' attr'
      restrict_check ty
      return (sto, inline, noreturn, typedef, ty, env')
  | [.Tstruct_union .UNION id optmembers a] => do
      let (ta, attr') := get_definition_attrs optmembers.isSome
      let a' := add_attributes ta (← elab_attributes ee env a)
      let (id', env') ←
        elabStructOrUnionFuel nextFuel.val ee only .Union l id optmembers a' env
      let ty : typ := .TUnion id' attr'
      restrict_check ty
      return (sto, inline, noreturn, typedef, ty, env')
  | [.Tenum id optmembers a] => do
      let (ta, attr') := get_definition_attrs optmembers.isSome
      let a' := add_attributes ta (← elab_attributes ee env a)
      let (id', env') ← elab_enum ee only l id optmembers a' env
      let ty : typ := .TEnum id' attr'
      restrict_check ty
      return (sto, inline, noreturn, typedef, ty, env')
  -- Specifier doesn't make sense
  | _ => fatal_error l "illegal combination of type specifiers"
termination_by fuel
decreasing_by all_goals exact nextFuel.property

/-- OCaml `elab_cvspec env cv`: elaboration of a type qualifier. -/
def elab_cvspec (ee : ExprElab) (env : Env.t) : cvspec → ElabM attributes
  | .CV_CONST => return [.AConst]
  | .CV_VOLATILE => return [.AVolatile]
  | .CV_RESTRICT => return [.ARestrict]
  | .CV_ATTR attr => elab_attribute ee env attr

/-- OCaml `elab_cvspecs env cv_specs`. -/
def elab_cvspecs (ee : ExprElab) (env : Env.t) (cv_specs : List cvspec) :
    ElabM attributes := do
  let mut res : attributes := []
  for cv in cv_specs do
    res := add_attributes res (← elab_cvspec ee env cv)
  return res

/-- OCaml `elab_return_type loc env ty`. -/
def elab_return_type (l : loc) (env : Env.t) (ty : typ) : ElabM Unit := do
  match unroll env ty with
  | .TArray _ _ _ => error l s!"function cannot return array type {print_typ env ty}"
  | .TFun _ _ _ _ => error l s!"function cannot return function type {print_typ env ty}"
  | _ => pure ()

/-- OCaml `elab_type_declarator ?(fundef = false) ?(param = false) loc
    env ty d`: elaboration of a type declarator, C99 section 6.7.5.

    `fundef` is true if we are elaborating a function definition.  Then
    K&R function declarators are allowed and the returned environment
    includes bindings for the function parameters and the struct/unions
    they may define; otherwise K&R function declarators are rejected and
    declarations in parameters are not returned.

    `param` is true if we are elaborating a parameter of a function
    prototype; it is used for checking `static` array declarators. -/
private def elabTypeDeclaratorFuel (fuel : Nat) (ee : ExprElab)
    (fundef param : Bool) (l : loc)
    (env : Env.t) (ty : typ) :
    decl_type → ElabM ((typ × Option (List String)) × Env.t)
  | .JUSTBASE => do
      let _ ← takeRecursionFuel l "declarator" fuel
      return ((ty, none), env)
  | .ARRAY d cv_specs static sz => do
      let nextFuel ← takeRecursionFuel l "declarator" fuel
      let (ty, a) ← getNontypeAttrs env ty
      let a := add_attributes a (← elab_cvspecs ee env cv_specs)
      if incomplete_type env ty then
        error l s!"array type has incomplete element type {print_typ env ty}"
      if contains_flex_array_mem env ty then
        warning l .Flexible_array_extensions
          s!"{print_typ env ty} may not be used as an array element due to flexible array member"
      if static then
        -- `sz <> None` is guaranteed by the parser
        if !param then
          error l "'static' used in array declarator outside of function prototype"
        else if !decl_type_is_JUSTBASE d then
          error l "'static' used in non-outermost array type derivation"
      let sz' ←
        match sz with
        | none => pure none
        | some sz => do
            let (expr, env) ← ee l env sz
            match Ceval.integer_expr env expr with
            | some n => do
                if n < 0 then error l "size of array is negative"
                if n == 0 then
                  warning l .Zero_length_array "zero size arrays are an extension"
                if !valid_array_size env ty n then error l "size of array is too large"
                pure (some n)
            | none => do
                error l "size of array is not a compile-time constant"
                -- produces better error messages later
                pure (some 1)
      elabTypeDeclaratorFuel nextFuel.val ee fundef param l env (.TArray ty sz' a) d
  | .PTR cv_specs d => do
      let nextFuel ← takeRecursionFuel l "declarator" fuel
      let (ty, a) ← getNontypeAttrs env ty
      let a := add_attributes a (← elab_cvspecs ee env cv_specs)
      if is_function_type env ty && incl_attributes [.ARestrict] a then
        error l
          s!"pointer to function type {print_typ env ty} may not be 'restrict' qualified"
      elabTypeDeclaratorFuel nextFuel.val ee fundef param l env (.TPtr ty a) d
  | .PROTO d (params, vararg) => do
      let nextFuel ← takeRecursionFuel l "declarator" fuel
      elab_return_type l env ty
      let (ty, a) ← getNontypeAttrs env ty
      let (params', env') ← elabParametersFuel nextFuel.val ee l env params
      let funty : typ := .TFun ty (some params') vararg a
      -- For a function declaration (`fundef = false` or `d ≠ JUSTBASE`),
      -- the scope introduced to treat parameters ends here, so we discard
      -- the extended environment `env'` returned by `elab_parameters`.
      -- For a function definition (`fundef = true` and `d = JUSTBASE`),
      -- we return `env'` so that it can serve as the basis for
      -- elaborating the function body.
      if fundef && decl_type_is_JUSTBASE d then
        return ((funty, none), env')
      else
        elabTypeDeclaratorFuel nextFuel.val ee fundef param l env funty d
  | .PROTO_OLD d params => do
      let nextFuel ← takeRecursionFuel l "declarator" fuel
      elab_return_type l env ty
      let (ty, a) ← getNontypeAttrs env ty
      let funty : typ := .TFun ty none false a
      -- For consistency with the `PROTO` case above, for a function
      -- definition we open a new scope, even though we do not add any
      -- bindings for the parameters.
      if fundef && decl_type_is_JUSTBASE d then do
        let env' ← Env.new_scope env
        let opt_params := if params.isEmpty then none else some params
        return ((funty, opt_params), env')
      else do
        if !params.isEmpty then
          fatal_error l "illegal old-style K&R function definition"
        elabTypeDeclaratorFuel nextFuel.val ee fundef param l env funty d
termination_by fuel
decreasing_by all_goals exact nextFuel.property

/-- OCaml `elab_parameters loc env params`: elaboration of the
    parameters in a prototype. -/
private def elabParametersFuel (fuel : Nat) (ee : ExprElab) (l : loc) (env : Env.t)
    (params : List parameter) : ElabM (List (ident × typ) × Env.t) := do
  let nextFuel ← takeRecursionFuel l "declarator" fuel
  -- Prototype introduces a new scope
  let (vars, env) ← mmap (fun e p => elabParameterFuel nextFuel.val ee e p)
    (← Env.new_scope env) params
  -- Catch the special case `f(t)` where `t` is void or a typedef to void
  match vars with
  | [(id, t)] =>
      if id.name == "" && is_void_type env t then return ([], env)
      else return (vars, env)
  | _ => do
      if vars.any (fun (id, t) => id.name == "" && is_void_type env t) then
        error l "'void' must be the only parameter"
      return (vars, env)
termination_by fuel
decreasing_by all_goals exact nextFuel.property

/-- OCaml `elab_parameter env (PARAM (spec, id, decl, attr, loc))`:
    elaboration of a function parameter. -/
private def elabParameterFuel (fuel : Nat) (ee : ExprElab) (env : Env.t) :
    parameter → ElabM ((ident × typ) × Env.t)
  | .PARAM spec id decl attr l => do
      let nextFuel ← takeRecursionFuel l "declarator" fuel
      let (sto, inl, noret, tydef, bty, env1) ←
        elabSpecifierFuel nextFuel.val ee false l env spec
      if tydef then
        error l "'typedef' used in function parameter"
      let ((ty, _), _) ←
        elabTypeDeclaratorFuel nextFuel.val ee false true l env1 bty decl
      let ty ← addAttributesType (← elab_attributes ee env attr) ty
      if sto != .Storage_default && sto != .Storage_register then
        -- NB: 'auto' not allowed
        error l s!"invalid storage class {name_of_storage_class sto} for function parameter"
      if inl then
        error l "'inline' can only appear on functions"
      if noret then
        error l "'_Noreturn' can only appear on functions"
      let id := id.getD ""
      if id != "" && is_void_type env1 ty then
        error l s!"argument '{id}' may not have 'void' type"
      if id != "" && redef Env.lookup_ident env id then
        error l s!"redefinition of parameter '{id}'"
      -- replace array and function types by pointer types
      let ty1 := argument_conversion env1 ty
      if is_qualified_array ty1 then
        error l "type qualifier used in non-outermost array type derivation"
      if has_std_alignas env ty then
        if id != "" then error l s!"alignment specified for parameter '{id}'"
        else error l "alignment specified for unnamed parameter"
      let (id', env2) ← Env.enter_ident env1 id sto ty1
      return ((id', ty1), env2)
termination_by fuel
decreasing_by all_goals exact nextFuel.property

/-- OCaml `elab_fundef_name env spec (Name (s, decl, attr, loc))`:
    elaboration of a (specifier, Cabs `name`) pair as found in a function
    definition.  Returns two environments: the first is `env` enriched
    with struct/union definitions from the return type; the second is
    like the first, plus a new scope.  For a prototyped function
    (`kr_params = none`) the new scope includes bindings for the function
    parameters and the struct/unions they may define; for a K&R function
    the new scope is empty. -/
def elab_fundef_name (ee : ExprElab) (env : Env.t) (spec : List spec_elem) :
    name → ElabM (ident × C.storage × Bool × Bool × typ × Option (List String) × Env.t × Env.t)
  | .Name s decl attr l => do
      let fuel := sourceRecursionFuel (sourceSizeSpecElems spec + sourceSizeDecl decl)
      let (sto, inl, noret, tydef, bty, env') ←
        elabSpecifierFuel fuel ee false l env spec
      if tydef then
        error l "'typedef' is forbidden here"
      let id ← Env.fresh_ident s
      let ((ty, kr_params), env'') ←
        elabTypeDeclaratorFuel fuel ee true true l env' bty decl
      let a ← elab_attributes ee env attr
      let ty ← addAttributesType a ty
      return (id, sto, inl, noret, ty, kr_params, env', env'')

/-- OCaml `elab_name_group loc env (spec, namelist)`: elaboration of a
    name group, C99 section 6.7.6. -/
private def elabNameGroupFuel (fuel : Nat) (ee : ExprElab) (l : loc) (env : Env.t)
    (spec : List spec_elem) (namelist : List name) :
    ElabM ((List (String × typ) × Env.t) × C.storage) := do
  let nextFuel ← takeRecursionFuel l "declarator" fuel
  let (sto, inl, noret, tydef, bty, env') ←
    elabSpecifierFuel nextFuel.val ee false l env spec
  if tydef then error l "'typedef' is forbidden here"
  if inl then error l "'inline' is forbidden here"
  if noret then error l "'_Noreturn' is forbidden here"
  let elab_one_name (env : Env.t) : name → ElabM ((String × typ) × Env.t)
    | .Name id decl attr l => do
        let ((ty, _), env1) ←
          elabTypeDeclaratorFuel nextFuel.val ee false false l env bty decl
        let a ← elab_attributes ee env attr
        let ty ← addAttributesType a ty
        return ((id, ty), env1)
  let r ← mmap elab_one_name env' namelist
  return (r, sto)
termination_by fuel
decreasing_by all_goals exact nextFuel.property

/-- OCaml `elab_field_group env fg`: elaboration of a field group. -/
private def elabFieldGroupFuel (fuel : Nat) (ee : ExprElab) (env : Env.t) :
    field_group → ElabM (List field × Env.t)
  | .Field_group_static_assert e loc_exp msg loc_msg l => do
      let _ ← takeRecursionFuel l "declarator" fuel
      elab_static_assert ee env e loc_exp msg loc_msg l
      return ([], env)
  | .Field_group spec fieldlist l => do
      let nextFuel ← takeRecursionFuel l "declarator" fuel
      let fieldlist : List (name × Option expression) :=
        fieldlist.map fun (n, x) =>
          match n with
          | none => (.Name "" .JUSTBASE [] l, x)
          | some n => (n, x)
      let ((names, envg), sto) ←
        elabNameGroupFuel nextFuel.val ee l env spec (fieldlist.map (·.1))
      if sto != .Storage_default then
        -- This should actually never be triggered, caught by the pre-parser
        error l "non-default storage in struct or union"
      if fieldlist.isEmpty then
        -- This should actually never be triggered, empty structs are
        -- captured earlier
        warning l .Missing_declarations "declaration does not declare anything"
      let elab_bitfield (env : Env.t) (nb : name × Option expression) (idty : String × typ) :
          ElabM (Option field × Env.t) := do
        let (nm, optbitsize) := nb
        let l := match nm with | .Name _ _ _ l => l
        let (id, ty) := idty
        let (optbitsize', env') ←
          match optbitsize with
          | none => pure ((none : Option Int), env)
          | some sz => do
              let ik : ikind :=
                match unroll envg ty with
                | .TInt ik _ => ik
                | .TEnum _ _ => enum_ikind
                | _ => .ILongLong  -- trigger next error message
              if sizeof_ikind ik > sizeof_ikind .IInt then do
                error l
                  s!"the type of bit-field '{pp_field id}' must be an integer type no bigger than 'int'"
                pure (none, env)
              else if alignas_attribute (attributes_of_type envg ty) > 0 then do
                error l s!"alignment specified for bit-field '{pp_field id}'"
                pure (none, env)
              else do
                let (expr, env') ← ee l env sz
                match Ceval.integer_expr env' expr with
                | some n => do
                    let bf ← check_bitfield l env' id ty ik n
                    pure (bf, env')
                | none => do
                    error l s!"bit-field '{pp_field id}' width not an integer constant"
                    pure (none, env)
        if is_qualified_array ty then
          error l "type qualifier used in array declarator outside of function prototype"
        let anon_composite := is_anonymous_composite ty
        if id == "" && !anon_composite && optbitsize.isNone then do
          warning l .Missing_declarations "declaration does not declare anything"
          return (none, env')
        else
          return (some { fld_name := id, fld_typ := ty, fld_bitfield := optbitsize',
                         fld_anonymous := id == "" && anon_composite }, env')
      mmap2_filter elab_bitfield envg fieldlist names
termination_by fuel
decreasing_by all_goals exact nextFuel.property

/-- OCaml `elab_struct_or_union_info kind loc env members attrs`:
    elaboration of the members of a struct or union,
    C99 section 6.7.2.1. -/
private def elabStructOrUnionInfoFuel (fuel : Nat) (ee : ExprElab)
    (kind : struct_or_union) (l : loc)
    (env : Env.t) (members : List field_group) (attrs : attributes) :
    ElabM (Env.composite_info × Env.t) := do
  let nextFuel ← takeRecursionFuel l "declarator" fuel
  let (m, envp) ← mmap (fun e fg => elabFieldGroupFuel nextFuel.val ee e fg) env members
  let m := name_anonymous_members m.flatten
  check_duplicate_members l env envp [] m
  -- Check for incomplete types
  check_incomplete_members kind l env envp true m
  -- Warn for empty structs or unions
  if m.isEmpty then
    match kind with
    | .Struct => warning l .Gnu_empty_struct "empty struct is a GNU extension"
    | .Union => fatal_error l "empty union is a GNU extension"
  let ci := composite_info_def envp kind attrs m
  -- Warn for reduced alignment
  if !attrs.isEmpty then
    let ci_nat := composite_info_def envp kind [] m
    warn_if_reduced_alignment l ci.ci_alignof ci_nat.ci_alignof
  -- Final result
  return (composite_info_def envp kind attrs m, envp)
termination_by fuel
decreasing_by all_goals exact nextFuel.property

/-- OCaml `elab_struct_or_union only kind loc tag optmembers attrs env`:
    elaboration of a struct or union, C99 section 6.7.2.1. -/
private def elabStructOrUnionFuel (fuel : Nat) (ee : ExprElab) (only : Bool)
    (kind : struct_or_union)
    (l : loc) (tag : Option String) (optmembers : Option (List field_group))
    (attrs : attributes) (env : Env.t) : ElabM (ident × Env.t) := do
  let nextFuel ← takeRecursionFuel l "declarator" fuel
  let warn_attrs : ElabM Unit :=
    if !attrs.isEmpty then
      warning l .Ignored_attributes "attribute declaration must precede definition"
    else pure ()
  let (optbinding, tag) ←
    match tag with
    | none => pure ((none : Option (ident × Env.composite_info)), "")
    | some s => do
        if redef Env.lookup_enum env s then
          error l s!"'{s}' redeclared as different kind of symbol"
        pure (Env.lookup_composite env s, s)
  -- declaration of an incomplete struct or union (the OCaml `_, None` case)
  let decl_incomplete : ElabM (ident × Env.t) := do
    if tag == "" then error l "anonymous, incomplete struct or union"
    let ci := composite_info_decl kind attrs
    -- enter it with a new name
    let (tag', env') ← Env.enter_composite env tag ci
    -- emit it
    emit_elab env' l (.Gcompositedecl kind tag' attrs)
    return (tag', env')
  -- definition of a complete struct or union (the OCaml `_, Some members` case)
  let def_complete (members : List field_group) : ElabM (ident × Env.t) := do
    let ci1 := composite_info_decl kind attrs
    -- enter it, incomplete, with a new name
    let (tag', env') ← Env.enter_composite env tag ci1
    -- emit a declaration so that inner structs and unions can refer to it
    emit_elab env' l (.Gcompositedecl kind tag' attrs)
    -- elaborate the members
    let (ci2, env'') ←
      elabStructOrUnionInfoFuel nextFuel.val ee kind l env' members attrs
    -- emit a definition
    emit_elab env'' l (.Gcompositedef kind tag' attrs ci2.ci_members)
    -- Replace infos but keep same ident
    return (tag', Env.add_composite env'' tag' ci2)
  match optbinding, optmembers with
  | some (tag', ci), none =>
      -- Reference to an already declared struct or union.  Special case:
      -- if this is an "only" declaration (without variable names) and the
      -- composite was bound in another scope, create a new incomplete
      -- composite instead, via `decl_incomplete`.
      if !only || Env.in_current_scope env tag' then do
        if ci.ci_kind != kind then
          fatal_error l
            s!"use of '{tag}' with tag type that does not match previous declaration"
        warn_attrs
        return (tag', env)
      else decl_incomplete
  | some (tag', ci), some members =>
      if Env.in_current_scope env tag' && ci.ci_sizeof.isNone then do
        if ci.ci_kind != kind then
          fatal_error l
            s!"use of '{tag}' with tag type that does not match previous declaration"
        -- finishing the definition of an incomplete struct or union
        let (ci', env') ←
          elabStructOrUnionInfoFuel nextFuel.val ee kind l env members attrs
        -- Emit a global definition for it
        emit_elab env' l (.Gcompositedef kind tag' attrs ci'.ci_members)
        -- Replace infos but keep same ident
        return (tag', Env.add_composite env' tag' ci')
      else if Env.in_current_scope env tag' && ci.ci_sizeof.isSome then
        fatal_error l s!"redefinition of struct or union '{tag}'"
      else def_complete members
  | none, none => decl_incomplete
  | none, some members => def_complete members
termination_by fuel
decreasing_by all_goals exact nextFuel.property

/-- OCaml `elab_enum_item env ((s, exp), loc) nextval`: elaboration of an
    enum item, C99 section 6.7.2.2. -/
def elab_enum_item (ee : ExprElab) (env : Env.t)
    (item : (String × Option expression) × loc) (nextval : Int) :
    ElabM (enumerator × Int × Env.t) := do
  let ((s, optexp), l) := item
  let (v, exp', env) ←
    match optexp with
    | none => pure ((nextval, (none : Option C.exp), env))
    | some e => do
        let (e', env) ← ee l env e
        match Ceval.integer_expr env e' with
        | some n => pure ((n, some e', env))
        | none => do
            error l s!"value of enumerator '{s}' is not an integer constant"
            pure ((nextval, some e', env))
  if redef Env.lookup_ident env s then
    error l s!"'{s}' redeclared as different kind of symbol"
  if redef Env.lookup_typedef env s then
    error l s!"'{s}' redeclared as different kind of symbol"
  if !int_representable v (8 * sizeof_ikind enum_ikind) (is_signed_ikind enum_ikind) then
    warning l .Constant_conversion
      s!"integer literal '{v}' is too large to be represented in the enumeration integer type"
  let (id, env') ← Env.enter_enum_item env s v
  return ((id, v, exp'), v + 1, env')

/-- The `elab_members` local function of OCaml `elab_enum`. -/
def elab_enum_members (ee : ExprElab) (env : Env.t) (nextval : Int) :
    List ((String × Option expression) × loc) → ElabM (List enumerator × Env.t)
  | [] => return ([], env)
  | hd :: tl => do
      let (dcl1, nextval1, env1) ← elab_enum_item ee env hd nextval
      let (dcl2, env2) ← elab_enum_members ee env1 nextval1 tl
      return (dcl1 :: dcl2, env2)

/-- OCaml `elab_enum only loc tag optmembers attrs env`: elaboration of
    an enumeration declaration, C99 section 6.7.2.2. -/
def elab_enum (ee : ExprElab) (only : Bool) (l : loc) (tag : Option String)
    (optmembers : Option (List ((String × Option expression) × loc)))
    (attrs : attributes) (env : Env.t) : ElabM (ident × Env.t) := do
  let tag ←
    match tag with
    | none => pure ""
    | some s => do
        if redef Env.lookup_struct env s || redef Env.lookup_union env s then
          error l s!"'{s}' redeclared as different kind of symbol"
        pure s
  match optmembers with
  | none => do
      if only && !(redef Env.lookup_enum env tag) then
        fatal_error l s!"forward declaration of 'enum {tag}' is not allowed in ISO C"
      let (tag', _) ← wrap l (Env.lookup_enum env tag)
      return (tag', env)
  | some members => do
      if tag != "" && redef Env.lookup_enum env tag then
        error l s!"redefinition of 'enum {tag}'"
      let (dcls, env') ← elab_enum_members ee env 0 members
      let info : Env.enum_info := { ei_members := dcls, ei_attr := attrs }
      let (tag', env'') ← Env.enter_enum env' tag info
      emit_elab env' l (.Genumdef tag' attrs dcls)
      return (tag', env'')

end

/-! The public declaration APIs retain the OCaml-port signatures.  Their
    workers share a budget derived from the complete declarator subtree. -/

def elab_specifier (ee : ExprElab) (only : Bool) (l : loc) (env : Env.t)
    (specifier : List spec_elem) :
    ElabM (C.storage × Bool × Bool × Bool × typ × Env.t) :=
  elabSpecifierFuel (sourceRecursionFuel (sourceSizeSpecElems specifier))
    ee only l env specifier

def elab_type_declarator (ee : ExprElab) (fundef param : Bool) (l : loc)
    (env : Env.t) (ty : typ) (decl : decl_type) :
    ElabM ((typ × Option (List String)) × Env.t) :=
  elabTypeDeclaratorFuel (sourceRecursionFuel (sourceSizeDecl decl))
    ee fundef param l env ty decl

def elab_parameters (ee : ExprElab) (l : loc) (env : Env.t)
    (params : List parameter) : ElabM (List (ident × typ) × Env.t) :=
  elabParametersFuel (sourceRecursionFuel (sourceSizeParameters params)) ee l env params

def elab_parameter (ee : ExprElab) (env : Env.t) (param : parameter) :
    ElabM ((ident × typ) × Env.t) :=
  elabParameterFuel (sourceRecursionFuel (sourceSizeParameter param)) ee env param

def elab_name_group (ee : ExprElab) (l : loc) (env : Env.t)
    (spec : List spec_elem) (namelist : List name) :
    ElabM ((List (String × typ) × Env.t) × C.storage) :=
  elabNameGroupFuel
    (sourceRecursionFuel (sourceSizeSpecElems spec + sourceSizeNames namelist))
    ee l env spec namelist

def elab_field_group (ee : ExprElab) (env : Env.t) (group : field_group) :
    ElabM (List field × Env.t) :=
  elabFieldGroupFuel (sourceRecursionFuel (sourceSizeFieldGroup group)) ee env group

def elab_struct_or_union_info (ee : ExprElab) (kind : struct_or_union) (l : loc)
    (env : Env.t) (members : List field_group) (attrs : attributes) :
    ElabM (Env.composite_info × Env.t) :=
  elabStructOrUnionInfoFuel (sourceRecursionFuel (sourceSizeFieldGroups members))
    ee kind l env members attrs

def elab_struct_or_union (ee : ExprElab) (only : Bool) (kind : struct_or_union)
    (l : loc) (tag : Option String) (optmembers : Option (List field_group))
    (attrs : attributes) (env : Env.t) : ElabM (ident × Env.t) :=
  elabStructOrUnionFuel
    (sourceRecursionFuel (sourceSizeFieldGroups (optmembers.getD [])))
    ee only kind l tag optmembers attrs env

/-- OCaml `elab_type loc env spec decl`: elaboration of a naked type,
    e.g. in a cast. -/
def elab_type (ee : ExprElab) (l : loc) (env : Env.t) (spec : List spec_elem)
    (decl : decl_type) : ElabM (typ × Env.t) := do
  let (sto, inl, noret, tydef, bty, env') ← elab_specifier ee false l env spec
  let ((ty, _), env'') ← elab_type_declarator ee false false l env' bty decl
  -- NB: it seems the parser doesn't accept any of the specifiers below.
  -- We keep the error message as extra safety.
  if sto != .Storage_default || inl || noret || tydef then
    error l
      "'typedef', 'extern', 'static', 'auto', 'register' and 'inline' are meaningless in cast"
  return (ty, env'')


/-! ## Elaboration of initializers.  C99 section 6.7.8 -/

/-- OCaml `init_char_array_string opt_size s`. -/
def init_char_array_string (opt_size : Option Int) (s : String) : init :=
  let chars := s.toList.toArray
  let len : Int := Int.ofNat chars.size
  let size := match opt_size with
    | some sz => sz
    | none => len + 1  -- include final 0 character
  let n : Nat := if size < 0 then 0 else size.toNat
  .Init_array ((List.range n).map fun i =>
    let c : Int := if Int.ofNat i < len then Int.ofNat (chars[i]!).toNat else 0
    .Init_single (intconst c .IInt))

/-- OCaml `init_int_array_wstring opt_size s`. -/
def init_int_array_wstring (opt_size : Option Int) (s : List Int) : init :=
  let chars := s.toArray
  let len : Int := Int.ofNat chars.size
  let size := match opt_size with
    | some sz => sz
    | none => len + 1  -- include final 0 character
  let n : Nat := if size < 0 then 0 else size.toNat
  .Init_array ((List.range n).map fun i =>
    let c : Int := if Int.ofNat i < len then chars[i]! else 0
    .Init_single (intconst c .IInt))

#guard init_char_array_string none "AB" ==
  .Init_array ([65, 66, 0].map (fun value => .Init_single (intconst value .IInt)))
#guard init_char_array_string (some 1) "AB" ==
  .Init_array [.Init_single (intconst 65 .IInt)]
#guard init_char_array_string (some 4) "AB" ==
  .Init_array ([65, 66, 0, 0].map (fun value => .Init_single (intconst value .IInt)))
#guard init_char_array_string (some (-1)) "AB" == .Init_array []
#guard init_int_array_wstring none [65, 8364] ==
  .Init_array ([65, 8364, 0].map (fun value => .Init_single (intconst value .IInt)))
#guard init_int_array_wstring (some 1) [65, 8364] ==
  .Init_array [.Init_single (intconst 65 .IInt)]
#guard init_int_array_wstring (some 4) [65, 8364] ==
  .Init_array ([65, 8364, 0, 0].map (fun value => .Init_single (intconst value .IInt)))
#guard init_int_array_wstring (some (-1)) [65, 8364] == .Init_array []

/-- OCaml `check_init_type loc env a ty`. -/
def check_init_type (l : loc) (env : Env.t) (a : exp) (ty : typ) : ElabM Unit := do
  if valid_assignment env a ty then pure ()
  else if valid_cast env a.etyp ty then
    if int_pointer_conversion env a.etyp ty then
      warning l .Int_conversion
        s!"incompatible integer-pointer conversion: initializer has type {print_typ env a.etyp} instead of the expected type {print_typ env ty}"
    else
      warning l .Unnamed
        s!"incompatible conversion: initializer has type {print_typ env a.etyp} instead of the expected type {print_typ env ty}"
  else
    error l
      s!"initializer has type {print_typ env a.etyp} instead of the expected type {print_typ env ty}"

/-- The OCaml exceptions raised while elaborating initializers:
    `Exit` (an error was reported and the initializer is abandoned),
    `No_default_init` (raised by `Cutil.default_init`, which returns
    `none` in Lean), and `Env.Error`, caught in `elab_initial`. -/
inductive InitExc : Type where
  | Exit
  | No_default_init
  | Env_error (e : Env.error)

/-- The monad of the initializer elaborator: `ElabM` plus the exceptions
    above. -/
abbrev InitM (α : Type) : Type := ExceptT InitExc ElabM α

instance : Inhabited (InitM α) := ⟨throw .Exit⟩

/-- Lift the common recursion guard through the initializer's exception
    transformer. -/
private def takeInitRecursionFuel (l : loc) (what : String) :
    (fuel : Nat) → InitM { next : Nat // next < fuel }
  | fuel => liftM (takeRecursionFuel l what fuel)

/-- `Cutil.default_init`, raising OCaml's `No_default_init`. -/
def default_init' (env : Env.t) (ty : typ) : InitM init :=
  match default_init env ty with
  | some i => pure i
  | none => throw .No_default_init

/-! ### Representing initialization state using zippers (OCaml `module I`) -/

namespace I

/-- OCaml `I.zipinit`. -/
inductive zipinit : Type where
  | Ztop (name : String) (ty : typ)
  /-- `Zarray (ancestor, type of elements, size, default initializer,
      elements before point (reversed), position of point,
      elements after point)`. -/
  | Zarray (z : zipinit) (ty : typ) (sz : Option Int) (dfl : init)
      (before : List init) (idx : Int) (after : List init)
  /-- `Zstruct (ancestor, struct type, elements before current
      (reversed), current field, elements after current)`. -/
  | Zstruct (z : zipinit) (id : ident) (before : List (field × init))
      (fld : field) (after : List (field × init))
  /-- `Zunion (ancestor, union type, current member)`. -/
  | Zunion (z : zipinit) (id : ident) (fld : field)
deriving Inhabited

/-- An OCaml `zipinit * init` pair (the arguments of the `I` functions). -/
abbrev zipstate : Type := zipinit × init

/-- OCaml `I.result`. -/
inductive IResult (α : Type) : Type where
  | OK (a : α)
  | NotFound
  | Unsupported
deriving Inhabited

/-- OCaml `I.top env name ty`: the initial state, default
    initialization, current point at top. -/
def top (env : Env.t) (nm : String) (ty : typ) : InitM zipstate := do
  return (.Ztop nm ty, ← default_init' env ty)

/-- OCaml `I.set (z, i) i'`: change the initializer for the current point. -/
def set (zi : zipstate) (i' : init) : zipstate := (zi.1, i')

/-- OCaml `I.at_top`: is the current point at top? -/
def at_top : zipstate → Bool
  | (.Ztop _ _, _) => true
  | _ => false

/-- Number of zipper ancestors.  Rebuilding an initializer at an ancestor
    always removes exactly one zipper frame. -/
private def zipDepth : zipinit → Nat
  | .Ztop _ _ => 0
  | .Zarray z _ _ _ _ _ _ | .Zstruct z _ _ _ _ | .Zunion z _ _ =>
      zipDepth z + 1

/-- OCaml `I.to_top`: put the current point back to the top. -/
def to_top : zipstate → zipstate
  | zi@(.Ztop _ _, _) => zi
  | (.Zarray z _ _ _ before _ after, i) =>
      to_top (z, .Init_array (before.reverse ++ (i :: after)))
  | (.Zstruct z id before fld after, i) =>
      to_top (z, .Init_struct id (before.reverse ++ ((fld, i) :: after)))
  | (.Zunion z id fld, i) =>
      to_top (z, .Init_union id fld i)
termination_by zi => zipDepth zi.1
decreasing_by all_goals simp [zipDepth]

/-- OCaml `I.to_init`: extract the initializer corresponding to the
    current state. -/
def to_init (zi : zipstate) : init := (to_top zi).2

/-- OCaml `I.typeof`: the type of the current point. -/
def typeof : zipstate → typ
  | (.Ztop _ ty, _) => ty
  | (.Zarray _ ty _ _ _ _ _, _) => ty
  | (.Zstruct _ _ _ fld _, _) => fld.fld_typ
  | (.Zunion _ _ fld, _) => fld.fld_typ

/-- OCaml `I.zipname`: the name of the path leading to the current
    point, for error reporting. -/
def zipname : zipinit → String
  | .Ztop nm _ => nm
  | .Zarray z _ _ _ _ idx _ => s!"{zipname z}[{idx}]"
  | .Zstruct z _ _ fld _ => s!"{zipname z}.{fld.fld_name}"
  | .Zunion z _ fld => s!"{zipname z}.{fld.fld_name}"

/-- OCaml `I.name (z, i)`. -/
def name (zi : zipstate) : String := zipname zi.1

/-- OCaml `I.index_below`. -/
def index_below (idx : Int) (sz : Option Int) : Bool :=
  match sz with | none => true | some sz => idx < sz

/-- OCaml `I.il_head`. -/
def il_head (dfl : init) : List init → init
  | [] => dfl
  | i1 :: _ => i1

/-- OCaml `I.il_tail`. -/
def il_tail : List init → List init
  | [] => []
  | _ :: il => il

/-- OCaml `I.next`: advance the current point to the next point in
    right-up order.  `NotFound` if there is no next point, i.e. we are at
    top. -/
def next : zipstate → IResult zipstate
  | (.Ztop _ _, _) => .NotFound
  | (.Zarray z ty sz dfl before idx after, i) =>
      let idx' := idx + 1
      if index_below idx' sz then
        .OK (.Zarray z ty sz dfl (i :: before) idx' (il_tail after), il_head dfl after)
      else next (z, .Init_array (before.reverse ++ (i :: after)))
  | (.Zstruct z id before fld [], i) =>
      next (z, .Init_struct id (before.reverse ++ [(fld, i)]))
  | (.Zstruct z id before fld ((fld1, i1) :: after), i) =>
      .OK (.Zstruct z id ((fld, i) :: before) fld1 after, i1)
  | (.Zunion z id fld, i) =>
      next (z, .Init_union id fld i)
termination_by zi => zipDepth zi.1
decreasing_by all_goals simp [zipDepth]

/-- `Env.find_union`, raising OCaml's `Env.Error`. -/
def find_union' (env : Env.t) (id : ident) : InitM Env.composite_info :=
  match Env.find_union env id with
  | .ok ci => pure ci
  | .error e => throw (.Env_error e)

/-- The `first_named` local function of OCaml `I.first`. -/
def first_named (env : Env.t) (z : zipinit) (id : ident) (fld : field) (i : init) :
    List field → InitM (IResult zipstate)
  | [] => return .NotFound
  | fld1 :: fl =>
      if fld1.fld_name == "" then first_named env z id fld i fl
      else do
        let i' ← if fld.fld_name == fld1.fld_name then pure i
                 else default_init' env fld1.fld_typ
        return .OK (.Zunion z id fld1, i')

/-- OCaml `I.first env zi`: move the current point "down" to the first
    component of an array, struct or union.  No effect if the current
    point is a scalar. -/
def first (env : Env.t) (zi : zipstate) : InitM (IResult zipstate) := do
  let (z, i) := zi
  match unroll env (typeof zi), i with
  | .TArray ty sz _, .Init_array il =>
      if index_below 0 sz then do
        let dfl ← default_init' env ty
        return .OK (.Zarray z ty sz dfl [] 0 (il_tail il), il_head dfl il)
      else return .NotFound
  | .TStruct _ _, .Init_struct _ [] => return .NotFound
  | .TStruct id _, .Init_struct _ ((fld1, i1) :: flds) =>
      return .OK (.Zstruct z id [] fld1 flds, i1)
  | .TUnion id _, .Init_union _ fld i =>
      first_named env z id fld i (← find_union' env id).ci_members
  -- This is a previous whole-struct initialization that we are going to
  -- overwrite.  Hard to support correctly and without code duplication,
  -- so turn it into an error.
  | .TStruct _ _, .Init_single _ => return .Unsupported
  | .TUnion _ _, .Init_single _ => return .Unsupported
  | _, _ => return .OK (z, i)

/-- Structurally recursive worker for the `loop` local function of OCaml
    `I.index`.  `remaining` is exactly the nonnegative distance from `p` to
    `n`; zero with unequal indices guards malformed internal calls. -/
private def indexLoopFuel (remaining : Nat) (z : zipinit) (ty : typ)
    (sz : Option Int) (dfl : init) (n p : Int) (before after : List init) :
    IResult zipstate :=
  if p == n then
    .OK (.Zarray z ty sz dfl before n (il_tail after), il_head dfl after)
  else
    match remaining with
    | 0 => .NotFound
    | remaining + 1 =>
        indexLoopFuel remaining z ty sz dfl n (p + 1)
          (il_head dfl after :: before) (il_tail after)

/-- The `loop` local function of OCaml `I.index`. -/
def indexLoop (z : zipinit) (ty : typ) (sz : Option Int) (dfl : init) (n : Int)
    (p : Int) (before after : List init) : IResult zipstate :=
  indexLoopFuel (n - p).toNat z ty sz dfl n p before after

/-- OCaml `I.index env zi n`: move to the `n`-th element of the current
    point, which must be an array. -/
def index (env : Env.t) (zi : zipstate) (n : Int) : InitM (IResult zipstate) := do
  let (z, i) := zi
  match unroll env (typeof zi), i with
  | .TArray ty sz _, .Init_array il =>
      if n ≥ 0 && index_below n sz then do
        let dfl ← default_init' env ty
        return indexLoop z ty sz dfl n 0 [] il
      else return .NotFound
  | _, _ => return .NotFound

/-- OCaml `I.has_member env name ty`. -/
def has_member (env : Env.t) (nm : String) (ty : typ) : Bool :=
  match ty with
  | .TStruct id _ => (Env.find_struct_member env id nm).toOption.isSome
  | .TUnion id _ => (Env.find_union_member env id nm).toOption.isSome
  | _ => false

/-- Every recursive anonymous-member descent follows a source-declared
    composite member.  Valid C composite graphs are acyclic by value, so all
    member slots in the current environment give a conservative bound. -/
private def memberRecursionFuel (env : Env.t) : Nat :=
  let slots := env.env_tag.toList.foldl
    (fun n (_, bindings) =>
      n + bindings.foldl (fun n (_, ci) => n + ci.ci_members.length + 1) 0)
    0
  sourceRecursionFuel slots

private def memberGuardLoc : loc := { filename := "<initializer>", lineno := 0 }

mutual

/-- OCaml `I.member env zi name`: move to the member named `name` of the
    current point, which must be a struct or a union. -/
private def memberFuel (fuel : Nat) (env : Env.t) (zi : zipstate) (nm : String) :
    InitM (IResult zipstate) := do
  let nextFuel ←
    takeInitRecursionFuel memberGuardLoc "initializer member designator" fuel
  let (z, i) := zi
  match unroll env (typeof zi), i with
  | .TStruct id _, .Init_struct _ flds =>
      memberStructFuel nextFuel.val env z id nm [] flds
  | .TUnion id _, .Init_union _ fld i =>
      -- matches in the most recently activated field, propagating the
      -- current initializer
      if fld.fld_name == nm then return .OK (.Zunion z id fld, i)
      else if fld.fld_anonymous && has_member env nm fld.fld_typ then
        memberFuel nextFuel.val env (.Zunion z id fld, i) nm
      else
        -- matches in another field, creation of a new default initializer
        memberUnionFindFuel nextFuel.val env z id nm (← find_union' env id).ci_members
  -- Previous whole-struct initialization, see `first`.
  | .TStruct _ _, .Init_single _ => return .Unsupported
  | .TUnion _ _, .Init_single _ => return .Unsupported
  | _, _ => return .NotFound
termination_by fuel
decreasing_by all_goals exact nextFuel.property

/-- The `find` local function of the `TStruct` case of OCaml `I.member`. -/
private def memberStructFuel (fuel : Nat) (env : Env.t) (z : zipinit)
    (id : ident) (nm : String)
    (before : List (field × init)) : List (field × init) → InitM (IResult zipstate)
  | [] => return .NotFound
  | (fld, i) :: after => do
      let nextFuel ←
        takeInitRecursionFuel memberGuardLoc "initializer member designator" fuel
      if fld.fld_name == nm then return .OK (.Zstruct z id before fld after, i)
      else if fld.fld_anonymous && has_member env nm fld.fld_typ then
        memberFuel nextFuel.val env (.Zstruct z id before fld after, i) nm
      else memberStructFuel nextFuel.val env z id nm ((fld, i) :: before) after
termination_by fuel
decreasing_by all_goals exact nextFuel.property

/-- The `find` local function of the `TUnion` case of OCaml `I.member`. -/
private def memberUnionFindFuel (fuel : Nat) (env : Env.t) (z : zipinit)
    (id : ident) (nm : String) :
    List field → InitM (IResult zipstate)
  | [] => return .NotFound
  | fld1 :: rem => do
      let nextFuel ←
        takeInitRecursionFuel memberGuardLoc "initializer member designator" fuel
      if fld1.fld_name == nm then
        return .OK (.Zunion z id fld1, ← default_init' env fld1.fld_typ)
      else if fld1.fld_anonymous && has_member env nm fld1.fld_typ then
        memberFuel nextFuel.val env
          (.Zunion z id fld1, ← default_init' env fld1.fld_typ) nm
      else memberUnionFindFuel nextFuel.val env z id nm rem
termination_by fuel
decreasing_by all_goals exact nextFuel.property

end

/-- OCaml `I.member env zi name`: move to the member named `name` of the
    current point, which must be a struct or a union. -/
def member (env : Env.t) (zi : zipstate) (nm : String) :
    InitM (IResult zipstate) :=
  memberFuel (memberRecursionFuel env) env zi nm

/-- The `find` local function of the `TStruct` case of OCaml `I.member`. -/
def memberStruct (env : Env.t) (z : zipinit) (id : ident) (nm : String)
    (before : List (field × init)) (fields : List (field × init)) :
    InitM (IResult zipstate) :=
  memberStructFuel (memberRecursionFuel env) env z id nm before fields

/-- The `find` local function of the `TUnion` case of OCaml `I.member`. -/
def memberUnionFind (env : Env.t) (z : zipinit) (id : ident) (nm : String)
    (fields : List field) : InitM (IResult zipstate) :=
  memberUnionFindFuel (memberRecursionFuel env) env z id nm fields

end I

/-- The two OCaml patterns of the string-literal special case of
    `elab_item`. -/
def string_init_of_item : init_expression → Option (encoding × List char_code)
  | .SINGLE_INIT (.CONSTANT (.CONST_STRING w s)) => some (w, s)
  | .COMPOUND_INIT [(_, .SINGLE_INIT (.CONSTANT (.CONST_STRING w s)))] => some (w, s)
  | _ => none

/-- Structural type depth relevant when a brace-elided initializer drills
    through nested arrays.  Composite-member descent is accounted for
    separately from the environment's source-declared member slots. -/
private def initializerTypeDepth : typ → Nat
  | .TPtr ty _ | .TArray ty _ _ | .TFun ty _ _ _ => initializerTypeDepth ty + 1
  | _ => 1

private def compositeMemberSlots (env : Env.t) : Nat :=
  env.env_tag.toList.foldl
    (fun n (_, bindings) =>
      n + bindings.foldl (fun n (_, ci) => n + ci.ci_members.length + 1) 0)
    0

/-- A source-derived bound for initializer control recursion.  Each source
    initializer item can drill through at most the direct type depth plus all
    source-declared composite member slots. -/
private def initializerRecursionFuel (env : Env.t) (zi : I.zipstate)
    (sourceNodes : Nat) : Nat :=
  sourceRecursionFuel
    ((sourceNodes + 1) *
      (initializerTypeDepth (I.typeof zi) + compositeMemberSlots env + 1))

mutual

/-- OCaml `elab_designator loc env zi desig`: interpret the given
    designator, moving the initialization state `zi` "down"
    accordingly. -/
def elab_designator (ee : ExprElab) (l : loc) (env : Env.t) (zi : I.zipstate) :
    List initwhat → InitM I.zipstate
  | [] => return zi
  | .INFIELD_INIT nm :: desig' => do
      match ← I.member env zi nm with
      | .OK zi' => elab_designator ee l env zi' desig'
      | .NotFound => do
          error l s!"{I.name zi} has no member named {nm}"
          throw .Exit
      | .Unsupported => do
          error l
            s!"unsupported reinitialization of {I.name zi} that was previously initialized as a whole"
          throw .Exit
  | .ATINDEX_INIT a :: desig' => do
      let (expr, env) ← ee l env a
      match Ceval.integer_expr env expr with
      | none => do
          error l
            s!"array element designator for {I.name zi} is not an integer constant expression"
          throw .Exit
      | some n =>
          match ← I.index env zi n with
          | .OK zi' => elab_designator ee l env zi' desig'
          | .NotFound => do
              error l s!"array index {n} within {I.name zi} exceeds array bounds"
              throw .Exit
          | .Unsupported => throw .Exit  -- OCaml: assert false

/-- OCaml `elab_list env zi il first` (local to `elab_init`): perform the
    initializations described by the list `il` over the initialization
    state `zi`.  `first` is true if we are at the beginning of a braced
    initializer.  Returns the final initializer. -/
private def elabListFuel (fuel : Nat) (ee : ExprElab) (l : loc)
    (env : Env.t) (zi : I.zipstate)
    (il : List (List initwhat × init_expression)) (first : Bool) :
    InitM (init × Env.t) := do
  let nextFuel ← takeInitRecursionFuel l "initializer" fuel
  match il with
  | [] =>
      -- All initialization items consumed.
      return (I.to_init zi, env)
  | (desig, item) :: il' =>
      if desig.isEmpty then do
        match ← (if first then I.first env zi else pure (I.next zi)) with
        | .NotFound => do
            warning l .Unnamed s!"excess elements in initializer for {I.name zi}"
            return (I.to_init zi, env)
        | .OK zi' => elabItemFuel nextFuel.val ee l env zi' item il'
        | .Unsupported => do
            error l
              s!"unsupported reinitialization of {I.name zi} that was previously initialized as a whole"
            throw .Exit
      else
        elabItemFuel nextFuel.val ee l env
          (← elab_designator ee l env (I.to_top zi) desig) item il'
termination_by fuel
decreasing_by all_goals exact nextFuel.property

/-- OCaml `elab_item env zi item il` (local to `elab_init`): perform the
    initialization described by `item` for the current subobject of state
    `zi`; continue initializing with the list `il`. -/
private def elabItemFuel (fuel : Nat) (ee : ExprElab) (l : loc)
    (env : Env.t) (zi : I.zipstate)
    (item : init_expression) (il : List (List initwhat × init_expression)) :
    InitM (init × Env.t) := do
  let nextFuel ← takeInitRecursionFuel l "initializer" fuel
  let ty := I.typeof zi
  -- The three general cases of the OCaml match, used as a fallthrough
  -- for the string-literal special case below.
  let general : InitM (init × Env.t) :=
    match item with
    -- Brace-enclosed compound initializer
    | .COMPOUND_INIT il' => do
        -- Process the brace-enclosed stuff, obtaining its initializer
        let (ini', env') ←
          elabListFuel nextFuel.val ee l env (← I.top env (I.name zi) ty) il' true
        -- Initialize current subobject with this state, and continue
        elabListFuel nextFuel.val ee l env' (I.set zi ini') il false
    -- Single expression
    | .SINGLE_INIT a => do
        let (a', env') ← ee l env a
        elabSingleFuel nextFuel.val ee l env' zi a' il
    -- No initializer: can this happen?
    | .NO_INIT => elabListFuel nextFuel.val ee l env zi il false
  -- Special case char array = "string literal"
  --          or wchar array = L"wide string literal"
  match string_init_of_item item, unroll env ty with
  | some (w, s), .TArray ty_elt sz _ =>
      if is_integer_type env ty_elt then do
        warn_C11_literals l w "string literals"
        match ← elab_string_literal l w s with
        | .CStr str =>
            match unroll env ty_elt with
            | .TInt .IChar _ | .TInt .ISChar _ | .TInt .IUChar _ => do
                if !I.index_below (Int.ofNat str.toList.length - 1) sz then
                  warning l .Unnamed
                    s!"initializer string for array of chars {I.name zi} is too long"
                elabListFuel nextFuel.val ee l env
                  (I.set zi (init_char_array_string sz str)) il false
            | _ => do
                error l
                  "initialization of an array of non-char elements with a string literal"
                elabListFuel nextFuel.val ee l env zi il false
        | .CWStr chars ik =>
            match unroll env ty_elt with
            | .TInt _ _ =>
                if compatible_types .AttrIgnoreTop env ty_elt (.TInt ik []) then do
                  if !I.index_below (Int.ofNat chars.length - 1) sz then
                    warning l .Unnamed
                      s!"initializer string for array of wide chars {I.name zi} is too long"
                  elabListFuel nextFuel.val ee l env
                    (I.set zi (init_int_array_wstring sz chars)) il false
                else do
                  error l "type mismatch between array destination and wide string literal"
                  elabListFuel nextFuel.val ee l env zi il false
            | _ => do
                error l "type mismatch between array destination and wide string literal"
                elabListFuel nextFuel.val ee l env zi il false
        -- OCaml: assert false (`elab_string_literal` returns `CStr`/`CWStr`)
        | _ => general
      else general
  | _, _ => general
termination_by fuel
decreasing_by all_goals exact nextFuel.property

/-- OCaml `elab_single env zi a il` (local to `elab_init`): perform
    initialization by a single expression `a` for the current subobject
    of state `zi`; continue initializing with the list `il`. -/
private def elabSingleFuel (fuel : Nat) (ee : ExprElab) (l : loc)
    (env : Env.t) (zi : I.zipstate)
    (a : exp) (il : List (List initwhat × init_expression)) : InitM (init × Env.t) := do
  let nextFuel ← takeInitRecursionFuel l "initializer" fuel
  let ty := I.typeof zi
  -- This is an aggregate.  At top, explicit `{ }` are required;
  -- otherwise we need to drill into the aggregate, recursively.
  let aggregate : InitM (init × Env.t) := do
    if I.at_top zi then do
      error l "invalid initializer, an initializer list was expected"
      throw .Exit
    match ← I.first env zi with
    | .OK zi' => elabSingleFuel nextFuel.val ee l env zi' a il
    | .NotFound => do
        error l
          s!"initializer for aggregate {I.name zi} with no elements requires explicit braces"
        throw .Exit
    | .Unsupported => do
        error l
          s!"unsupported reinitialization of {I.name zi} that was previously initialized as a whole"
        throw .Exit
  match unroll env ty with
  -- This is a scalar: do direct initialization and continue
  | .TInt _ _ | .TEnum _ _ | .TFloat _ _ | .TPtr _ _ => do
      check_init_type l env a ty
      elabListFuel nextFuel.val ee l env (I.set zi (.Init_single a)) il false
  | .TStruct _ _ | .TUnion _ _ =>
      -- A composite that can be initialized directly from the
      -- expression: do as above.  Otherwise, an aggregate.
      if compatible_types .AttrIgnoreTop env ty a.etyp then
        elabListFuel nextFuel.val ee l env (I.set zi (.Init_single a)) il false
      else aggregate
  | .TArray _ _ _ => aggregate
  | _ => do
      error l s!"impossible to initialize {I.name zi} of type {print_typ env ty}"
      throw .Exit
termination_by fuel
decreasing_by all_goals exact nextFuel.property

end

/-- OCaml `elab_list env zi il first` (local to `elab_init`). -/
def elab_list (ee : ExprElab) (l : loc) (env : Env.t) (zi : I.zipstate)
    (il : List (List initwhat × init_expression)) (first : Bool) :
    InitM (init × Env.t) :=
  elabListFuel (initializerRecursionFuel env zi (sourceSizeInitItems il))
    ee l env zi il first

/-- OCaml `elab_item env zi item il` (local to `elab_init`). -/
def elab_item (ee : ExprElab) (l : loc) (env : Env.t) (zi : I.zipstate)
    (item : init_expression) (il : List (List initwhat × init_expression)) :
    InitM (init × Env.t) :=
  elabItemFuel
    (initializerRecursionFuel env zi
      (sourceSizeInit item + sourceSizeInitItems il))
    ee l env zi item il

/-- OCaml `elab_single env zi a il` (local to `elab_init`). -/
def elab_single (ee : ExprElab) (l : loc) (env : Env.t) (zi : I.zipstate)
    (a : exp) (il : List (List initwhat × init_expression)) :
    InitM (init × Env.t) :=
  elabSingleFuel (initializerRecursionFuel env zi (sourceSizeInitItems il))
    ee l env zi a il

/-- OCaml `elab_init loc env root ty_root ie`: elaboration of an
    initialization expression; returns the corresponding initializer. -/
def elab_init (ee : ExprElab) (l : loc) (env : Env.t) (root : String)
    (ty_root : typ) (ie : init_expression) : InitM (init × Env.t) := do
  if is_function_type env ty_root then do
    error l "illegal initializer (only variables can be initialized)"
    throw .Exit
  try
    -- Start with the top-level object initialized to default
    elab_item ee l env (← I.top env root ty_root) ie []
  catch e =>
    match e with
    | .No_default_init => do
        error l s!"variable has incomplete type {print_typ env ty_root}"
        throw .Exit
    | e => throw e

/-- OCaml `elab_initial loc env root ty ie`: elaboration of a top-level
    initializer. -/
def elab_initial (ee : ExprElab) (l : loc) (env : Env.t) (root : String) (ty : typ)
    (ie : init_expression) : ElabM (Option (init × Env.t)) := do
  match ie with
  | .NO_INIT => return none
  | _ =>
      match ← (elab_init ee l env root ty ie).run with
      | .ok r => return some r
      | .error .Exit => return none  -- error was already reported
      | .error .No_default_init => return none  -- converted to `Exit` above
      | .error (.Env_error msg) => do
          error l (Env.error_message msg)
          return none

/-- OCaml `fixup_typ loc env ty init`: complete an array type with the
    size obtained from the initializer, so that `int x[] = { 1, 2, 3 }`
    becomes `int x[3] = …`. -/
def fixup_typ (l : loc) (env : Env.t) (ty : typ) (i : init) : ElabM typ := do
  match unroll env ty, i with
  | .TArray ty_elt none attr, .Init_array il => do
      if il.isEmpty then
        warning l .Zero_length_array "zero size arrays are an extension"
      return .TArray ty_elt (some (Int.ofNat il.length)) attr
  | _, _ => return ty

/-- OCaml `elab_initializer loc env root ty ie`: entry point of the
    initializer elaborator. -/
def elab_initializer (ee : ExprElab) (l : loc) (env : Env.t) (root : String) (ty : typ)
    (ie : init_expression) : ElabM (typ × Option init × Env.t) := do
  match ← elab_initial ee l env root ty ie with
  | none => return (ty, none, env)
  | some (i, env') => return (← fixup_typ l env' ty i, some i, env')


/-! ## Contexts for elaborating statements and expressions -/

/-- OCaml `elab_context`. -/
structure elab_context : Type where
  /-- Return type for the function. -/
  ctx_return_typ : typ
  /-- All labels defined in the function. -/
  ctx_labels : Std.TreeSet String compare
  /-- Is `break` allowed? -/
  ctx_break : Bool
  /-- Is `continue` allowed? -/
  ctx_continue : Bool
  /-- Type of the controlling switch expression, or `none` outside of a
      switch. -/
  ctx_in_switch : Option typ
  /-- Is this a vararg function? -/
  ctx_vararg : Bool
  /-- Is this a non-static inline function? -/
  ctx_nonstatic_inline : Bool

instance : Inhabited elab_context :=
  ⟨{ ctx_return_typ := .TVoid [], ctx_labels := {}, ctx_break := false,
     ctx_continue := false, ctx_in_switch := none, ctx_vararg := false,
     ctx_nonstatic_inline := false }⟩

/-- OCaml `ctx_constexp`: context for evaluating compile-time constant
    expressions.  Only the `ctx_vararg` and `ctx_nonstatic_inline` fields
    matter. -/
def ctx_constexp : elab_context := default

/-! ## Elaboration of expressions -/

/-- OCaml `check_ptr_arith env ty s` (local to `elab_expr`). -/
def check_ptr_arith (l : loc) (env : Env.t) (ty : typ) (s : String) : ElabM Unit := do
  match unroll env ty with
  | .TVoid _ => error l s!"illegal arithmetic on a pointer to void in {s}"
  | .TFun _ _ _ _ =>
      error l s!"illegal arithmetic on a pointer to the function type {print_typ env ty} in {s}"
  | _ =>
      if incomplete_type env ty then
        error l s!"arithmetic on a pointer to an incomplete type {print_typ env ty} in {s}"

/-- OCaml `check_static_var env id sto ty` (local to `elab_expr`). -/
def check_static_var (ctx : elab_context) (l : loc) (env : Env.t) (id : ident)
    (sto : C.storage) (ty : typ) : ElabM Unit := do
  if ctx.ctx_nonstatic_inline && sto == .Storage_static
      && (attributes_of_type env ty).contains .AConst then
    warning l .Static_in_inline
      s!"static variable '{id.name}' is used in an inline function with external linkage"

/-- The `access` local function of the `MEMBEROF` case of OCaml
    `elab_expr`.  A field of a const/volatile struct or union is itself
    const/volatile. -/
def member_access_dot_in (registry : attribute_registry) (env : Env.t)
    (attrs : attributes) (b1 : exp) : List field → exp
  | [] => b1
  | fld :: rest =>
      let b := member_access_dot_in registry env attrs b1 rest
      ⟨.EUnop (.Odot fld.fld_name) b,
       add_attributes_type_in registry (attrs.filter attr_inherited_by_members)
         (type_of_member env fld)⟩

def member_access_dot (env : Env.t) (attrs : attributes) (b1 : exp) : List field → exp :=
  member_access_dot_in frontend_attribute_registry env attrs b1

/-- The `access` local function of the `MEMBEROFPTR` case of OCaml
    `elab_expr` (the `[]` case is `assert false` in OCaml). -/
def member_access_arrow_in (registry : attribute_registry) (env : Env.t)
    (attrs : attributes) (b1 : exp) : List field → exp
  | [] => b1
  | [fld] =>
      ⟨.EUnop (.Oarrow fld.fld_name) b1,
       add_attributes_type_in registry (attrs.filter attr_inherited_by_members)
         (type_of_member env fld)⟩
  | fld :: rest =>
      let b := member_access_arrow_in registry env attrs b1 rest
      ⟨.EUnop (.Odot fld.fld_name) b,
       add_attributes_type_in registry (attrs.filter attr_inherited_by_members)
         (type_of_member env fld)⟩

def member_access_arrow (env : Env.t) (attrs : attributes) (b1 : exp) : List field → exp :=
  member_access_arrow_in frontend_attribute_registry env attrs b1

/-- The `offset_of_list` local function of the `BUILTIN_OFFSETOF` case of
    OCaml `elab_expr`. -/
def offset_of_list (l : loc) (acc : Int) (env : Env.t) (ty : typ) :
    List field → ElabM (Int × typ)
  | [] => return (acc, ty)
  | fld :: rest => do
      if fld.fld_bitfield.isSome then
        fatal_error l s!"cannot compute offset of bit-field '{fld.fld_name}'"
      let off := offsetof env ty fld
      offset_of_list l (acc + Int.ofNat off) env fld.fld_typ rest

/-- OCaml `elab_arguments argno args params vararg` (local to
    `elab_expr`): type-checking of function arguments. -/
def elab_arguments (l : loc) (argno : Nat) (args : List exp) (env : Env.t)
    (params : List (ident × typ)) (vararg : Bool) : ElabM (List exp × Env.t) := do
  match args, params with
  | [], [] => return ([], env)
  | [], _ :: _ => do
      let found := argno - 1
      let expected := params.length + found
      let va := if vararg then "at least " else ""
      error l s!"too few arguments to function call, expected {va}{expected}, have {found}"
      return ([], env)
  | _ :: _, [] =>
      if vararg then return (args, env)
      else do
        let expected := argno - 1
        let found := args.length + expected
        error l s!"too many arguments to function call, expected {expected}, have {found}"
        return (args, env)
  | arg1 :: argl, (_, ty_p) :: paraml => do
      let ty_a := argument_conversion env arg1.etyp
      if !valid_assignment env ⟨arg1.edesc, ty_a⟩ ty_p then
        if valid_cast env ty_a ty_p then
          if int_pointer_conversion env ty_a ty_p then
            warning l .Int_conversion
              s!"incompatible integer-pointer conversion: passing {print_typ env ty_a} to parameter {argno} of type {print_typ env ty_p}"
          else
            warning l .Unnamed
              s!"incompatible conversion: passing {print_typ env ty_a} to parameter {argno} of type {print_typ env ty_p}"
        else
          error l
            s!"passing {print_typ env ty_a} to parameter {argno} of incompatible type {print_typ env ty_p}"
      let (rest, env) ← elab_arguments l (argno + 1) argl env paraml vararg
      return (arg1 :: rest, env)

mutual

/-- Fuel gate for expression elaboration. -/
private def elabExprFuel (fuel : Nat) (ctx : elab_context) (l : loc)
    (env : Env.t) (a : expression) : ElabM (exp × Env.t) := do
  let nextFuel ← takeRecursionFuel l "expression" fuel
  elabExprCore nextFuel.val ctx l env a
termination_by 3 * fuel
decreasing_by all_goals omega

/-- OCaml `elab_expr ctx loc env a` (and its inner `elab env`):
    elaboration of expressions, C99 section 6.5. -/
private def elabExprCore (fuel : Nat) (ctx : elab_context) (l : loc) (env : Env.t) :
    expression → ElabM (exp × Env.t)

  -- 6.5.1 Primary expressions
  | .VARIABLE s => do
      match ← wrap l (Env.lookup_ident env s) with
      | (id, .II_ident sto ty) => do
          check_static_var ctx l env id sto ty
          return (⟨.EVar id, ty⟩, env)
      | (id, .II_enum v) =>
          return (⟨.EConst (.CEnum id v), .TInt enum_ikind []⟩, env)
  | .CONSTANT cst => do
      let cst' ← elab_constant l cst
      return (⟨.EConst cst', type_of_constant cst'⟩, env)

  -- 6.5.1.1 Generic selection
  | .GENERIC a1 assoc => do
      warning l .Celeven_extension "'_Generic' is a C11 extension"
      let (b1, env) ← elabExprFuel fuel ctx l env a1
      let (bssoc, env) ← elabGenericAssociationFuel fuel ctx l env assoc
      let ty := erase_attributes_type env (pointer_decay env b1.etyp)
      let exact_match : (Option typ × exp) → Bool
        | (none, _) => false
        | (some ty', _) => compatible_types .AttrCompat env ty ty'
      let default_match : (Option typ × exp) → Bool
        | (none, _) => true
        | (some _, _) => false
      match bssoc.filter exact_match with
      | (_, b) :: others => do
          if !others.isEmpty then
            error l
              s!"'_Generic' selector of type {print_typ env ty} is compatible with several associations"
          return (b, env)
      | [] =>
          match bssoc.find? default_match with
          | some (_, b) => return (b, env)
          | none =>
              fatal_error l
                s!"'_Generic' selector of type {print_typ env ty} is not compatible with any association"

  -- 6.5.2 Postfix expressions
  | .INDEX a1 a2 => do            -- `e1[e2]`
      let (b1, env) ← elabExprFuel fuel ctx l env a1
      let (b2, env) ← elabExprFuel fuel ctx l env a2
      let tres ←
        match unroll env b1.etyp, unroll env b2.etyp with
        | .TPtr t _, .TInt _ _ | .TPtr t _, .TEnum _ _
        | .TArray t _ _, .TInt _ _ | .TArray t _ _, .TEnum _ _ => pure t
        | .TInt _ _, .TPtr t _ | .TEnum _ _, .TPtr t _
        | .TInt _ _, .TArray t _ _ | .TEnum _ _, .TArray t _ _ => pure t
        | _, _ => fatal_error l "subscripted value is neither an array nor pointer"
      return (⟨.EBinop .Oindex b1 b2 (.TPtr tres []), tres⟩, env)
  | .MEMBEROF a1 fieldname => do
      let (b1, env) ← elabExprFuel fuel ctx l env a1
      let (fld, attrs) ←
        match unroll env b1.etyp with
        | .TStruct id attrs => do
            pure (← wrap l (Env.find_struct_member env id fieldname), attrs)
        | .TUnion id attrs => do
            pure (← wrap l (Env.find_union_member env id fieldname), attrs)
        | _ =>
            fatal_error l
              s!"request for member '{fieldname}' in something not a structure or union"
      let registry := (← getThe ElabState).attributeRegistry
      return (member_access_dot_in registry env attrs b1 fld, env)
  | .MEMBEROFPTR a1 fieldname => do
      let (b1, env) ← elabExprFuel fuel ctx l env a1
      let (fld, attrs) ←
        match unroll env b1.etyp with
        | .TPtr t _ | .TArray t _ _ =>
            match unroll env t with
            | .TStruct id attrs => do
                pure (← wrap l (Env.find_struct_member env id fieldname), attrs)
            | .TUnion id attrs => do
                pure (← wrap l (Env.find_union_member env id fieldname), attrs)
            | _ =>
                fatal_error l
                  s!"request for member '{fieldname}' in something not a structure or union"
        | _ =>
            fatal_error l s!"member reference type {print_typ env b1.etyp} is not a pointer"
      let registry := (← getThe ElabState).attributeRegistry
      return (member_access_arrow_in registry env attrs b1 fld, env)

  -- Hack to treat `vararg.h` functions the GCC way.  Helps with testing.
  --   `va_start(ap,n)`  (preprocessing) → `__builtin_va_start(ap, arg)`
  --                     (elaboration)   → `__builtin_va_start(ap)`
  --   `va_arg(ap, ty)`  (preprocessing) → `__builtin_va_arg(ap, ty)`
  --                     (elaboration)   → `__builtin_va_arg(ap, sizeof(ty))`
  | .CALL (.VARIABLE "__builtin_va_start") args => do
      if !ctx.ctx_vararg then
        error l "'va_start' used in function with fixed args"
      let (b1, env) ← elabExprFuel fuel ctx l env (.VARIABLE "__builtin_va_start")
      match args with
      | [a2, a3] => do
          let (b2, env) ← elabExprFuel fuel ctx l env a2
          let (_b3, env) ← elabExprFuel fuel ctx l env a3
          return (⟨.ECall b1 [b2], .TVoid []⟩, env)
      | _ => fatal_error l "'__builtin_va_start' expects 2 arguments"
  | .BUILTIN_VA_ARG a2 a3 => do
      let ident ←
        match ← wrap l (Env.lookup_ident env "__builtin_va_arg") with
        | (id, .II_ident _ ty) => pure (⟨.EVar id, ty⟩ : exp)
        | _ => fatal_error l "'__builtin_va_arg' is not a function"  -- OCaml: assert false
      let (b2, env) ← elabExprFuel fuel ctx l env a2
      let (b3, env) ← elabExprFuel fuel ctx l env (.TYPE_SIZEOF a3)
      let ty ←
        match b3.edesc with
        | .ESizeof ty => pure ty
        | _ => fatal_error l "'va_arg' type is ill-formed"  -- OCaml: assert false
      let ty' := default_argument_conversion env ty
      if !compatible_types .AttrIgnoreTop env ty ty' then
        warning l .Varargs
          s!"{print_typ env ty} is promoted to {print_typ env ty'} when passed through '...'. You should pass {print_typ env ty'}, not {print_typ env ty}, to 'va_arg'"
      return (⟨.ECall ident [b2, b3], ty⟩, env)
  | .CALL (.VARIABLE "__builtin_constant_p") al => do
      match al with
      | [a1] => do
          let (b1, env) ← elabExprFuel fuel ctx l env a1
          let v : Int := if Ceval.is_constant_expr env b1 then 1 else 0
          return (intconst v .IInt, env)
      | _ => fatal_error l "'__builtin_constant_p' expects one argument"
  | .CALL (.VARIABLE "__builtin_sel") al => do
      match al with
      | [a1, a2, a3] => do
          let (b0, env) ← elabExprFuel fuel ctx l env (.VARIABLE "__builtin_sel")
          let (b1, env) ← elabExprFuel fuel ctx l env a1
          let (b2, env) ← elabExprFuel fuel ctx l env a2
          let (b3, env) ← elabExprFuel fuel ctx l env a3
          if !is_scalar_type env b1.etyp then
            error l
              s!"first argument of '__builtin_sel' is not a scalar type (invalid {print_typ env b1.etyp})"
          let tyres ←
            match pointer_decay env b2.etyp, pointer_decay env b3.etyp with
            | .TPtr ty1 at1, .TPtr ty2 at2 =>
                if is_void_type env ty1 || is_void_type env ty2 then
                  pure (.TPtr (.TVoid (add_attributes at1 at2)) [])
                else
                  match combine_types .AttrIgnoreAll env (.TPtr ty1 at1) (.TPtr ty2 at2) with
                  | none => do
                      warning l .Pointer_type_mismatch
                        s!"the second and third arguments of '__builtin_sel' have incompatible pointer types ({print_typ env (.TPtr ty1 at1)} and {print_typ env (.TPtr ty2 at2)})"
                      -- tolerance
                      pure (.TPtr (.TVoid (add_attributes at1 at2)) [])
                  | some ty => pure ty
            | .TInt _ _, .TInt _ _ | .TInt _ _, .TFloat _ _ | .TInt _ _, .TEnum _ _
            | .TFloat _ _, .TInt _ _ | .TFloat _ _, .TFloat _ _ | .TFloat _ _, .TEnum _ _
            | .TEnum _ _, .TInt _ _ | .TEnum _ _, .TFloat _ _ | .TEnum _ _, .TEnum _ _ =>
                pure (binary_conversion env b2.etyp b3.etyp)
            | _, _ =>
                fatal_error l
                  s!"wrong types ({print_typ env b2.etyp} and {print_typ env b3.etyp}) for the second and third arguments of '__builtin_sel'"
          return (⟨.ECall b0 [b1, b2, b3], tyres⟩, env)
      | _ => fatal_error l "'__builtin_sel' expect 3 arguments"
  | .CALL a1 al => do
      -- Catch the old-style usage of calling a function without having
      -- declared it
      let (b1, env) ←
        match a1 with
        | .VARIABLE n =>
            if !Env.ident_is_bound env n then do
              let is_builtin := n.length > 10 && n.startsWith "__builtin_"
              if is_builtin then error l s!"use of unknown builtin '{n}'"
              else
                warning l .Implicit_function_declaration
                  s!"implicit declaration of function '{n}' is invalid in C99"
              let ty : typ := .TFun (.TInt .IInt []) none false []
              -- Check against other definitions and enter in env
              let (id, sto, env, ty, linkage) ←
                enter_or_refine_ident true l env n .Storage_extern ty
              -- Emit an extern declaration for it
              emit_elab env l (.Gdecl ⟨sto, id, ty, none⟩) (linkage := linkage)
              -- `pure`, not `return`: the latter would leave the elaboration
              -- of the whole call with the function alone as its result.
              pure (⟨.EVar id, ty⟩, env)
            else elabExprFuel fuel ctx l env a1
        | _ => elabExprFuel fuel ctx l env a1
      let (bl, env) ← mmap (fun e a => do
        let (b, e) ← elabExprFuel fuel ctx l e a; return (b, e)) env al
      -- Extract type information
      let (res, args, vararg) ←
        match unroll env b1.etyp with
        | .TFun res args vararg _ => pure (res, args, vararg)
        | .TPtr ty _ =>
            match unroll env ty with
            | .TFun res args vararg _ => pure (res, args, vararg)
            | _ =>
                fatal_error l
                  s!"called object type {print_typ env b1.etyp} is neither a function nor function pointer"
        | _ =>
            fatal_error l
              s!"called object type {print_typ env b1.etyp} is neither a function nor function pointer"
      -- Type-check the arguments against the prototype
      let (bl', env) ←
        match args with
        | none => do
            for arg in bl do
              let arg_typ := argument_conversion env arg.etyp
              if incomplete_type env arg_typ then
                error l s!"argument type {print_typ env arg.etyp} is incomplete"
            pure (bl, env)
        | some proto => elab_arguments l 1 bl env proto vararg
      return (⟨.ECall b1 bl', res⟩, env)

  | .UNARY .POSINCR a1 => elabPrePostIncrDecrFuel fuel ctx l env .Opostincr "increment" a1
  | .UNARY .POSDECR a1 => elabPrePostIncrDecrFuel fuel ctx l env .Opostdecr "decrement" a1

  -- 6.5.4 Cast operators
  | .CAST (spec, dcl) (.SINGLE_INIT a1) => do
      let (ty, env) ← elab_type (elabExprFFuel fuel) l env spec dcl
      let (b1, env) ← elabExprFuel fuel ctx l env a1
      if !valid_cast env b1.etyp ty then
        match unroll env b1.etyp, unroll env ty with
        | _, .TStruct _ _ | _, .TUnion _ _ | _, .TVoid _ =>
            error l
              s!"used type {print_typ env ty} where arithmetic or pointer type is required"
        | .TStruct _ _, _ | .TUnion _ _, _ | .TVoid _, _ =>
            error l
              s!"operand of type {print_typ env b1.etyp} where arithmetic or pointer type is required"
        | .TFloat _ _, .TPtr _ _ =>
            error l s!"operand of type {print_typ env b1.etyp} cannot be cast to a pointer type"
        | .TPtr _ _, .TFloat _ _ =>
            error l s!"pointer cannot be cast to type {print_typ env ty}"
        | _, _ =>
            error l s!"illegal cast from {print_typ env b1.etyp} to {print_typ env ty}"
      return (⟨.ECast ty b1, ty⟩, env)

  -- 6.5.2.5 Compound literals
  | .CAST (spec, dcl) ie => do
      let (ty, env) ← elab_type (elabExprFFuel fuel) l env spec dcl
      if !is_array_type env ty && incomplete_type env ty then
        fatal_error l
          s!"ill-formed compound literal with incomplete type {print_typ env ty}"
      match ← elab_initializer (elabExprFFuel fuel) l env "<compound literal>" ty ie with
      | (ty', some i, env') => return (⟨.ECompound ty' i, ty'⟩, env')
      | (_, none, _) => fatal_error l "ill-formed compound literal"

  -- 6.5.3 Unary expressions
  | .EXPR_SIZEOF a1 => do
      let (b1, env) ← elabExprFuel fuel ctx l env a1
      if incomplete_type env b1.etyp then
        fatal_error l
          s!"invalid application of 'sizeof' to an incomplete type {print_typ env b1.etyp}"
      if is_bitfield env b1 then
        fatal_error l "invalid application of 'sizeof' to a bit-field"
      return (⟨.ESizeof b1.etyp, .TInt (size_t_ikind ()) []⟩, env)
  | .TYPE_SIZEOF (spec, dcl) => do
      let (ty, env') ← elab_type (elabExprFFuel fuel) l env spec dcl
      if incomplete_type env' ty then
        fatal_error l
          s!"invalid application of 'sizeof' to an incomplete type {print_typ env ty}"
      return (⟨.ESizeof ty, .TInt (size_t_ikind ()) []⟩, env')
  | .ALIGNOF (spec, dcl) => do
      let (ty, env') ← elab_type (elabExprFFuel fuel) l env spec dcl
      warning l .Celeven_extension "'_Alignof' is a C11 extension"
      if incomplete_type env' ty then
        fatal_error l
          s!"invalid application of 'alignof' to an incomplete type {print_typ env ty}"
      return (⟨.EAlignof ty, .TInt (size_t_ikind ()) []⟩, env')
  | .BUILTIN_OFFSETOF (spec, dcl) mem => do
      let (ty, env) ← elab_type (elabExprFFuel fuel) l env spec dcl
      if incomplete_type env ty then
        fatal_error l s!"offsetof of incomplete type {print_typ env ty}"
      let (env, offset, _) ← offsetofFoldFuel fuel ctx l (env, 0, ty) mem
      let size_t := size_t_ikind ()
      let offset := Ceval.normalize_int offset size_t
      return (⟨.EConst (.CInt offset size_t ""), .TInt size_t []⟩, env)

  | .UNARY .PLUS a1 => do
      let (b1, env) ← elabExprFuel fuel ctx l env a1
      if !is_arith_type env b1.etyp then
        fatal_error l s!"invalid argument type {print_typ env b1.etyp} to unary '+'"
      return (⟨.EUnop .Oplus b1, unary_conversion env b1.etyp⟩, env)
  | .UNARY .MINUS a1 => do
      let (b1, env) ← elabExprFuel fuel ctx l env a1
      if !is_arith_type env b1.etyp then
        fatal_error l s!"invalid argument type {print_typ env b1.etyp} to unary '-'"
      return (⟨.EUnop .Ominus b1, unary_conversion env b1.etyp⟩, env)
  | .UNARY .BNOT a1 => do
      let (b1, env) ← elabExprFuel fuel ctx l env a1
      if !is_integer_type env b1.etyp then
        fatal_error l s!"invalid argument type {print_typ env b1.etyp} to unary '~'"
      return (⟨.EUnop .Onot b1, unary_conversion env b1.etyp⟩, env)
  | .UNARY .NOT a1 => do
      let (b1, env) ← elabExprFuel fuel ctx l env a1
      if !is_scalar_type env b1.etyp then
        fatal_error l s!"invalid argument type {print_typ env b1.etyp} to unary '!'"
      return (⟨.EUnop .Olognot b1, .TInt .IInt []⟩, env)
  | .UNARY .ADDROF a1 => do
      let (b1, env) ← elabExprFuel fuel ctx l env a1
      if !(is_lvalue b1 || is_function_type env b1.etyp) then
        error l s!"argument of '&' is not an lvalue (invalid {print_typ env b1.etyp})"
      match b1.edesc with
      | .EVar id => do
          match ← wrap l (Env.find_ident env id) with
          | .II_ident .Storage_register _ =>
              error l s!"address of register variable '{id.name}' requested"
          | _ => pure ()
      | .EUnop (.Odot f) b2 =>
          -- (Lean's `field_of_dot_access` returns an `Option`, where the
          -- OCaml one raises `Env.Error`; the field always exists here.)
          match field_of_dot_access env b2.etyp f with
          | some fld => if fld.fld_bitfield.isSome then
              error l s!"address of bit-field '{f}' requested"
          | none => pure ()
      | .EUnop (.Oarrow f) b2 =>
          match field_of_arrow_access env b2.etyp f with
          | some fld => if fld.fld_bitfield.isSome then
              error l s!"address of bit-field '{f}' requested"
          | none => pure ()
      | _ => pure ()
      return (⟨.EUnop .Oaddrof b1, .TPtr b1.etyp []⟩, env)
  | .UNARY .MEMOF a1 => do
      let (b1, env) ← elabExprFuel fuel ctx l env a1
      match unroll env b1.etyp with
      -- `*` applied to a function type has no effect
      | .TFun _ _ _ _ => return (b1, env)
      | .TPtr ty _ | .TArray ty _ _ => return (⟨.EUnop .Oderef b1, ty⟩, env)
      | _ =>
          fatal_error l
            s!"argument of unary '*' is not a pointer ({print_typ env b1.etyp} invalid)"
  | .UNARY .PREINCR a1 => elabPrePostIncrDecrFuel fuel ctx l env .Opreincr "increment" a1
  | .UNARY .PREDECR a1 => elabPrePostIncrDecrFuel fuel ctx l env .Opredecr "decrement" a1

  -- 6.5.5 to 6.5.12  Binary operator expressions
  | .BINARY .MUL a1 a2 => elabBinaryArithmeticFuel fuel ctx l env "*" .Omul a1 a2
  | .BINARY .DIV a1 a2 => elabBinaryArithmeticFuel fuel ctx l env "/" .Odiv a1 a2
  | .BINARY .MOD a1 a2 => elabBinaryIntegerFuel fuel ctx l env "%" .Omod a1 a2
  | .BINARY .ADD a1 a2 => do
      let (b1, env) ← elabExprFuel fuel ctx l env a1
      let (b2, env) ← elabExprFuel fuel ctx l env a2
      let tyres ←
        if is_arith_type env b1.etyp && is_arith_type env b2.etyp then
          pure (binary_conversion env b1.etyp b2.etyp)
        else do
          let ty ←
            match unroll env b1.etyp, unroll env b2.etyp with
            | .TPtr ty _, .TInt _ _ | .TPtr ty _, .TEnum _ _
            | .TArray ty _ _, .TInt _ _ | .TArray ty _ _, .TEnum _ _ => pure ty
            | .TInt _ _, .TPtr ty _ | .TEnum _ _, .TPtr ty _
            | .TInt _ _, .TArray ty _ _ | .TEnum _ _, .TArray ty _ _ => pure ty
            | _, _ =>
                fatal_error l
                  s!"invalid operands to binary '+' ({print_typ env b1.etyp} and {print_typ env b2.etyp})"
          check_ptr_arith l env ty "binary '+'"
          pure (.TPtr ty [])
      return (⟨.EBinop .Oadd b1 b2 tyres, tyres⟩, env)
  | .BINARY .SUB a1 a2 => do
      let (b1, env) ← elabExprFuel fuel ctx l env a1
      let (b2, env) ← elabExprFuel fuel ctx l env a2
      let (tyop, tyres) ←
        if is_arith_type env b1.etyp && is_arith_type env b2.etyp then
          let tyres := binary_conversion env b1.etyp b2.etyp
          pure (tyres, tyres)
        else
          match unroll env b1.etyp, unroll env b2.etyp with
          | .TPtr ty1 _, .TPtr ty2 _ | .TPtr ty1 _, .TArray ty2 _ _
          | .TArray ty1 _ _, .TPtr ty2 _ | .TArray ty1 _ _, .TArray ty2 _ _ => do
              if !compatible_types .AttrIgnoreAll env ty1 ty2 then
                error l
                  s!"{print_typ env b1.etyp} and {print_typ env b1.etyp} are not pointers to compatible types"
              check_ptr_arith l env ty1 "binary '-'"
              check_ptr_arith l env ty2 "binary '-'"
              if sizeof env ty1 == some 0 then
                error l "subtraction between two pointers to zero-sized objects"
              pure (.TPtr ty1 [], .TInt (ptrdiff_t_ikind ()) [])
          | .TPtr ty _, .TInt _ _ | .TPtr ty _, .TEnum _ _
          | .TArray ty _ _, .TInt _ _ | .TArray ty _ _, .TEnum _ _ => do
              check_ptr_arith l env ty "binary '-'"
              pure (.TPtr ty [], .TPtr ty [])
          | _, _ =>
              fatal_error l
                s!"invalid operands to binary '-' ({print_typ env b1.etyp} and {print_typ env b2.etyp})"
      return (⟨.EBinop .Osub b1 b2 tyop, tyres⟩, env)
  | .BINARY .SHL a1 a2 => elabShiftFuel fuel ctx l env "<<" .Oshl a1 a2
  | .BINARY .SHR a1 a2 => elabShiftFuel fuel ctx l env ">>" .Oshr a1 a2
  | .BINARY .EQ a1 a2 => elabComparisonFuel fuel ctx l env .Oeq a1 a2
  | .BINARY .NE a1 a2 => elabComparisonFuel fuel ctx l env .One a1 a2
  | .BINARY .LT a1 a2 => elabComparisonFuel fuel ctx l env .Olt a1 a2
  | .BINARY .GT a1 a2 => elabComparisonFuel fuel ctx l env .Ogt a1 a2
  | .BINARY .LE a1 a2 => elabComparisonFuel fuel ctx l env .Ole a1 a2
  | .BINARY .GE a1 a2 => elabComparisonFuel fuel ctx l env .Oge a1 a2
  | .BINARY .BAND a1 a2 => elabBinaryIntegerFuel fuel ctx l env "&" .Oand a1 a2
  | .BINARY .BOR a1 a2 => elabBinaryIntegerFuel fuel ctx l env "|" .Oor a1 a2
  | .BINARY .XOR a1 a2 => elabBinaryIntegerFuel fuel ctx l env "^" .Oxor a1 a2

  -- 6.5.13 and 6.5.14 Logical operator expressions
  | .BINARY .AND a1 a2 => elabLogicalOperatorFuel fuel ctx l env "&&" .Ologand a1 a2
  | .BINARY .OR a1 a2 => elabLogicalOperatorFuel fuel ctx l env "||" .Ologor a1 a2

  -- 6.5.15 Conditional expressions
  | .QUESTION a1 a2 a3 => do
      let (b1, env) ← elabExprFuel fuel ctx l env a1
      let (b2, env) ← elabExprFuel fuel ctx l env a2
      let (b3, env) ← elabExprFuel fuel ctx l env a3
      if !is_scalar_type env b1.etyp then
        error l
          s!"first argument of '?:' is not a scalar type (invalid {print_typ env b1.etyp})"
      match pointer_decay env b2.etyp, pointer_decay env b3.etyp with
      | .TPtr ty1 at1, .TPtr ty2 at2 => do
          let tyres ←
            if is_void_type env ty1 || is_void_type env ty2 then
              pure (.TPtr (.TVoid (add_attributes at1 at2)) [])
            else
              match combine_types .AttrIgnoreAll env (.TPtr ty1 at1) (.TPtr ty2 at2) with
              | none => do
                  warning l .Pointer_type_mismatch
                    s!"the second and third argument of '?:' have incompatible pointer types ({print_typ env (.TPtr ty1 at1)} and {print_typ env (.TPtr ty2 at2)})"
                  -- tolerance
                  pure (.TPtr (.TVoid (add_attributes at1 at2)) [])
              | some ty => pure ty
          return (⟨.EConditional b1 b2 b3, tyres⟩, env)
      | .TInt _ _, .TInt _ _ | .TInt _ _, .TFloat _ _ | .TInt _ _, .TEnum _ _
      | .TFloat _ _, .TInt _ _ | .TFloat _ _, .TFloat _ _ | .TFloat _ _, .TEnum _ _
      | .TEnum _ _, .TInt _ _ | .TEnum _ _, .TFloat _ _ | .TEnum _ _, .TEnum _ _ =>
          return (⟨.EConditional b1 b2 b3, binary_conversion env b2.etyp b3.etyp⟩, env)
      | .TPtr ty1 _, .TInt _ _ =>
          if is_literal_0 b3 then
            return (⟨.EConditional b1 b2 nullconst, .TPtr ty1 []⟩, env)
          else
            elab_question_default l env b1 b2 b3
      | .TInt _ _, .TPtr ty2 _ =>
          if is_literal_0 b2 then
            return (⟨.EConditional b1 nullconst b3, .TPtr ty2 []⟩, env)
          else
            elab_question_default l env b1 b2 b3
      | _, _ => elab_question_default l env b1 b2 b3

  -- 6.5.16 Assignment expressions
  | .BINARY .ASSIGN a1 a2 => do
      let (b1, env) ← elabExprFuel fuel ctx l env a1
      let (b2, env) ← elabExprFuel fuel ctx l env a2
      if (attributes_of_type env b1.etyp).contains .AConst then
        error l "left-hand side of assignment has 'const' type"
      if !is_modifiable_lvalue env b1 then
        error l "expression is not assignable"
      if !valid_assignment env b2 b1.etyp then
        if valid_cast env b2.etyp b1.etyp then
          if int_pointer_conversion env b2.etyp b1.etyp then
            warning l .Int_conversion
              s!"incompatible integer-pointer conversion: assigning to {print_typ env b1.etyp} from {print_typ env b2.etyp}"
          else
            warning l .Unnamed
              s!"incompatible conversion: assigning to {print_typ env b1.etyp} from {print_typ env b2.etyp}"
        else
          error l
            s!"assigning to {print_typ env b1.etyp} from incompatible type {print_typ env b2.etyp}"
      return (⟨.EBinop .Oassign b1 b2 b1.etyp, b1.etyp⟩, env)
  | .BINARY .ADD_ASSIGN a1 a2 => elabAssignOpFuel fuel ctx l env .ADD .Oadd_assign a1 a2
  | .BINARY .SUB_ASSIGN a1 a2 => elabAssignOpFuel fuel ctx l env .SUB .Osub_assign a1 a2
  | .BINARY .MUL_ASSIGN a1 a2 => elabAssignOpFuel fuel ctx l env .MUL .Omul_assign a1 a2
  | .BINARY .DIV_ASSIGN a1 a2 => elabAssignOpFuel fuel ctx l env .DIV .Odiv_assign a1 a2
  | .BINARY .MOD_ASSIGN a1 a2 => elabAssignOpFuel fuel ctx l env .MOD .Omod_assign a1 a2
  | .BINARY .BAND_ASSIGN a1 a2 => elabAssignOpFuel fuel ctx l env .BAND .Oand_assign a1 a2
  | .BINARY .BOR_ASSIGN a1 a2 => elabAssignOpFuel fuel ctx l env .BOR .Oor_assign a1 a2
  | .BINARY .XOR_ASSIGN a1 a2 => elabAssignOpFuel fuel ctx l env .XOR .Oxor_assign a1 a2
  | .BINARY .SHL_ASSIGN a1 a2 => elabAssignOpFuel fuel ctx l env .SHL .Oshl_assign a1 a2
  | .BINARY .SHR_ASSIGN a1 a2 => elabAssignOpFuel fuel ctx l env .SHR .Oshr_assign a1 a2

  -- 6.5.17 Sequential expressions
  | .BINARY .COMMA a1 a2 => do
      let (b1, env) ← elabExprFuel fuel ctx l env a1
      let (b2, env) ← elabExprFuel fuel ctx l env a2
      let ty2 := pointer_decay env b2.etyp
      return (⟨.EBinop .Ocomma b1 b2 ty2, ty2⟩, env)
termination_by 3 * fuel + 2
decreasing_by all_goals omega

/-- Fuel-threaded form of OCaml's `elab_expr_f` callback. -/
private def elabExprFFuel (fuel : Nat) : ExprElab := fun l env a => do
  let nextFuel ← takeRecursionFuel l "expression" fuel
  elabExprFuel nextFuel.val ctx_constexp l env a
termination_by 3 * fuel + 1
decreasing_by all_goals omega

/-- The last case of the OCaml `?:` match, used as a fallthrough for the
    two `is_literal_0` guards. -/
def elab_question_default (l : loc) (env : Env.t) (b1 b2 b3 : exp) :
    ElabM (exp × Env.t) := do
  let ty1 := pointer_decay env b2.etyp
  let ty2 := pointer_decay env b3.etyp
  match combine_types .AttrIgnoreAll env ty1 ty2 with
  | none =>
      fatal_error l
        s!"the second and third argument of '?:' incompatible types ({print_typ env ty1} and {print_typ env ty2})"
  | some tyres => return (⟨.EConditional b1 b2 b3, tyres⟩, env)

/-- OCaml `elab_pre_post_incr_decr env op msg a1`. -/
private def elabPrePostIncrDecrFuel (fuel : Nat) (ctx : elab_context)
    (l : loc) (env : Env.t)
    (op : C.unary_operator) (msg : String) (a1 : expression) : ElabM (exp × Env.t) := do
  let nextFuel ← takeRecursionFuel l "expression" fuel
  let (b1, env) ← elabExprFuel nextFuel.val ctx l env a1
  if !is_modifiable_lvalue env b1 then
    error l "expression is not assignable"
  if !is_scalar_type env b1.etyp then
    error l s!"cannot {msg} value of type {print_typ env b1.etyp}"
  match unroll env b1.etyp with
  | .TPtr ty _ | .TArray ty _ _ => check_ptr_arith l env ty s!"unary {msg}"
  | _ => pure ()
  return (⟨.EUnop op b1, b1.etyp⟩, env)
termination_by 3 * fuel + 1
decreasing_by all_goals omega

/-- OCaml `elab_binary_integer env msg op a1 a2`: elaboration of binary
    operators over integers. -/
private def elabBinaryIntegerFuel (fuel : Nat) (ctx : elab_context)
    (l : loc) (env : Env.t) (msg : String)
    (op : C.binary_operator) (a1 a2 : expression) : ElabM (exp × Env.t) := do
  let nextFuel ← takeRecursionFuel l "expression" fuel
  let (b1, env) ← elabExprFuel nextFuel.val ctx l env a1
  let (b2, env) ← elabExprFuel nextFuel.val ctx l env a2
  if !(is_integer_type env b1.etyp && is_integer_type env b2.etyp) then
    fatal_error l
      s!"invalid operands to binary '{msg}' ({print_typ env b1.etyp} and {print_typ env b2.etyp})"
  let tyres := binary_conversion env b1.etyp b2.etyp
  return (⟨.EBinop op b1 b2 tyres, tyres⟩, env)
termination_by 3 * fuel + 1
decreasing_by all_goals omega

/-- OCaml `elab_binary_arithmetic env msg op a1 a2`: elaboration of
    binary operators over arithmetic types. -/
private def elabBinaryArithmeticFuel (fuel : Nat) (ctx : elab_context)
    (l : loc) (env : Env.t)
    (msg : String) (op : C.binary_operator) (a1 a2 : expression) : ElabM (exp × Env.t) := do
  let nextFuel ← takeRecursionFuel l "expression" fuel
  let (b1, env) ← elabExprFuel nextFuel.val ctx l env a1
  let (b2, env) ← elabExprFuel nextFuel.val ctx l env a2
  if !(is_arith_type env b1.etyp && is_arith_type env b2.etyp) then
    fatal_error l
      s!"invalid operands to binary '{msg}' ({print_typ env b1.etyp} and {print_typ env b2.etyp})"
  let tyres := binary_conversion env b1.etyp b2.etyp
  return (⟨.EBinop op b1 b2 tyres, tyres⟩, env)
termination_by 3 * fuel + 1
decreasing_by all_goals omega

/-- OCaml `elab_shift env msg op a1 a2`: elaboration of shift
    operators. -/
private def elabShiftFuel (fuel : Nat) (ctx : elab_context) (l : loc)
    (env : Env.t) (msg : String)
    (op : C.binary_operator) (a1 a2 : expression) : ElabM (exp × Env.t) := do
  let nextFuel ← takeRecursionFuel l "expression" fuel
  let (b1, env) ← elabExprFuel nextFuel.val ctx l env a1
  let (b2, env) ← elabExprFuel nextFuel.val ctx l env a2
  if !(is_integer_type env b1.etyp && is_integer_type env b2.etyp) then
    fatal_error l
      s!"invalid operands to '{msg}' ({print_typ env b1.etyp} and {print_typ env b2.etyp})"
  let tyres := unary_conversion env b1.etyp
  return (⟨.EBinop op b1 b2 tyres, tyres⟩, env)
termination_by 3 * fuel + 1
decreasing_by all_goals omega

/-- OCaml `elab_comparison env op a1 a2`: elaboration of comparisons. -/
private def elabComparisonFuel (fuel : Nat) (ctx : elab_context) (l : loc)
    (env : Env.t)
    (op : C.binary_operator) (a1 a2 : expression) : ElabM (exp × Env.t) := do
  let nextFuel ← takeRecursionFuel l "expression" fuel
  let (b1, env) ← elabExprFuel nextFuel.val ctx l env a1
  let (b2, env) ← elabExprFuel nextFuel.val ctx l env a2
  let resdesc ←
    match pointer_decay env b1.etyp, pointer_decay env b2.etyp with
    | .TInt _ _, .TInt _ _ | .TInt _ _, .TFloat _ _ | .TInt _ _, .TEnum _ _
    | .TFloat _ _, .TInt _ _ | .TFloat _ _, .TFloat _ _ | .TFloat _ _, .TEnum _ _
    | .TEnum _ _, .TInt _ _ | .TEnum _ _, .TFloat _ _ | .TEnum _ _, .TEnum _ _ =>
        pure (.EBinop op b1 b2 (binary_conversion env b1.etyp b2.etyp) : exp_desc)
    | .TInt _ _, .TPtr ty _ =>
        if is_literal_0 b1 then pure (.EBinop op nullconst b2 (.TPtr ty []))
        else do
          warning l .Unnamed
            s!"comparison between pointer and integer ({print_typ env b1.etyp} and {print_typ env b2.etyp})"
          pure (.EBinop op b1 b2 (.TPtr (.TVoid []) []))
    | .TPtr ty _, .TInt _ _ =>
        if is_literal_0 b2 then pure (.EBinop op b1 nullconst (.TPtr ty []))
        else do
          warning l .Unnamed
            s!"comparison between pointer and integer ({print_typ env b1.etyp} and {print_typ env b2.etyp})"
          pure (.EBinop op b1 b2 (.TPtr (.TVoid []) []))
    | .TPtr ty1 _, .TPtr ty2 _ =>
        if is_void_type env ty1 then pure (.EBinop op b1 b2 (.TPtr ty2 []))
        else if is_void_type env ty2 then pure (.EBinop op b1 b2 (.TPtr ty1 []))
        else do
          if !compatible_types .AttrIgnoreAll env ty1 ty2 then
            warning l .Compare_distinct_pointer_types
              s!"comparison of distinct pointer types ({print_typ env b1.etyp} and {print_typ env b2.etyp})"
          let incomp_ty1 := incomplete_type env ty1
          let incomp_ty2 := incomplete_type env ty2
          if incomp_ty1 != incomp_ty2 then
            warning l .Unnamed "comparison of complete and incomplete pointers"
          pure (.EBinop op b1 b2 (.TPtr ty1 []))
    | .TPtr _ _, .TEnum _ _ | .TEnum _ _, .TPtr _ _ => do
        warning l .Unnamed
          s!"comparison between pointer and integer ({print_typ env b1.etyp} and {print_typ env b2.etyp})"
        pure (.EBinop op b1 b2 (.TPtr (.TVoid []) []))
    | _, _ =>
        fatal_error l
          s!"illegal comparison between types {print_typ env b1.etyp} and {print_typ env b2.etyp}"
  return (⟨resdesc, .TInt .IInt []⟩, env)
termination_by 3 * fuel + 1
decreasing_by all_goals omega

/-- OCaml `elab_logical_operator env msg op a1 a2`: elaboration of `&&`
    and `||`. -/
private def elabLogicalOperatorFuel (fuel : Nat) (ctx : elab_context)
    (l : loc) (env : Env.t)
    (msg : String) (op : C.binary_operator) (a1 a2 : expression) : ElabM (exp × Env.t) := do
  let nextFuel ← takeRecursionFuel l "expression" fuel
  let (b1, env) ← elabExprFuel nextFuel.val ctx l env a1
  let (b2, env) ← elabExprFuel nextFuel.val ctx l env a2
  if !(is_scalar_type env b1.etyp && is_scalar_type env b2.etyp) then
    fatal_error l
      s!"invalid operands to binary '{msg}' ({print_typ env b1.etyp} and {print_typ env b2.etyp})"
  return (⟨.EBinop op b1 b2 (.TInt .IInt []), .TInt .IInt []⟩, env)
termination_by 3 * fuel + 1
decreasing_by all_goals omega

/-- The compound-assignment case of OCaml `elab_expr` (`+=`, `-=`, …):
    elaborate `a1 sop a2`, then check assignability. -/
private def elabAssignOpFuel (fuel : Nat) (ctx : elab_context) (l : loc)
    (env : Env.t)
    (sop : Cparser.binary_operator) (top : C.binary_operator) (a1 a2 : expression) :
    ElabM (exp × Env.t) := do
  let nextFuel ← takeRecursionFuel l "expression" fuel
  match ← elabExprFuel nextFuel.val ctx l env (.BINARY sop a1 a2) with
  | (b, env) =>
      match b.edesc, b.etyp with
      | .EBinop _ b1 b2 _, ty => do
          if (attributes_of_type env b1.etyp).contains .AConst then
            error l "left-hand side of assignment has 'const' type"
          if !is_modifiable_lvalue env b1 then
            error l "expression is not assignable"
          if !valid_assignment env b b1.etyp then
            if valid_cast env ty b1.etyp then
              if int_pointer_conversion env ty b1.etyp then
                warning l .Int_conversion
                  s!"incompatible integer-pointer conversion: assigning to {print_typ env b1.etyp} from {print_typ env ty}"
              else
                warning l .Unnamed
                  s!"incompatible conversion: assigning to {print_typ env b1.etyp} from {print_typ env ty}"
            else
              error l
                s!"assigning to {print_typ env b1.etyp} from incompatible type {print_typ env ty}"
          return (⟨.EBinop top b1 b2 ty, b1.etyp⟩, env)
      -- OCaml: assert false
      | _, _ => fatal_error l "ill-formed compound assignment"
termination_by 3 * fuel + 1
decreasing_by all_goals omega

/-- The `offset_of_member` fold of the `BUILTIN_OFFSETOF` case of OCaml
    `elab_expr`. -/
private def offsetofFoldFuel (fuel : Nat) (ctx : elab_context) (l : loc)
    (acc : Env.t × Int × typ) :
    List initwhat → ElabM (Env.t × Int × typ)
  | [] => return acc
  | mem :: rest => do
      let nextFuel ← takeRecursionFuel l "expression" fuel
      let (env, off_accu, ty) := acc
      let acc' ←
        match mem, unroll env ty with
        | .INFIELD_INIT mem, ty => do
            let flds ←
              match ty with
              | .TStruct id _ => wrap l (Env.find_struct_member env id mem)
              | .TUnion id _ => wrap l (Env.find_union_member env id mem)
              | _ =>
                  fatal_error l
                    s!"request for member '{mem}' in something not a structure or union"
            let flds := flds.reverse
            let (off, ty) ← offset_of_list l 0 env ty flds
            pure (env, off_accu + off, ty)
        | .ATINDEX_INIT e, .TArray sub_ty _ _ => do
            let (e, env) ← elabExprFuel nextFuel.val ctx l env e
            let n ←
              match Ceval.integer_expr env e with
              | none =>
                  fatal_error l
                    "array element designator is not an integer constant expression"
              | some n => pure n
            let size ←
              match sizeof env sub_ty with
              -- We expect only complete types (OCaml: assert false)
              | none => fatal_error l "'offsetof' of incomplete type"
              | some s => pure s
            let off_accu ←
              match cautious_mul n (Int.ofNat size) with
              | none => fatal_error l "'offsetof' overflows"
              | some s => pure (off_accu + s)
            pure (env, off_accu, sub_ty)
        | .ATINDEX_INIT _, _ => fatal_error l "subscripted value is not an array"
      offsetofFoldFuel nextFuel.val ctx l acc' rest
termination_by 3 * fuel + 1
decreasing_by all_goals omega

/-- OCaml `elab_generic_association env assoc` (with its inner
    `elab_gen`): elaboration of `_Generic` association lists. -/
private def elabGenericAssociationFuel (fuel : Nat) (ctx : elab_context)
    (l : loc) (env : Env.t)
    (assoc : List (Option type_name × expression)) :
    ElabM (List (Option typ × exp) × Env.t) := do
  let nextFuel ← takeRecursionFuel l "expression" fuel
  elabGenFuel nextFuel.val ctx l env [] assoc
termination_by 3 * fuel + 1
decreasing_by all_goals omega

/-- The `elab_gen` local function of OCaml `elab_generic_association`. -/
private def elabGenFuel (fuel : Nat) (ctx : elab_context) (l : loc) (env : Env.t)
    (accu : List (Option typ × exp)) :
    List (Option type_name × expression) → ElabM (List (Option typ × exp) × Env.t)
  | [] => return (accu.reverse, env)
  | (none, a) :: rest => do
      let nextFuel ← takeRecursionFuel l "expression" fuel
      if accu.any (fun (oty, _) => oty.isNone) then
        error l "duplicate default generic association"
      let (b, env) ← elabExprFuel nextFuel.val ctx l env a
      elabGenFuel nextFuel.val ctx l env ((none, b) :: accu) rest
  | (some (spec, dcl), a) :: rest => do
      let nextFuel ← takeRecursionFuel l "expression" fuel
      let (ty, env) ← elab_type (elabExprFFuel nextFuel.val) l env spec dcl
      if is_function_type env ty then
        error l s!"function type {print_typ env ty} in generic association"
      else if incomplete_type env ty then
        error l s!"incomplete type {print_typ env ty} in generic association"
      for (oty, _) in accu do
        match oty with
        | none => pure ()
        | some ty' =>
            if compatible_types .AttrCompat env ty ty' then
              error l
                s!"type {print_typ env ty} in generic association compatible with previously specified type {print_typ env ty'}"
      let (b, env) ← elabExprFuel nextFuel.val ctx l env a
      elabGenFuel nextFuel.val ctx l env ((some ty, b) :: accu) rest
termination_by 3 * fuel + 1
decreasing_by all_goals omega

end

/-! Public expression APIs retain their OCaml-port signatures. -/

/-- OCaml `elab_expr ctx loc env a`: elaboration of expressions. -/
def elab_expr (ctx : elab_context) (l : loc) (env : Env.t) (a : expression) :
    ElabM (exp × Env.t) :=
  elabExprFuel (sourceRecursionFuel (sourceSizeExpression a)) ctx l env a

/-- OCaml `!elab_expr_f`, filled in as `elab_expr ctx_constexp`. -/
def elab_expr_f : ExprElab := fun l env a => elab_expr ctx_constexp l env a

/-- OCaml `elab_pre_post_incr_decr env op msg a1`. -/
def elab_pre_post_incr_decr (ctx : elab_context) (l : loc) (env : Env.t)
    (op : C.unary_operator) (msg : String) (a1 : expression) : ElabM (exp × Env.t) :=
  elabPrePostIncrDecrFuel (sourceRecursionFuel (sourceSizeExpression a1))
    ctx l env op msg a1

/-- OCaml `elab_binary_integer env msg op a1 a2`. -/
def elab_binary_integer (ctx : elab_context) (l : loc) (env : Env.t)
    (msg : String) (op : C.binary_operator) (a1 a2 : expression) :
    ElabM (exp × Env.t) :=
  elabBinaryIntegerFuel
    (sourceRecursionFuel (sourceSizeExpression a1 + sourceSizeExpression a2))
    ctx l env msg op a1 a2

/-- OCaml `elab_binary_arithmetic env msg op a1 a2`. -/
def elab_binary_arithmetic (ctx : elab_context) (l : loc) (env : Env.t)
    (msg : String) (op : C.binary_operator) (a1 a2 : expression) :
    ElabM (exp × Env.t) :=
  elabBinaryArithmeticFuel
    (sourceRecursionFuel (sourceSizeExpression a1 + sourceSizeExpression a2))
    ctx l env msg op a1 a2

/-- OCaml `elab_shift env msg op a1 a2`. -/
def elab_shift (ctx : elab_context) (l : loc) (env : Env.t) (msg : String)
    (op : C.binary_operator) (a1 a2 : expression) : ElabM (exp × Env.t) :=
  elabShiftFuel
    (sourceRecursionFuel (sourceSizeExpression a1 + sourceSizeExpression a2))
    ctx l env msg op a1 a2

/-- OCaml `elab_comparison env op a1 a2`. -/
def elab_comparison (ctx : elab_context) (l : loc) (env : Env.t)
    (op : C.binary_operator) (a1 a2 : expression) : ElabM (exp × Env.t) :=
  elabComparisonFuel
    (sourceRecursionFuel (sourceSizeExpression a1 + sourceSizeExpression a2))
    ctx l env op a1 a2

/-- OCaml `elab_logical_operator env msg op a1 a2`. -/
def elab_logical_operator (ctx : elab_context) (l : loc) (env : Env.t)
    (msg : String) (op : C.binary_operator) (a1 a2 : expression) :
    ElabM (exp × Env.t) :=
  elabLogicalOperatorFuel
    (sourceRecursionFuel (sourceSizeExpression a1 + sourceSizeExpression a2))
    ctx l env msg op a1 a2

/-- The compound-assignment case of OCaml `elab_expr`. -/
def elab_assign_op (ctx : elab_context) (l : loc) (env : Env.t)
    (sop : Cparser.binary_operator) (top : C.binary_operator) (a1 a2 : expression) :
    ElabM (exp × Env.t) :=
  elabAssignOpFuel
    (sourceRecursionFuel (1 + sourceSizeExpression a1 + sourceSizeExpression a2))
    ctx l env sop top a1 a2

/-- The `offset_of_member` fold of OCaml's `BUILTIN_OFFSETOF` case. -/
def offsetof_fold (ctx : elab_context) (l : loc) (acc : Env.t × Int × typ)
    (members : List initwhat) : ElabM (Env.t × Int × typ) :=
  offsetofFoldFuel (sourceRecursionFuel (sourceSizeInitWhats members))
    ctx l acc members

/-- OCaml `elab_generic_association env assoc`. -/
def elab_generic_association (ctx : elab_context) (l : loc) (env : Env.t)
    (assoc : List (Option type_name × expression)) :
    ElabM (List (Option typ × exp) × Env.t) :=
  elabGenericAssociationFuel
    (sourceRecursionFuel (sourceSizeGenericAssocs assoc)) ctx l env assoc

/-- The `elab_gen` local function of OCaml `elab_generic_association`. -/
def elab_gen (ctx : elab_context) (l : loc) (env : Env.t)
    (accu : List (Option typ × exp)) (assoc : List (Option type_name × expression)) :
    ElabM (List (Option typ × exp) × Env.t) :=
  elabGenFuel (sourceRecursionFuel (sourceSizeGenericAssocs assoc))
    ctx l env accu assoc

/-- OCaml `elab_opt_expr ctx loc env`. -/
def elab_opt_expr (ctx : elab_context) (l : loc) (env : Env.t) :
    Option expression → ElabM (Option exp × Env.t)
  | none => return (none, env)
  | some a => do
      let (a, env) ← elab_expr ctx l env a
      return (some a, env)

/-- OCaml `elab_for_expr ctx loc env`. -/
def elab_for_expr (ctx : elab_context) (l : loc) (env : Env.t) :
    Option expression → ElabM (stmt × Env.t)
  | none => return (⟨.Sskip, elab_loc l⟩, env)
  | some a => do
      let (a, env) ← elab_expr ctx l env a
      return (⟨.Sdo a, elab_loc l⟩, env)

/-- OCaml `__func__type_and_init s` (section 6.4.2.2).  (The Mathlib
    `linter.style.nameCheck` `set_option` that used to guard this leading-
    underscore name is gone with the Mathlib import; core Lean does not
    register that linter.) -/
def __func__type_and_init (s : String) : typ × init :=
  (.TArray (.TInt .IChar [.AConst]) (some (Int.ofNat (s.length + 1))) [],
   init_char_array_string none s)


/-! ## Elaboration of top-level and local definitions

From here on, OCaml's `!elab_expr_f` is the concrete `elab_expr_f`
defined above, so the sections below call it directly instead of taking
an `ExprElab` parameter. -/

/-- OCaml `enter_typedef loc env sto (s, ty, init)`. -/
def enter_typedef (l : loc) (env : Env.t) (_sto : C.storage)
    (s : String) (ty : typ) (init : init_expression) : ElabM Env.t := do
  let attributeRegistry := (← getThe ElabState).attributeRegistry
  match init with
  | .NO_INIT => pure ()
  | _ => error l "initializer in typedef"
  if has_std_alignas env ty then
    error l s!"alignment specified for typedef '{s}'"
  for a in attributes_of_type_no_expand ty do
    match class_of_attribute_in attributeRegistry a with
    | .Attr_object | .Attr_struct =>
        error l s!"attribute '{name_of_attribute a}' not allowed in 'typedef'"
    | _ => pure ()
  match previous_def Env.lookup_typedef env s with
  | some (s', ty') =>
      if Env.in_current_scope env s' then
        if equal_types env ty ty' then do
          warning l .Celeven_extension
            s!"redefinition of typedef '{s}' is a C11 extension"
          return env
        else do
          error l
            s!"redefinition of typedef '{s}' with different type ({print_typ env ty} vs {print_typ env ty'})"
          return env
      else enter_typedef_fresh l env s ty
  | _ => enter_typedef_fresh l env s ty
where
  /-- The `| _ ->` branch of the OCaml match (also reached when the
      previous typedef is not in the current scope). -/
  enter_typedef_fresh (l : loc) (env : Env.t) (s : String) (ty : typ) : ElabM Env.t := do
    if redef Env.lookup_ident env s then
      error l s!"redefinition of '{s}' as different kind of symbol"
    let (id, env') ← Env.enter_typedef env s ty
    check_reduced_alignment l env' ty
    emit_elab env l (.Gtypedef id ty)
    return env'

/-- OCaml `enter_decdef local nonstatic_inline loc sto (decls, env)
    (s, ty, init)`. -/
def enter_decdef (loc_al : Bool) (nonstatic_inline : Bool) (l : loc) (sto : C.storage)
    (decls : List decl) (env : Env.t) (s : String) (ty : typ) (init : init_expression) :
    ElabM (List decl × Env.t) := do
  let isfun := is_function_type env ty
  let has_init := match init with | .NO_INIT => false | _ => true
  if sto == .Storage_register && has_std_alignas env ty then
    error l s!"alignment specified for 'register' object '{s}'"
  if sto == .Storage_extern && has_init then
    error l "'extern' declaration variable has an initializer"
  if loc_al && isfun then
    match sto with
    | .Storage_static =>
        error l "function declared in block scope cannot have 'static' storage class"
    | .Storage_auto | .Storage_register =>
        error l s!"illegal storage class {name_of_storage_class sto} on function"
    | _ => pure ()
  if is_qualified_array ty then
    error l "type qualifier used in array declarator outside of function prototype"
  -- Local variable declarations with default storage are treated as
  -- 'auto'.  Local function declarations with default storage remain
  -- with default storage.
  let sto1 := if loc_al && sto == .Storage_default && !isfun then .Storage_auto else sto
  -- Enter ident in environment with declared type, because the
  -- initializer can refer to the ident
  let (id, sto', env1, ty, linkage) ← enter_or_refine_ident loc_al l env s sto1 ty
  if has_init && !loc_al then
    add_global_define l s
  -- Check if the type is void or incomplete and the declaration is initialized
  if !isfun then
    let incomplete_init := !is_array_type env1 ty && incomplete_type env1 ty && has_init
    if is_void_type env1 ty || incomplete_init then
      fatal_error l s!"variable '{s}' has incomplete type {print_typ env ty}"
  -- Process the initializer
  let (ty', init', env2) ← elab_initializer elab_expr_f l env1 s ty init
  -- Update environment with refined type
  let env3 := Env.add_ident env2 id sto' ty'
  -- Check for incomplete type
  if !isfun && incomplete_type env ty' then
    if !loc_al && sto' == .Storage_static then
      warning l .Tentative_incomplete_static
        "tentative static definition with incomplete type"
    else if loc_al && sto' != .Storage_extern then
      error l s!"variable '{s}' has incomplete type {print_typ env ty'}"
  -- Check if alignment is reduced
  check_reduced_alignment l env ty'
  -- Check for static variables in non-static inline functions
  if loc_al && nonstatic_inline && sto' == .Storage_static
      && !(attributes_of_type env ty').contains .AConst then
    warning l .Static_in_inline
      s!"non-constant static local variable '{s}' in inline function may be different in different files"
  if loc_al && !isfun && sto' != .Storage_extern && sto' != .Storage_static then
    -- Local definition
    return ((⟨sto', id, ty', init'⟩ : decl) :: decls, env3)
  else do
    -- Global definition
    emit_elab env3 l (.Gdecl ⟨sto', id, ty', init'⟩) (linkage := linkage)
    -- Make sure the initializer is constant.
    match init' with
    | some i =>
        if !Ceval.is_constant_init env3 i then
          error l "initializer is not a compile-time constant"
    | _ => pure ()
    return (decls, env3)

/-! ### Processing of K&R-style function definitions

Synopsis:
```
    T f(X1, ..., Xn)
        T1 Y1; ...; Tm Ym;
    { ... }
```
`params` is the list `[X1; …; Xn]`, `defs` is the list of declarations
`[T1 Y1; … Tm Ym]`.  We need to match the names `Xi` with the `Yj` so as
to find the types `Ti'` of the `Xi` and produce a typed argument list in
prototyped style.  Owing to default argument promotion, the types `Ti'`
and `Tj` may not match, in which case we need to declare a local variable
with the correct type.  Consider `float f(x) float x; { return x; }`:
since float arguments are promoted by default to double, this must be
converted to `float f(double x) { float x1 = x; return x1; }`. -/

/-- The `extract_name` local function of OCaml
    `elab_KR_function_parameters`. -/
def kr_extract_name (params : List String) : init_name → ElabM name
  | .Init_name nm@(.Name s _ _ l') ie => do
      if !params.contains s then
        error l' s!"declaration of '{s}' which is not a function parameter"
      match ie with
      | .NO_INIT => pure ()
      | _ => error l' s!"illegal initialization of parameter '{s}'"
      return nm

/-- The `elab_param_def` local function of OCaml
    `elab_KR_function_parameters`. -/
def kr_elab_param_def (params : List String) (env : Env.t) :
    definition → ElabM (List (String × typ) × Env.t)
  | .DECDEF (spec', name_init_list) l' => do
      let name_list ← name_init_list.mapM (kr_extract_name params)
      if name_list.isEmpty then
        error l' "declaration does not declare a parameter"
      let (paramsenv, sto) ← elab_name_group elab_expr_f l' env spec' name_list
      if sto != .Storage_default && sto != .Storage_register then
        -- NB: 'auto' not allowed
        error l' s!"invalid storage class {name_of_storage_class sto} for function parameter"
      return paramsenv
  -- Should never be produced by the parser
  | d => fatal_error (get_definitionloc d)
           "illegal declaration of function parameter"

/-- The `type_of_param` local function of OCaml
    `elab_KR_function_parameters`. -/
def kr_type_of_param (l : loc) (kr_params_defs : List (String × typ)) (param : String) :
    ElabM typ := do
  match kr_params_defs.filter (fun (p, _) => p == param) with
  | [] => do
      -- Parameter is not declared, defaults to "int" in ISO C90, is an
      -- error in ISO C99.  Just emit a warning.
      warning l .Implicit_int s!"type of '{param}' defaults to 'int'"
      return .TInt .IInt []
  | (_, ty) :: rem => do
      if !rem.isEmpty then
        error l s!"redefinition of parameter '{param}'"
      return ty

/-- The `match_params` local function of OCaml
    `elab_KR_function_parameters`. -/
def kr_match_params (l : loc) (env : Env.t) (kr_params_defs : List (String × typ))
    (params' : List (ident × typ)) (extra_decls : List decl) :
    List String → ElabM (List (ident × typ) × List decl)
  | [] => return (params'.reverse, extra_decls.reverse)
  | p :: ps => do
      let ty ← kr_type_of_param l kr_params_defs p
      let ty_var := argument_conversion env ty
      let ty_param := default_argument_conversion env ty
      if compatible_types .AttrIgnoreTop env ty_var ty_param then do
        -- No need for an extra conversion
        let id ← Env.fresh_ident p
        kr_match_params l env kr_params_defs ((id, ty_var) :: params') extra_decls ps
      else do
        -- Local variable of type `ty_var` is to be initialized from the
        -- parameter of type `ty_param`
        let id_param ← Env.fresh_ident p
        let id_var ← Env.fresh_ident p
        let i : init := .Init_single ⟨.EVar id_param, ty_param⟩
        kr_match_params l env kr_params_defs ((id_param, ty_param) :: params')
          ((⟨.Storage_default, id_var, ty_var, some i⟩ : decl) :: extra_decls) ps

/-- OCaml `elab_KR_function_parameters env params defs loc`. -/
def elab_KR_function_parameters (env : Env.t) (params : List String)
    (defs : List definition) (l : loc) :
    ElabM (List (ident × typ) × List decl × Env.t) := do
  -- Check that the parameters have unique names
  for id in params do
    if (params.filter (· == id)).length > 1 then
      fatal_error l s!"redefinition of parameter '{id}'"
  -- Extract names and types from the declarations
  let (paramsl, paramsenv) ← mmap (kr_elab_param_def params) env defs
  let kr_params_defs := paramsl.flatten
  -- Match parameters against declarations
  let (a, b) ← kr_match_params l env kr_params_defs [] [] params
  return (a, b, paramsenv)

/-- OCaml `inherit_vararg env s sto ty`: look for the varargs flag in
    previous definitions of a function. -/
def inherit_vararg (env : Env.t) (s : String) (sto : C.storage) (ty : typ) : Bool :=
  match previous_def Env.lookup_ident env s with
  | some (id, .II_ident _ old_ty) =>
      if sto == .Storage_extern || Env.in_current_scope env id then
        match old_ty, ty with
        | .TFun _ _ true _, .TFun _ _ _ _ => true
        | _, _ => false
      else false
  | _ => false

/-! ## Extended asm, contexts, `check_switch_cases` -/

/-- OCaml `elab_asm_operand ctx loc env (ASMOPERAND(label, wide, chars, e))`. -/
def elab_asm_operand (ctx : elab_context) (l : loc) (env : Env.t) :
    Cparser.asm_operand → ElabM (C.asm_operand × Env.t)
  | .ASMOPERAND label wide chars e => do
      let s ← elab_simple_string l wide chars
      let (e', env) ← elab_expr ctx l env e
      return ((label, s, e'), env)

/-- The `do_stmt` local function of OCaml `stmt_labels`. -/
def stmt_labels_do (lbls : Std.TreeSet String compare) :
    statement → ElabM (Std.TreeSet String compare)
  | .BLOCK b _ => b.foldlM stmt_labels_do lbls
  | .If _ s1 (some s2) _ => do stmt_labels_do (← stmt_labels_do lbls s1) s2
  | .If _ s1 none _ => stmt_labels_do lbls s1
  | .WHILE _ s1 _ => stmt_labels_do lbls s1
  | .DOWHILE _ s1 _ => stmt_labels_do lbls s1
  | .FOR _ _ _ s1 _ => stmt_labels_do lbls s1
  | .SWITCH _ s1 _ => stmt_labels_do lbls s1
  | .CASE _ s1 _ => stmt_labels_do lbls s1
  | .DEFAULT s1 _ => stmt_labels_do lbls s1
  | .LABEL lbl s1 l => do
      if lbls.contains lbl then
        error l s!"redefinition of label '{lbl}'\n"
      stmt_labels_do (lbls.insert lbl) s1
  | _ => return lbls

/-- OCaml `stmt_labels stmt`: all labels defined in a statement. -/
def stmt_labels (s : statement) : ElabM (Std.TreeSet String compare) :=
  stmt_labels_do {} s

/-- OCaml `ctx_loop ctx`. -/
def ctx_loop (ctx : elab_context) : elab_context :=
  { ctx with ctx_break := true, ctx_continue := true }

/-- OCaml `ctx_switch ctx ty`. -/
def ctx_switch (ctx : elab_context) (ty : typ) : elab_context :=
  { ctx with ctx_break := true, ctx_in_switch := some ty }

/-- Total worker for the `check` local function of OCaml
    `check_switch_cases`; `cases` and `default` are the two OCaml `ref`s,
    threaded. -/
private def checkSwitchCasesGoFuel : Nat →
    (Std.TreeSet Int compare × Bool) → stmt →
    ElabM (Std.TreeSet Int compare × Bool)
  | 0, _, s => Diagnostics.fatal_error s.sloc
      "switch-case traversal exceeded its source-derived bound"
  | fuel + 1, acc, s => do
      match s.sdesc with
      | .Sskip | .Sdo _ | .Sbreak | .Scontinue | .Sgoto _ | .Sreturn _
      | .Sdecl _ | .Sasm _ _ _ _ _ => return acc
      -- already checked during elaboration of this switch
      | .Sswitch _ _ => return acc
      | .Sseq s1 s2 =>
          checkSwitchCasesGoFuel fuel (← checkSwitchCasesGoFuel fuel acc s1) s2
      | .Sif _ s1 s2 =>
          checkSwitchCasesGoFuel fuel (← checkSwitchCasesGoFuel fuel acc s1) s2
      | .Swhile _ s1 => checkSwitchCasesGoFuel fuel acc s1
      | .Sdowhile s1 _ => checkSwitchCasesGoFuel fuel acc s1
      | .Sfor s1 _ s2 s3 =>
          checkSwitchCasesGoFuel fuel
            (← checkSwitchCasesGoFuel fuel (← checkSwitchCasesGoFuel fuel acc s1) s2) s3
      | .Sblock sl => sl.foldlM (checkSwitchCasesGoFuel fuel) acc
      | .Slabeled lbl s1 => do
          let (cases, dflt) := acc
          let acc ←
            match lbl with
            | .Slabel _ => pure (cases, dflt)
            | .Scase _ n =>
                if cases.contains n then do
                  Diagnostics.error s.sloc s!"duplicate case value '{n}'"
                  pure (cases, dflt)
                else pure (cases.insert n, dflt)
            | .Sdefault =>
                if dflt then do
                  Diagnostics.error s.sloc "multiple default labels in one switch"
                  pure (cases, dflt)
                else pure (cases, true)
          checkSwitchCasesGoFuel fuel acc s1
termination_by fuel => fuel

/-- The `check` local function of OCaml `check_switch_cases`; `cases` and
    `default` are threaded explicitly. -/
def check_switch_cases_go (acc : Std.TreeSet Int compare × Bool) (s : stmt) :
    ElabM (Std.TreeSet Int compare × Bool) :=
  checkSwitchCasesGoFuel (sourceRecursionFuel (representedSourceSize s)) acc s

/-- OCaml `check_switch_cases switch_body`: check the uniqueness of
    `case` and `default` in a `switch`. -/
def check_switch_cases (switch_body : stmt) : ElabM Unit := do
  let _ ← check_switch_cases_go ({}, false) switch_body


/-! ## Function definitions, definitions, statements

OCaml has three separate `let rec` groups here (`elab_fundef` …,
`elab_stmt` …, `elab_funbody`) tied together by the `elab_funbody_f`
forward reference.  In Lean the reference is resolved by putting them all
in one `mutual` block. -/

/-- The `add_param` local function of OCaml `elab_fundef`: additional
    checks on function parameters.  They should have a complete type and
    an identifier; in both cases a fatal error is raised in order to
    avoid problems at later places. -/
def add_param (l : loc) (env : Env.t) (p : ident × typ) : ElabM Env.t := do
  let (id, ty) := p
  if id.name == "" then
    fatal_error l "parameter name omitted"
  if incomplete_type env ty then
    fatal_error l s!"parameter '{id.name}' has incomplete type {print_typ env ty}"
  return Env.add_ident env id .Storage_default ty

/-- The `Cflow.Config` standing for OCaml's `Cflow.function_returns env`. -/
def cflow_config (env : Env.t) : Cflow.Config :=
  { integerExpr := fun e => Ceval.integer_expr env e
    unrollType := fun t => some (unroll env t) }

mutual

/-- OCaml `elab_fundef genv spec name defs body loc`.

    We maintain two environments:
    - `genv` is the "global", file-scope environment.  It is enriched
      with the declaration of the function, and also with structs and
      unions defined as part of its return type.
    - `lenv` is the "local" environment used to elaborate the function
      body.  It contains everything that `genv` contains, including a
      declaration for the function, so as to support recursive calls.  In
      addition, it contains declarations for function parameters and
      structs and unions defined in the parameter list. -/
private def elabFundefFuel (fuel : Nat) (genv : Env.t) (spec : List spec_elem) (nm : name)
    (defs : List definition) (body : statement) (l : loc) : ElabM Env.t := do
  let nextFuel ← takeRecursionFuel l "function/statement elaboration" fuel
  let (fun_id, sto, inline, noret, ty, kr_params, genv, lenv) ←
    elab_fundef_name elab_expr_f genv spec nm
  if Env.is_builtin (← getThe ElabState).initial fun_id.name then
    error l s!"definition of builtin function '{fun_id.name}'"
  let s := fun_id.name
  if sto == .Storage_auto || sto == .Storage_register then
    fatal_error l s!"invalid storage class {name_of_storage_class sto} on function"
  match kr_params, defs with
  | none, d :: _ =>
      error (get_definitionloc d)
        "old-style parameter declarations in prototyped function definition"
  | _, _ => pure ()
  -- Process the parameters and the K&R declarations, if any, to obtain
  -- `ty` (the full, prototyped type of the function), `extra_decls`
  -- (extra declarations to be inserted at the beginning of the function)
  -- and `lenv` (a first cut at the local environment, containing in
  -- particular the structs and unions defined in the parameter list).
  let (ty, extra_decls, lenv) ←
    match ty, kr_params with
    | .TFun _ (some _) _ _, none => pure (ty, ([] : List decl), lenv)
    | .TFun ty_ret none false attr, none => do
        let ty' : typ := .TFun ty_ret (some []) (inherit_vararg genv s sto ty) attr
        warning l .CompCert_conformance
          s!"function definition without a prototype, converting to prototype form. New type is '{Cprint.simple_decl {} (fun_id, ty')}'"
        pure (ty', [], lenv)
    | .TFun ty_ret none false attr, some params => do
        let (params', extra_decls, lenv) ←
          elab_KR_function_parameters lenv params defs l
        let ty' : typ := .TFun ty_ret (some params') (inherit_vararg genv s sto ty) attr
        warning l .CompCert_conformance
          s!"function definition without a prototype, converting to prototype form. New type is '{Cprint.simple_decl {} (fun_id, ty')}'"
        pure (ty', extra_decls, lenv)
    | _, _ => fatal_error l "wrong type for function definition"
  -- Add the noreturn to the function type since for calls we only check
  -- for noreturn attributes in the type of the function call.
  let ty ← if noret then addAttributesType [.Attr "noreturn" []] ty else pure ty
  -- Extract infos from the type of the function.
  let (ty_ret, params, vararg) ←
    match ty with
    | .TFun ty_ret (some params) vararg _ => pure (ty_ret, params, vararg)
    | _ => fatal_error l "wrong type for function definition"  -- OCaml: assert false
  -- Checks on the return type must be done in the global environment.
  if has_std_alignas genv ty then
    error l s!"alignment specified for function '{s}'"
  if incomplete_type genv ty_ret && !is_void_type genv ty_ret then
    fatal_error l
      s!"incomplete result type {print_typ genv ty_ret} in function definition"
  -- Enter function in the global environment
  let (fun_id, sto1, genv, new_ty, _) ← enter_or_refine_function l genv fun_id sto ty
  add_global_define l s
  -- Also enter it in the local environment, for recursive references
  let lenv := Env.add_ident lenv fun_id sto new_ty
  -- Take into account attributes from previous declarations of the function
  let attr := attributes_of_type genv new_ty
  -- Enter parameters and extra declarations in the local environment.
  -- For K&R functions this hasn't been done yet.  For prototyped
  -- functions this has been done by `elab_fundef_name` already, but some
  -- parameter may have been shadowed by the function name, while it
  -- should be the other way around, e.g. `int f(int f) { return f+1; }`.
  let lenv ← params.foldlM (add_param l) lenv
  let lenv := extra_decls.foldl (fun e d => Env.add_ident e d.id d.sto d.ty) lenv
  -- Define `__func__` and enter it in the local environment
  let (func_ty, func_init) := __func__type_and_init s
  let (func_id, _, lenv, func_ty, _) ←
    enter_or_refine_ident true l lenv "__func__" .Storage_static func_ty
  emit_elab lenv l (.Gdecl ⟨.Storage_static, func_id, func_ty, some func_init⟩)
    (debuginfo := false)
  -- Elaborate function body
  let body1 ← elabFunbodyFuel nextFuel.val ty_ret vararg
    (inline && sto != .Storage_static) lenv body
  -- Analyse it for returns
  let (can_return, can_fallthrough) := Cflow.function_returns (cflow_config lenv) body1
  -- Special treatment of the "main" function.
  let body2 ←
    if s == "main" then do
      if inline then
        error l "'main' is not allowed to be declared inline"
      if noret then
        warning l .Unnamed "'main' is not allowed to be declared _Noreturn"
      match unroll genv ty_ret with
      | .TInt .IInt [] =>
          -- Add implicit `return 0;` at end of function body.  If we
          -- trusted the return analysis, we would do this only if this
          -- control point is reachable, i.e. if `can_fallthrough` is true.
          pure (sseq no_loc body1 ⟨.Sreturn (some (intconst 0 .IInt)), no_loc⟩)
      | _ => do
          warning l .Main_return_type "return type of 'main' should be 'int'"
          pure body1
    else do
      -- For non-"main" functions, warn if the body can fall through and
      -- the return type is not "void".
      if can_fallthrough && !is_void_type genv ty_ret then
        warning l .Return_type "control reaches end of non-void function"
      pure body1
  -- Add the extra declarations if any
  let body3 :=
    if extra_decls.isEmpty then body2
    else
      let mkdecl (d : decl) : stmt := ⟨.Sdecl d, no_loc⟩
      ⟨.Sblock (extra_decls.map mkdecl ++ [body2]), no_loc⟩
  -- Handling of `_Noreturn` and of `attribute("noreturn")`
  if noret then
    warning l .Celeven_extension "_Noreturn functions are a C11 extension"
  if (noret || !(find_custom_attributes ["noreturn", "__noreturn__"] attr).isEmpty)
      && can_return then
    warning l .Invalid_noreturn
      s!"function '{s}' declared 'noreturn' should not return"
  -- Build and emit function definition
  let fn : fundef :=
    { fd_storage := sto1
      fd_inline := inline
      fd_name := fun_id
      fd_attrib := if noret then add_attributes [.Attr "noreturn" []] attr else attr
      fd_ret := ty_ret
      fd_params := params
      fd_vararg := vararg
      fd_locals := []
      fd_body := body3 }
  emit_elab genv l (.Gfundef fn) (linkage := true)
  return genv
termination_by fuel
decreasing_by all_goals exact nextFuel.property

/-- The `elab_one_name` local function of OCaml `elab_decdef`. -/
def elab_decdef_one (for_loop : Bool) (loc_al : Bool) (nonstatic_inline : Bool)
    (sto : C.storage) (inl noret tydef : Bool) (bty : typ)
    (acc : List decl × Env.t) : init_name → ElabM (List decl × Env.t)
  | .Init_name (.Name id decl attr l) init => do
      let (decls, env) := acc
      let ((ty, _), env1) ← elab_type_declarator elab_expr_f false false l env bty decl
      let a ← elab_attributes elab_expr_f env attr
      let has_fun_typ := is_function_type env ty
      if for_loop && (has_fun_typ || sto == .Storage_extern || sto == .Storage_static
                      || tydef) then
        error l "declaration of non-local variable in 'for' loop"
      if has_fun_typ then do
        if noret then
          warning l .Celeven_extension "_Noreturn functions are a C11 extension"
      else do
        if inl then error l "'inline' can only appear on functions"
        if noret then error l "'_Noreturn' can only appear on functions"
      let a' := if noret then add_attributes [.Attr "noreturn" []] a else a
      if has_std_alignas env ty && has_fun_typ then
        error l s!"alignment specified for function '{id}'"
      let ty' ← addAttributesType a' ty
      if tydef then
        return (decls, ← enter_typedef l env1 sto id ty' init)
      else
        enter_decdef loc_al nonstatic_inline l sto decls env1 id ty' init

/-- OCaml `elab_decdef for_loop local nonstatic_inline env (spec,
    namelist) loc`. -/
def elab_decdef (for_loop : Bool) (loc_al : Bool) (nonstatic_inline : Bool)
    (env : Env.t) (spec : List spec_elem) (namelist : List init_name) (l : loc) :
    ElabM (List decl × Env.t) := do
  let (sto, inl, noret, tydef, bty, env') ←
    elab_specifier elab_expr_f namelist.isEmpty l env spec
  -- Sanity checks on storage class
  if tydef then do
    if sto != .Storage_default then
      error l "non-default storage class on 'typedef' definition"
    if namelist.isEmpty then
      warning l .Missing_declarations "typedef requires a name"
  else do
    if (sto == .Storage_auto || sto == .Storage_register) && !loc_al then
      fatal_error l
        s!"illegal storage class {name_of_storage_class sto} on file-scoped variable"
    if sto != .Storage_default && namelist.isEmpty then
      warning l .Missing_declarations "declaration does not declare anything"
  let (decls, env') ←
    namelist.foldlM (elab_decdef_one for_loop loc_al nonstatic_inline sto inl noret tydef bty)
      ([], env')
  return (decls.reverse, env')

/-- OCaml `elab_definition for_loop local nonstatic_inline env def`. -/
private def elabDefinitionFuel (fuel : Nat) (for_loop : Bool) (loc_al : Bool)
    (nonstatic_inline : Bool)
    (env : Env.t) : definition → ElabM (List decl × Env.t)
  -- `int f(int x) { … }` / `int f(x, y) double y; { … }`
  | .FUNDEF spec nm defs body l => do
      let nextFuel ← takeRecursionFuel l "function/statement elaboration" fuel
      -- This should actually never be triggered, caught by the pre-parser
      if loc_al then error l "function definition is not allowed here"
      let env1 ← elabFundefFuel nextFuel.val env spec nm defs body l
      return ([], env1)
  -- `int x = 12, y[10], *z`
  | .DECDEF (spec, namelist) l =>
      elab_decdef for_loop loc_al nonstatic_inline env spec namelist l
  -- pragma
  | .PRAGMA s l => do
      if loc_al then
        warning l .Unnamed "pragmas are ignored inside functions"
      else
        emit_elab env l (.Gpragma s)
      return ([], env)
  -- static assertion
  | .STATIC_ASSERT e loc_exp msg loc_msg l => do
      elab_static_assert elab_expr_f env e loc_exp msg loc_msg l
      return ([], env)
termination_by fuel
decreasing_by all_goals exact nextFuel.property

/-- OCaml `elab_stmt env ctx s`: elaboration of statements, C99
    section 6.8. -/
private def elabStmtFuel (fuel : Nat) (env : Env.t) (ctx : elab_context) :
    statement → ElabM (stmt × Env.t)

  -- 6.8.3 Expression statements
  | .COMPUTATION a l => do
      let (a, env) ← elab_expr ctx l env a
      return (⟨.Sdo a, elab_loc l⟩, env)

  -- 6.8.1 Labeled statements
  | .LABEL lbl s1 l => do
      let nextFuel ← takeRecursionFuel l "function/statement elaboration" fuel
      let (s1, env) ← elabStmtFuel nextFuel.val env ctx s1
      return (⟨.Slabeled (.Slabel lbl) s1, elab_loc l⟩, env)
  | .CASE a s1 l => do
      let nextFuel ← takeRecursionFuel l "function/statement elaboration" fuel
      let (a', env) ← elab_expr ctx l env a
      let a' :=
        match ctx.ctx_in_switch with
        | some ty@(.TInt _ _) => ecast ty a'
        | _ => a'
      match ctx.ctx_in_switch with
      | none => error l "'case' statement not in switch statement"
      | _ => pure ()
      let n ←
        match Ceval.integer_expr env a' with
        | none => do
            error l "expression of 'case' label is not an integer constant expression"
            pure 0
        | some n => pure n
      let (s1, env) ← elabStmtFuel nextFuel.val env ctx s1
      return (⟨.Slabeled (.Scase a' n) s1, elab_loc l⟩, env)
  | .DEFAULT s1 l => do
      let nextFuel ← takeRecursionFuel l "function/statement elaboration" fuel
      if ctx.ctx_in_switch.isNone then
        error l "'case' statement not in switch statement"
      let (s1, env) ← elabStmtFuel nextFuel.val env ctx s1
      return (⟨.Slabeled .Sdefault s1, elab_loc l⟩, env)

  -- 6.8.2 Compound statements
  | .BLOCK b l => do
      let nextFuel ← takeRecursionFuel l "function/statement elaboration" fuel
      elabBlockFuel nextFuel.val l env ctx b

  -- 6.8.4 Conditional statements
  | .If a s1 s2 l => do
      let nextFuel ← takeRecursionFuel l "function/statement elaboration" fuel
      let (a', env') ← elab_expr ctx l (← Env.new_scope env) a
      if !is_scalar_type env' a'.etyp then
        error l
          s!"controlling expression of 'if' does not have scalar type ({print_typ env' a'.etyp} invalid)"
      let s1' ← elabStmtNewScopeFuel nextFuel.val env' ctx s1
      let s2' ←
        match s2 with
        | none => pure sskip
        | some s2 => elabStmtNewScopeFuel nextFuel.val env' ctx s2
      return (⟨.Sif a' s1' s2', elab_loc l⟩, env)

  -- 6.8.5 Iterative statements
  | .WHILE a s1 l => do
      let nextFuel ← takeRecursionFuel l "function/statement elaboration" fuel
      let (a', env') ← elab_expr ctx l (← Env.new_scope env) a
      if !is_scalar_type env' a'.etyp then
        error l
          s!"controlling expression of 'while' does not have scalar type ({print_typ env' a'.etyp} invalid)"
      let s1' ← elabStmtNewScopeFuel nextFuel.val env' (ctx_loop ctx) s1
      return (⟨.Swhile a' s1', elab_loc l⟩, env)
  | .DOWHILE a s1 l => do
      let nextFuel ← takeRecursionFuel l "function/statement elaboration" fuel
      let s1' ← elabStmtNewScopeFuel nextFuel.val env (ctx_loop ctx) s1
      let (a', env') ← elab_expr ctx l (← Env.new_scope env) a
      if !is_scalar_type env' a'.etyp then
        error l
          s!"controlling expression of 'while' does not have scalar type ({print_typ env' a'.etyp} invalid)"
      return (⟨.Sdowhile s1' a', elab_loc l⟩, env)
  | .FOR fc a2 a3 s1 l => do
      let nextFuel ← takeRecursionFuel l "function/statement elaboration" fuel
      let env' ← Env.new_scope env
      let (a1', env_decls, decls') ←
        match fc with
        | some (.FC_EXP a1) => do
            let (a1, env) ← elab_for_expr ctx l env' (some a1)
            pure (a1, env, (none : Option (List stmt)))
        | none => do
            let (a1, env) ← elab_for_expr ctx l env' none
            pure (a1, env, none)
        | some (.FC_DECL d) => do
            let (dcl, env') ← elabDefinitionFuel nextFuel.val true true
              ctx.ctx_nonstatic_inline env' d
            let dloc := elab_loc (get_definitionloc d)
            pure (sskip, env', some (dcl.map fun d => (⟨.Sdecl d, dloc⟩ : stmt)))
      let (a2', env_test) ←
        match a2 with
        | none => pure (intconst 1 .IInt, env_decls)
        | some a2 => elab_expr ctx l env_decls a2
      if !is_scalar_type env_test a2'.etyp then
        error l
          s!"controlling expression of 'for' does not have scalar type ({print_typ env a2'.etyp} invalid)"
      let (a3', env_for) ← elab_for_expr ctx l env_test a3
      let s1' ← elabStmtNewScopeFuel nextFuel.val env_for (ctx_loop ctx) s1
      let sfor : stmt := ⟨.Sfor a1' a2' a3' s1', elab_loc l⟩
      match decls' with
      | none => return (sfor, env)
      | some sl => return (⟨.Sblock (sl ++ [sfor]), elab_loc l⟩, env)

  -- 6.8.4 Switch statement
  | .SWITCH a s1 l => do
      let nextFuel ← takeRecursionFuel l "function/statement elaboration" fuel
      let (a', env') ← elab_expr ctx l (← Env.new_scope env) a
      if !is_integer_type env' a'.etyp then
        error l
          s!"controlling expression of 'switch' does not have integer type ({print_typ env' a'.etyp} invalid)"
      let s1' ← elabStmtNewScopeFuel nextFuel.val env'
        (ctx_switch ctx (unary_conversion env a'.etyp)) s1
      check_switch_cases s1'
      return (⟨.Sswitch a' s1', elab_loc l⟩, env)

  -- 6.8.6 Break and continue statements
  | .BREAK l => do
      if !ctx.ctx_break then
        error l "'break' statement not in loop or switch statement"
      return (⟨.Sbreak, elab_loc l⟩, env)
  | .CONTINUE l => do
      if !ctx.ctx_continue then
        error l "'continue' statement not in loop statement"
      return (⟨.Scontinue, elab_loc l⟩, env)

  -- 6.8.6 Return statements
  | .RETURN a l => do
      let (a', env) ← elab_opt_expr ctx l env a
      match unroll env ctx.ctx_return_typ, a' with
      | .TVoid _, none => pure ()
      | .TVoid _, some _ =>
          error l "'return' with a value in a function returning void"
      | _, none =>
          warning l .Return_type
            "'return' with no value, in a function returning non-void"
      | _, some b =>
          if !valid_assignment env b ctx.ctx_return_typ then
            if valid_cast env b.etyp ctx.ctx_return_typ then
              if int_pointer_conversion env b.etyp ctx.ctx_return_typ then
                warning l .Int_conversion
                  s!"incompatible integer-pointer conversion: returning {print_typ env b.etyp} from a function with result type {print_typ env ctx.ctx_return_typ}"
              else
                warning l .Unnamed
                  s!"incompatible conversion: returning {print_typ env b.etyp} from a function with result type {print_typ env ctx.ctx_return_typ}"
            else
              error l
                s!"returning {print_typ env b.etyp} from a function with incompatible result type {print_typ env ctx.ctx_return_typ}"
      return (⟨.Sreturn a', elab_loc l⟩, env)

  -- 6.8.6 Goto statements
  | .GOTO lbl l => do
      if !ctx.ctx_labels.contains lbl then
        error l s!"use of undeclared label '{lbl}'"
      return (⟨.Sgoto lbl, elab_loc l⟩, env)

  -- 6.8.3 Null statements
  | .NOP l => return (⟨.Sskip, elab_loc l⟩, env)

  -- Traditional extensions
  | .ASM cv_specs wide chars outputs inputs flags l => do
      let a ← elab_cvspecs elab_expr_f env cv_specs
      let s ← elab_simple_string l wide chars
      let (outputs, env) ← mmap (fun e o => elab_asm_operand ctx l e o) env outputs
      for (_lbl, _cst, e) in outputs do
        if !is_modifiable_lvalue env e then
          error l "asm output is not a modifiable l-value"
      let (inputs, env) ← mmap (fun e o => elab_asm_operand ctx l e o) env inputs
      let flags ← flags.mapM fun (w, c) => elab_simple_string l w c
      return (⟨.Sasm a s outputs inputs flags, elab_loc l⟩, env)

  -- Unsupported
  | .DEFINITION d => do
      error (get_definitionloc d) "ill-placed definition"
      return (sskip, env)
termination_by fuel
decreasing_by all_goals exact nextFuel.property

/-- OCaml `elab_stmt_new_scope env ctx s`: elaborate a statement as a
    block whose scope is a strict subset of the scope of its enclosing
    block. -/
private def elabStmtNewScopeFuel (fuel : Nat) (env : Env.t)
    (ctx : elab_context) (s : statement) :
    ElabM stmt := do
  let nextFuel ← takeRecursionFuel (get_statementloc s)
    "function/statement elaboration" fuel
  return (← elabStmtFuel nextFuel.val (← Env.new_scope env) ctx s).1
termination_by fuel
decreasing_by all_goals exact nextFuel.property

/-- OCaml `elab_block loc env ctx b`. -/
private def elabBlockFuel (fuel : Nat) (l : loc) (env : Env.t) (ctx : elab_context)
    (b : List statement) : ElabM (stmt × Env.t) := do
  let nextFuel ← takeRecursionFuel l "function/statement elaboration" fuel
  let (b', _) ← elabBlockBodyFuel nextFuel.val (← Env.new_scope env) ctx b
  return (⟨.Sblock b', elab_loc l⟩, env)
termination_by fuel
decreasing_by all_goals exact nextFuel.property

/-- OCaml `elab_block_body env ctx sl`. -/
private def elabBlockBodyFuel (fuel : Nat) (env : Env.t) (ctx : elab_context) :
    List statement → ElabM (List stmt × Env.t)
  | [] => return ([], env)
  | .DEFINITION d :: sl1 => do
      let sourceLoc := get_definitionloc d
      let nextFuel ← takeRecursionFuel sourceLoc "function/statement elaboration" fuel
      let (dcl, env') ← elabDefinitionFuel nextFuel.val false true
        ctx.ctx_nonstatic_inline env d
      let dloc := elab_loc sourceLoc
      for declaration in dcl do
        insertLocalDebugDeclaration declaration dloc
      let dcl := dcl.map fun d => (⟨.Sdecl d, dloc⟩ : stmt)
      let (sl1', env') ← elabBlockBodyFuel nextFuel.val env' ctx sl1
      return (dcl ++ sl1', env')
  | s :: sl1 => do
      let nextFuel ← takeRecursionFuel (get_statementloc s)
        "function/statement elaboration" fuel
      let (s', env) ← elabStmtFuel nextFuel.val env ctx s
      let (sl1', env) ← elabBlockBodyFuel nextFuel.val env ctx sl1
      return (s' :: sl1', env)
termination_by fuel
decreasing_by all_goals exact nextFuel.property

/-- OCaml `elab_funbody return_typ vararg nonstatic_inline env b`:
    elaboration of a function body; returns the corresponding C
    statement. -/
private def elabFunbodyFuel (fuel : Nat) (return_typ : typ)
    (vararg nonstatic_inline : Bool)
    (env : Env.t) (b : statement) : ElabM stmt := do
  let nextFuel ← takeRecursionFuel (get_statementloc b)
    "function/statement elaboration" fuel
  let ctx : elab_context :=
    { ctx_return_typ := return_typ
      ctx_labels := ← stmt_labels b
      ctx_break := false
      ctx_continue := false
      ctx_in_switch := none
      ctx_vararg := vararg
      ctx_nonstatic_inline := nonstatic_inline }
  -- The function body appears as a block in the AST but should not
  -- create a new scope.  Instead, the scope used for function parameters
  -- must be used for the body.
  match b with
  | .BLOCK b l => do
      let (b', _) ← elabBlockBodyFuel nextFuel.val env ctx b
      return ⟨.Sblock b', elab_loc l⟩
  | _ => fatal_error (get_statementloc b) "function body is not a block"  -- OCaml: assert false
termination_by fuel
decreasing_by all_goals exact nextFuel.property

end

/-! Public statement and definition APIs retain their OCaml-port signatures. -/

/-- OCaml `elab_fundef genv spec name defs body loc`. -/
def elab_fundef (genv : Env.t) (spec : List spec_elem) (nm : name)
    (defs : List definition) (body : statement) (l : loc) : ElabM Env.t :=
  elabFundefFuel
    (sourceRecursionFuel
      (sourceSizeSpecElems spec + representedSourceSize nm +
        sourceSizeDefinitions defs + sourceSizeStatement body))
    genv spec nm defs body l

/-- OCaml `elab_definition for_loop local nonstatic_inline env def`. -/
def elab_definition (for_loop : Bool) (loc_al : Bool) (nonstatic_inline : Bool)
    (env : Env.t) (definition : definition) : ElabM (List decl × Env.t) :=
  elabDefinitionFuel (sourceRecursionFuel (sourceSizeDefinition definition))
    for_loop loc_al nonstatic_inline env definition

/-- OCaml `elab_stmt env ctx s`: elaboration of statements, C99 section 6.8. -/
def elab_stmt (env : Env.t) (ctx : elab_context) (statement : statement) :
    ElabM (stmt × Env.t) :=
  elabStmtFuel (sourceRecursionFuel (sourceSizeStatement statement)) env ctx statement

/-- OCaml `elab_stmt_new_scope env ctx s`. -/
def elab_stmt_new_scope (env : Env.t) (ctx : elab_context) (statement : statement) :
    ElabM stmt :=
  elabStmtNewScopeFuel (sourceRecursionFuel (sourceSizeStatement statement))
    env ctx statement

/-- OCaml `elab_block loc env ctx b`. -/
def elab_block (l : loc) (env : Env.t) (ctx : elab_context)
    (statements : List statement) : ElabM (stmt × Env.t) :=
  elabBlockFuel (sourceRecursionFuel (sourceSizeStatements statements))
    l env ctx statements

/-- OCaml `elab_block_body env ctx sl`. -/
def elab_block_body (env : Env.t) (ctx : elab_context)
    (statements : List statement) : ElabM (List stmt × Env.t) :=
  elabBlockBodyFuel (sourceRecursionFuel (sourceSizeStatements statements))
    env ctx statements

/-- OCaml `elab_funbody return_typ vararg nonstatic_inline env b`. -/
def elab_funbody (return_typ : typ) (vararg nonstatic_inline : Bool)
    (env : Env.t) (body : statement) : ElabM stmt :=
  elabFunbodyFuel (sourceRecursionFuel (sourceSizeStatement body))
    return_typ vararg nonstatic_inline env body

/-- OCaml `!elab_funbody_f`, filled in as `elab_funbody`. -/
def elab_funbody_f : FunbodyElab := elab_funbody

/-! ## Entry point -/

/-- OCaml `elab_file prog`. -/
def elab_file (prog : List definition) : ElabM program := do
  reset
  let env := Env.initial (← getThe ElabState).initial
  let mut env := env
  for d in prog do
    env := (← elab_definition false false false env d).2
  let p ← elaborated_program
  let state ← getThe ElabState
  let cfg : Checks.CheckConfig :=
    { initialEnv := Env.initial state.initial
      attributeRegistry := state.attributeRegistry }
  Checks.unused_variables p cfg
  Checks.unknown_attrs_program p cfg
  Checks.non_linear_conditional p cfg
  return p

/-! ## Focused state checks -/

private def attributeRegistryGuardResult :
    Option (attribute_class × attribute_class × typ) :=
  let registered : C.attribute' := .Attr "wave134_array" []
  let unknown : C.attribute' := .Attr "wave134_unknown" []
  let registry :=
    declare_attribute frontend_attribute_registry "wave134_array" .Attr_name
  let action : ElabM (attribute_class × attribute_class × typ) := do
    setAttributeRegistry registry
    let currentRegistry := (← getThe ElabState).attributeRegistry
    let placed ← addAttributesType [registered] (.TArray (.TInt .IInt []) none [])
    return (class_of_attribute_in currentRegistry registered,
      class_of_attribute_in currentRegistry unknown, placed)
  match Diagnostics.Diag.run (StateT.run action {}) with
  | .error _ => none
  | .ok ((result, _), _) => some result

-- Per-run declarations are recognized and determine placement without making
-- an unrelated spelling known.
#guard attributeRegistryGuardResult == some
  (.Attr_name, .Attr_unknown,
    .TArray (.TInt .IInt []) none [.Attr "wave134_array" []])

private def debugCallbackCounts (enabled : Bool) : Option (Nat × Nat × Nat) :=
  let sourceLoc : loc := { filename := "debug-state.c", lineno := 7 }
  let globalId : ident := { name := "global", stamp := 11 }
  let hiddenId : ident := { name := "__func__", stamp := 12 }
  let localId : ident := { name := "local", stamp := 13 }
  let intType : typ := .TInt .IInt []
  let globalDecl : decl := .mk .Storage_default globalId intType none
  let hiddenDecl : decl := .mk .Storage_static hiddenId intType none
  let localDecl : decl := .mk .Storage_auto localId intType none
  let seededDebug := LCC.Debug.DebugInformation.enter_function_scope 41 9
    LCC.Debug.DebugInformation.initial_state
  let action : ElabM Unit := do
    emit_elab Env.empty sourceLoc (.Gdecl globalDecl)
    emit_elab Env.empty sourceLoc (.Gdecl hiddenDecl) (debuginfo := false)
    insertLocalDebugDeclaration localDecl (elab_loc sourceLoc)
  match Diagnostics.Diag.run
      (StateT.run action { debugEnabled := enabled, debugState := seededDebug }) with
  | .error _ => none
  | .ok ((_, state), _) =>
      some (state.debugState.definitions.length,
        state.debugState.local_variables.length, state.top_declarations.length)

-- Enabled callbacks add exactly one visible global and one local while
-- retaining the pre-existing function-scope record.  The hidden declaration
-- remains buffered in the C program but honors `debuginfo := false`.
#guard debugCallbackCounts true == some (1, 2, 2)

-- The default `-g0`-compatible mode leaves the same seeded scope untouched.
#guard debugCallbackCounts false == some (0, 1, 2)

private def cleanupGuardIdent (name : String) (stamp : Nat) : ident :=
  { name, stamp }

private def cleanupGuardDeclaration (sto : C.storage) (id : ident) : globdecl :=
  { gdesc := .Gdecl (.mk sto id (.TInt .IInt []) none)
    gloc := ("elab-cleanup.c", Int.ofNat id.stamp) }

private def cleanupGuardFunction (id : ident) : globdecl :=
  { gdesc := .Gfundef
      { fd_storage := .Storage_static
        fd_inline := false
        fd_name := id
        fd_attrib := []
        fd_ret := .TInt .IInt []
        fd_params := []
        fd_vararg := false
        fd_locals := []
        fd_body := .mk .Sskip ("elab-cleanup.c", Int.ofNat id.stamp) }
    gloc := ("elab-cleanup.c", Int.ofNat id.stamp) }

private def cleanupGuardRemovedDeclId := cleanupGuardIdent "removed_decl" 8101
private def cleanupGuardKeptDeclId := cleanupGuardIdent "kept_decl" 8102
private def cleanupGuardRemovedFunctionId := cleanupGuardIdent "removed_function" 8103

private def cleanupGuardBuffer : List globdecl :=
  [cleanupGuardFunction cleanupGuardRemovedFunctionId,
    cleanupGuardDeclaration .Storage_default cleanupGuardKeptDeclId,
    cleanupGuardDeclaration .Storage_static cleanupGuardRemovedDeclId]

private def cleanupGuardResult :
    Option (program × List Cleanup.RemovalEvent × Bool) :=
  let staleEvent : Cleanup.RemovalEvent :=
    .globalDeclaration (cleanupGuardIdent "stale" 8199)
  match Diagnostics.Diag.run
      (StateT.run elaborated_program
        { cleanupRemovalEvents := [staleEvent]
          top_declarations := cleanupGuardBuffer }) with
  | .error _ => none
  | .ok ((cleanedProgram, state), _) =>
      some (cleanedProgram, state.cleanupRemovalEvents,
        state.top_declarations.isEmpty)

-- The legacy program projection is unchanged, while stale events are replaced
-- by Cleanup's real declaration/function callback order and the buffer clears.
#guard cleanupGuardResult == some
  (Cleanup.program cleanupGuardBuffer,
    [.functionDefinition cleanupGuardRemovedFunctionId,
      .globalDeclaration cleanupGuardRemovedDeclId],
    true)

private def cleanupResetGuard : Bool :=
  match Diagnostics.Diag.run
      (StateT.run reset
        { cleanupRemovalEvents :=
            [.globalDeclaration cleanupGuardRemovedDeclId] }) with
  | .error _ => false
  | .ok ((_, state), _) => state.cleanupRemovalEvents.isEmpty

-- Reusing an elaborator state for a new file cannot leak prior removals.
#guard cleanupResetGuard

/-! Public equations for the two primary expression cases. The mutually
    recursive implementation remains private. No executable changes. -/

private theorem expr_positive (a : expression) :
    0 < sourceRecursionFuel (sourceSizeExpression a) := by
  unfold sourceRecursionFuel
  omega

theorem elab_expr_constant (ctx : elab_context) (l : loc) (env : Env.t) (c : constant) :
    elab_expr ctx l env (.CONSTANT c) = (do
      let c' ← elab_constant l c
      return (⟨.EConst c', type_of_constant c'⟩, env)) := by
  have h := expr_positive (.CONSTANT c)
  unfold elab_expr
  generalize sourceRecursionFuel _ = fuel at h ⊢
  cases fuel with
  | zero => contradiction
  | succ n =>
      rw [elabExprFuel, takeRecursionFuel, pure_bind, elabExprCore]

theorem elab_expr_auto (ctx : elab_context) (l : loc) {env : Env.t} {x : String}
    {i : ident} {ty : typ}
    (lookup : Env.lookup_ident env x = .ok (i, .II_ident .Storage_auto ty)) :
    elab_expr ctx l env (.VARIABLE x) = pure (⟨.EVar i, ty⟩, env) := by
  have h := expr_positive (.VARIABLE x)
  unfold elab_expr
  generalize sourceRecursionFuel _ = fuel at h ⊢
  cases fuel with
  | zero => contradiction
  | succ n =>
      rw [elabExprFuel, takeRecursionFuel, pure_bind, elabExprCore, lookup, wrap, pure_bind]
      simp [check_static_var]


/-! A proof-only interface to the private fuel-threaded expression SCC.
    The index bounds the required recursion fuel. The proposition records
    an exact result with no environment or diagnostic changes. -/
def StableExpr (ctx : elab_context) (l : loc) (env : Env.t) (n : Nat)
    (a : expression) (e : exp) : Prop :=
  ∀ fuel, n ≤ fuel → elabExprFuel fuel ctx l env a = pure (e, env)

namespace StableExpr

variable {ctx : elab_context} {l : loc} {env : Env.t}

theorem runWithFuel {n a e} (h : StableExpr ctx l env n a e)
    (bound : n ≤ 64 * ((reprStr a).length + 2)) : elab_expr ctx l env a = pure (e, env) :=
  h _ bound

/-- The actual public entry point supplies at least 128 units of fuel. -/
theorem run {n a e} (h : StableExpr ctx l env n a e) (small : n ≤ 128) :
    elab_expr ctx l env a = pure (e, env) := by
  apply h
  unfold sourceRecursionFuel sourceSizeExpression representedSourceSize
  omega

private theorem succ (n : Nat) (a : expression) :
    elabExprFuel (n+1) ctx l env a = elabExprCore n ctx l env a := by
  rw [elabExprFuel, takeRecursionFuel, pure_bind]

theorem constant {c c'} (h : elab_constant l c = pure c') :
    StableExpr ctx l env 1 (.CONSTANT c) ⟨.EConst c', type_of_constant c'⟩ := by
  rintro (_ | n) hn
  · omega
  · rw [succ, elabExprCore, h, pure_bind]

theorem localVar {x i ty} (h : Env.lookup_ident env x = .ok (i, .II_ident .Storage_auto ty)) :
    StableExpr ctx l env 1 (.VARIABLE x) ⟨.EVar i, ty⟩ := by
  rintro (_ | n) hn
  · omega
  · rw [succ, elabExprCore, h, wrap, pure_bind]
    simp [check_static_var]

inductive Unary : Cparser.unary_operator → C.unary_operator → Prop where
  | plus : Unary .PLUS .Oplus
  | minus : Unary .MINUS .Ominus
  | not : Unary .NOT .Olognot
  | bnot : Unary .BNOT .Onot

inductive Binary : Cparser.binary_operator → C.binary_operator → Prop where
  | add : Binary .ADD .Oadd
  | sub : Binary .SUB .Osub
  | mul : Binary .MUL .Omul
  | div : Binary .DIV .Odiv
  | mod : Binary .MOD .Omod
  | band : Binary .BAND .Oand
  | bor : Binary .BOR .Oor
  | xor : Binary .XOR .Oxor
  | shl : Binary .SHL .Oshl
  | shr : Binary .SHR .Oshr
  | eq : Binary .EQ .Oeq
  | ne : Binary .NE .One
  | lt : Binary .LT .Olt
  | le : Binary .LE .Ole
  | gt : Binary .GT .Ogt
  | ge : Binary .GE .Oge
  | and : Binary .AND .Ologand
  | or : Binary .OR .Ologor
  | comma : Binary .COMMA .Ocomma

variable {n m k : Nat} {a b c : expression} {x y z : exp}

theorem unary {op op'} (pair : Unary op op') (ha : StableExpr ctx l env n a x)
    (tx : x.etyp = .TInt .IInt []) :
    StableExpr ctx l env (n + 1) (.UNARY op a) ⟨.EUnop op' x, .TInt .IInt []⟩ := by
  rintro (_ | f) hn
  · omega
  cases pair <;>
    rw [succ, elabExprCore, ha f (by omega), pure_bind] <;>
    simp only [tx] <;> rfl

theorem cond (hc : StableExpr ctx l env k c z) (ha : StableExpr ctx l env n a x)
    (hb : StableExpr ctx l env m b y)
    (tz : z.etyp = .TInt .IInt []) (tx : x.etyp = .TInt .IInt []) (ty : y.etyp = .TInt .IInt []) :
    StableExpr ctx l env (max k (max n m) + 1) (.QUESTION c a b)
      ⟨.EConditional z x y, .TInt .IInt []⟩ := by
  rintro (_ | f) hn
  · omega
  rw [succ, elabExprCore, hc f (by omega)]
  simp only [pure_bind, ha f (by omega), hb f (by omega), tz, tx, ty]
  rfl

set_option maxHeartbeats 1600000 in
theorem binary {op op'} (pair : Binary op op') (ha : StableExpr ctx l env n a x)
    (hb : StableExpr ctx l env m b y)
    (tx : x.etyp = .TInt .IInt []) (ty : y.etyp = .TInt .IInt []) :
    StableExpr ctx l env (max n m + 2) (.BINARY op a b)
      ⟨.EBinop op' x y (.TInt .IInt []), .TInt .IInt []⟩ := by
  rintro (_ | _ | f) hn
  · omega
  · omega
  have ha1 := ha (f + 1) (by omega)
  have hb1 := hb (f + 1) (by omega)
  have ha0 := ha f (by omega)
  have hb0 := hb f (by omega)
  rw [succ]
  cases pair <;> rw [elabExprCore]
  all_goals try first
    | rw [elabBinaryIntegerFuel, takeRecursionFuel, pure_bind]
    | rw [elabBinaryArithmeticFuel, takeRecursionFuel, pure_bind]
    | rw [elabShiftFuel, takeRecursionFuel, pure_bind]
    | rw [elabComparisonFuel, takeRecursionFuel, pure_bind]
    | rw [elabLogicalOperatorFuel, takeRecursionFuel, pure_bind]
  all_goals simp only [ha1, hb1, ha0, hb0, pure_bind, tx, ty]
  all_goals rfl

end StableExpr

set_option maxRecDepth 8192 in
private theorem elabSpecifier_int (n : Nat) (ee : ExprElab) (l : loc) (env : Env.t) :
    elabSpecifierFuel (n+1) ee false l env [.SpecType .Tint] =
      pure (.Storage_default, false, false, false, .TInt .IInt [], env) := by
  rw [elabSpecifierFuel, takeRecursionFuel, pure_bind]
  simp only [List.forIn_cons, List.forIn_nil, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.mergeSort_singleton, pure_bind]
  rfl

private theorem elabType_base (n : Nat) (ee : ExprElab) (l : loc) (env : Env.t) (ty : typ) :
    elabTypeDeclaratorFuel (n+1) ee false false l env ty .JUSTBASE =
      pure ((ty, none), env) := by
  rw [elabTypeDeclaratorFuel, takeRecursionFuel, pure_bind]

theorem elab_type_int (ee : ExprElab) (l : loc) (env : Env.t) :
    elab_type ee l env [.SpecType .Tint] .JUSTBASE = pure (C.typ.TInt .IInt [], env) := by
  have pos (n) : ∃ k, sourceRecursionFuel n = k+1 := by
    refine ⟨64 * n + 63, ?_⟩
    unfold sourceRecursionFuel
    omega
  obtain ⟨k, hk⟩ := pos (sourceSizeSpecElems [.SpecType .Tint])
  obtain ⟨m, hm⟩ := pos (sourceSizeDecl .JUSTBASE)
  unfold elab_type elab_specifier elab_type_declarator
  simp only [hk, hm, elabSpecifier_int, elabType_base, pure_bind]
  rfl

theorem StableExpr.cast {ctx : elab_context} {l : loc} {env : Env.t} {n a x}
    (ha : StableExpr ctx l env n a x) (tx : x.etyp = .TInt .IInt []) :
    StableExpr ctx l env (n+1)
      (.CAST ([.SpecType .Tint], .JUSTBASE) (.SINGLE_INIT a))
      ⟨.ECast (.TInt .IInt []) x, .TInt .IInt []⟩ := by
  rintro (_ | f) hn
  · omega
  rw [StableExpr.succ, elabExprCore, elab_type_int, pure_bind]
  simp only [ha f (by omega), pure_bind, tx]
  rfl


/-! Proof interface for the mutually recursive statement and block
    workers. A stable translation can read local names but does not
    change the lexical environment or either monadic state. -/
def StableStmt (env : Env.t) (ctx : elab_context) (n : Nat)
    (s : statement) (t : stmt) : Prop :=
  ∀ fuel, n ≤ fuel → elabStmtFuel fuel env ctx s = pure (t, env)

def StableBody (env : Env.t) (ctx : elab_context) (n : Nat)
    (ss : List statement) (ts : List stmt) : Prop :=
  ∀ fuel, n ≤ fuel → elabBlockBodyFuel fuel env ctx ss = pure (ts, env)

namespace StableStmt

variable {env : Env.t} {ctx : elab_context} {l : loc}
  {n m : Nat} {a b : statement} {x y : stmt} {e : expression} {t : exp}

theorem run (h : StableStmt env ctx n a x) (bound : n ≤ 64 * ((reprStr a).length + 2)) :
    elab_stmt env ctx a = pure (x, env) :=
  h _ bound

theorem skip : StableStmt env ctx 0 (.NOP l) ⟨.Sskip, elab_loc l⟩ := by
  intro f _
  rw [elabStmtFuel]

theorem computation (run : elab_expr ctx l env e = pure (t, env)) :
    StableStmt env ctx 0 (.COMPUTATION e l) ⟨.Sdo t, elab_loc l⟩ := by
  intro f _
  rw [elabStmtFuel, run, pure_bind]

theorem ret (ret : ctx.ctx_return_typ = .TInt .IInt [])
    (run : elab_expr ctx l env e = pure (t, env)) (ty : t.etyp = .TInt .IInt []) :
    StableStmt env ctx 0 (.RETURN (some e) l) ⟨.Sreturn (some t), elab_loc l⟩ := by
  intro f _
  have un : unroll env (.TInt .IInt []) = .TInt .IInt [] := rfl
  rw [elabStmtFuel, elab_opt_expr, run, pure_bind]
  simp only [pure_bind, ret, un, valid_assignment, ty]
  rfl

private theorem scope {α} {k : Env.t → ElabM α} {v : α}
    (h : ∀ g, k (Env.new_scope' g env) = pure v) :
    ((Env.new_scope env : ElabM _) >>= k) = pure v := by
  funext st
  change (k (Env.new_scope' st.gensym env)) st = _
  rw [h]

private theorem nested {f : Nat} (bound : n ≤ f)
    (h : ∀ g, StableStmt (Env.new_scope' g env) ctx n a x) :
    elabStmtNewScopeFuel (f+1) env ctx a = pure x := by
  rw [elabStmtNewScopeFuel, takeRecursionFuel, pure_bind]
  apply scope
  intro g
  simp only [h g f bound, pure_bind]

theorem ite (run : ∀ g, elab_expr ctx l (Env.new_scope' g env) e =
      pure (t, Env.new_scope' g env)) (ty : t.etyp = .TInt .IInt [])
    (yes : ∀ g h, StableStmt (Env.new_scope' h (Env.new_scope' g env)) ctx n a x)
    (no : ∀ g h, StableStmt (Env.new_scope' h (Env.new_scope' g env)) ctx m b y) :
    StableStmt env ctx (max n m + 2) (.If e a (some b) l) ⟨.Sif t x y, elab_loc l⟩ := by
  rintro (_ | _ | f) hn
  · omega
  · omega
  rw [elabStmtFuel, takeRecursionFuel, pure_bind]
  apply scope
  intro g
  simp only [run g, pure_bind, ty, nested (f := f) (by omega) (yes g),
    nested (f := f) (by omega) (no g)]
  rfl

theorem ifOnly (run : ∀ g, elab_expr ctx l (Env.new_scope' g env) e =
      pure (t, Env.new_scope' g env)) (ty : t.etyp = .TInt .IInt [])
    (yes : ∀ g h, StableStmt (Env.new_scope' h (Env.new_scope' g env)) ctx n a x) :
    StableStmt env ctx (n + 2) (.If e a none l) ⟨.Sif t x sskip, elab_loc l⟩ := by
  rintro (_ | _ | f) hn
  · omega
  · omega
  rw [elabStmtFuel, takeRecursionFuel, pure_bind]
  apply scope
  intro g
  simp only [run g, pure_bind, ty, nested (f := f) (by omega) (yes g)]
  rfl

theorem block {ss ts}
    (run : ∀ g, StableBody (Env.new_scope' g env) ctx n ss ts) :
    StableStmt env ctx (n + 2) (.BLOCK ss l) ⟨.Sblock ts, elab_loc l⟩ := by
  rintro (_ | _ | f) hn
  · omega
  · omega
  rw [elabStmtFuel, takeRecursionFuel, pure_bind]
  change elabBlockFuel (f+1) l env ctx ss = _
  rw [elabBlockFuel, takeRecursionFuel, pure_bind]
  apply scope
  intro g
  simp only [run g f (by omega), pure_bind]

end StableStmt

namespace StableBody

variable {env : Env.t} {ctx : elab_context} {l : loc}
  {n m : Nat} {a : statement} {x : stmt} {ss : List statement} {ts : List stmt}

theorem nil : StableBody env ctx 0 [] [] := by
  intro f _
  rw [elabBlockBodyFuel]

theorem cons (ordinary : ∀ d, a ≠ .DEFINITION d)
    (head : StableStmt env ctx n a x) (tail : StableBody env ctx m ss ts) :
    StableBody env ctx (max n m + 1) (a :: ss) (x :: ts) := by
  rintro (_ | f) hn
  · omega
  rw [elabBlockBodyFuel]
  · simp only [takeRecursionFuel, pure_bind, head f (by omega), tail f (by omega)]
  · exact ordinary

theorem funbody (vararg inline : Bool)
    (labels : stmt_labels (.BLOCK ss l) = pure {})
    (h : ∀ ctx, ctx.ctx_return_typ = .TInt .IInt [] → StableBody env ctx n ss ts)
    (bound : n+1 ≤ 64 * ((reprStr (statement.BLOCK ss l)).length + 2)) :
    elab_funbody (.TInt .IInt []) vararg inline env (.BLOCK ss l) =
      pure ⟨.Sblock ts, elab_loc l⟩ := by
  unfold elab_funbody
  generalize hf : sourceRecursionFuel _ = f
  change n + 1 ≤ sourceRecursionFuel (sourceSizeStatement (.BLOCK ss l)) at bound
  rw [hf] at bound
  cases f with
  | zero => omega
  | succ f =>
      rw [elabFunbodyFuel, takeRecursionFuel, pure_bind, labels, pure_bind]
      simp only [h ⟨.TInt .IInt [], {}, false, false, none, vararg, inline⟩ rfl f (by omega),
        pure_bind]

end StableBody

/-! Direct equations for the C99 `int f(void)` declarator. -/

set_option maxRecDepth 8192 in
private theorem elabSpecifier_void (n : Nat) (ee : ExprElab) (l : loc) (env : Env.t) :
    elabSpecifierFuel (n+1) ee false l env [.SpecType .Tvoid] =
      pure (.Storage_default, false, false, false, .TVoid [], env) := by
  rw [elabSpecifierFuel, takeRecursionFuel, pure_bind]
  simp only [List.forIn_cons, List.forIn_nil, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.mergeSort_singleton, pure_bind]
  rfl

private theorem voidParam (n : Nat) (ee : ExprElab) (l : loc) (env : Env.t) :
    elabParameterFuel (n+2) ee env (.PARAM [.SpecType .Tvoid] none .JUSTBASE [] l) =
      (do let (i, env') ← Env.enter_ident env "" .Storage_default (.TVoid [])
          return ((i, .TVoid []), env')) := by
  rw [elabParameterFuel, takeRecursionFuel, pure_bind]
  have base : elabTypeDeclaratorFuel (n+1) ee false true l env (.TVoid []) .JUSTBASE =
      pure (((.TVoid []), none), env) := by
    rw [elabTypeDeclaratorFuel, takeRecursionFuel, pure_bind]
  simp only [elabSpecifier_void, pure_bind, base]
  rfl

private theorem voidParams (n : Nat) (ee : ExprElab) (l lp : loc) (env : Env.t) :
    elabParametersFuel (n+3) ee l env [.PARAM [.SpecType .Tvoid] none .JUSTBASE [] lp] =
      (do let env' ← Env.new_scope env
          let (_, env'') ← Env.enter_ident env' "" .Storage_default (.TVoid [])
          return ([], env'')) := by
  rw [elabParametersFuel, takeRecursionFuel, pure_bind]
  simp only [mmap, voidParam, pure_bind]
  rfl

private theorem intVoidDecl (n : Nat) (ee : ExprElab) (l lp : loc) (env : Env.t) :
    elabTypeDeclaratorFuel (n+4) ee true true l env (.TInt .IInt [])
      (.PROTO .JUSTBASE ([.PARAM [.SpecType .Tvoid] none .JUSTBASE [] lp], false)) =
      (do let env' ← Env.new_scope env
          let (_, env'') ← Env.enter_ident env' "" .Storage_default (.TVoid [])
          return ((.TFun (.TInt .IInt []) (some []) false [], none), env'')) := by
  rw [elabTypeDeclaratorFuel, takeRecursionFuel, pure_bind]
  simp only [voidParams]
  rfl

/-- The function consumes one stamp, then the anonymous void parameter
    consumes a second. It is left in the local environment and omitted
    from the function type's parameters. -/
theorem elab_fundef_name_int_void (ee : ExprElab) (s : String) (l lp : loc) (env : Env.t)
    (st : ElabState) :
    let n := st.gensym.next
    StateT.run (elab_fundef_name ee env [.SpecType .Tint]
      (.Name s (.PROTO .JUSTBASE ([.PARAM [.SpecType .Tvoid] none .JUSTBASE [] lp], false)) [] l)) st =
    pure ((⟨s, n+1⟩, .Storage_default, false, false,
        .TFun (.TInt .IInt []) (some []) false [], none, env,
        Env.add_ident (Env.new_scope' ⟨n+1⟩ env) ⟨"", n+2⟩ .Storage_default (.TVoid [])),
      { st with gensym := ⟨n+2⟩ }) := by
  intro n
  have fuel (k : Nat) : ∃ m, sourceRecursionFuel k = m+4 := by
    refine ⟨64 * k + 60, ?_⟩
    unfold sourceRecursionFuel
    omega
  let d := decl_type.PROTO .JUSTBASE ([.PARAM [.SpecType .Tvoid] none .JUSTBASE [] lp], false)
  obtain ⟨m, hm⟩ := fuel (sourceSizeSpecElems [.SpecType .Tint] + sourceSizeDecl d)
  unfold d at hm
  rw [elab_fundef_name]
  simp only [hm, elabSpecifier_int (m+3), intVoidDecl, pure_bind]
  rfl


/-- Public proof aliases for one step through the private definition
    workers. The aliases have propositional type and no runtime code. -/
theorem definitionStep : type_of% (@elabDefinitionFuel.eq_1) := @elabDefinitionFuel.eq_1
theorem fundefStep : type_of% (@elabFundefFuel.eq_1) := @elabFundefFuel.eq_1
theorem fuelStep : type_of% (@takeRecursionFuel.eq_2) := @takeRecursionFuel.eq_2

theorem definitionBudget (d : definition) :
    sourceRecursionFuel (sourceSizeDefinition d) = 64 * ((reprStr d).length + 2) := rfl

theorem StableBody.funbodyStep {ss ts n env l} (vararg inline : Bool)
    (labels : stmt_labels (.BLOCK ss l) = pure {})
    (h : ∀ ctx, ctx.ctx_return_typ = .TInt .IInt [] → StableBody env ctx n ss ts)
    {f : Nat} (bound : n ≤ f) :
    elabFunbodyFuel (f+1) (.TInt .IInt []) vararg inline env (.BLOCK ss l) =
      pure ⟨.Sblock ts, elab_loc l⟩ := by
  rw [elabFunbodyFuel, takeRecursionFuel, pure_bind, labels, pure_bind]
  simp only [h ⟨.TInt .IInt [], {}, false, false, none, vararg, inline⟩ rfl f bound,
    pure_bind]


/-! Proof equations for scalar signed-int declarations. -/

theorem elab_int_specifier (ee : ExprElab) (l : loc) (env : Env.t) :
    elab_specifier ee false l env [.SpecType .Tint] =
      pure (.Storage_default, false, false, false, .TInt .IInt [], env) := by
  unfold elab_specifier
  generalize hf : sourceRecursionFuel _ = f
  cases f with
  | zero => unfold sourceRecursionFuel at hf; omega
  | succ f => exact elabSpecifier_int f ee l env

theorem elab_base (ee : ExprElab) (l : loc) (env : Env.t) (ty : typ) :
    elab_type_declarator ee false false l env ty .JUSTBASE = pure ((ty, none), env) := by
  unfold elab_type_declarator
  generalize hf : sourceRecursionFuel _ = f
  cases f with
  | zero => unfold sourceRecursionFuel at hf; omega
  | succ f => exact elabType_base f ee l env ty

theorem elab_decdef_one_int (l : loc) (env : Env.t) (x : String)
    (inline : Bool) (decls : List decl) (ie : init_expression) :
    elab_decdef_one false true inline .Storage_default false false false (.TInt .IInt [])
      (decls, env) (.Init_name (.Name x .JUSTBASE [] l) ie) =
      enter_decdef true inline l .Storage_default decls env x (.TInt .IInt []) ie := by
  rw [elab_decdef_one, elab_base, pure_bind]
  rfl

theorem local_definition (inline : Bool) (l : loc) (env : Env.t)
    (spec : List spec_elem) (inits : List init_name) :
    elab_definition false true inline env (.DECDEF (spec, inits) l) =
      elab_decdef false true inline env spec inits l := by
  rw [elab_definition, elabDefinitionFuel]

private theorem intItem {ee : ExprElab} {l : loc} {env : Env.t} {e t}
    (run : ee l env e = pure (t, env)) (ty : t.etyp = .TInt .IInt [])
    (root : String) (ini : init) :
    elab_item ee l env (.Ztop root (.TInt .IInt []), ini) (.SINGLE_INIT e) [] =
      pure (.Init_single t, env) := by
  have step (f : Nat) : takeInitRecursionFuel l "initializer" (f+1) =
      pure ⟨f, Nat.lt_succ_self f⟩ := rfl
  have assignment : check_init_type l env t (.TInt .IInt []) = pure () := by
    rw [check_init_type, valid_assignment, ty]; rfl
  have expr : (liftM (ee l env e) : InitM _) = pure (t, env) := by rw [run]; rfl
  have check : (liftM (check_init_type l env t (.TInt .IInt [])) : InitM _) =
      pure () := by rw [assignment]; rfl
  have un : unroll env (.TInt .IInt []) = .TInt .IInt [] := rfl
  have budget (z : I.zipstate) (n : Nat) : ∃ k, initializerRecursionFuel env z n = k+3 := by
    unfold initializerRecursionFuel sourceRecursionFuel
    exact ⟨64 * ((n + 1) * (initializerTypeDepth (I.typeof z) + compositeMemberSlots env + 1)) + 61,
      by omega⟩
  obtain ⟨f, hf⟩ := budget (.Ztop root (.TInt .IInt []), ini)
    (sourceSizeInit (.SINGLE_INIT e) + sourceSizeInitItems [])
  rw [elab_item, hf, elabItemFuel, step, pure_bind]
  rcases h : string_init_of_item (.SINGLE_INIT e) with _ | ⟨w, chars⟩ <;>
    simp only [I.typeof, un, expr, pure_bind] <;>
    rw [elabSingleFuel, step, pure_bind] <;>
    simp only [I.typeof, un, check, pure_bind] <;>
    rw [elabListFuel, step, pure_bind] <;> simp only [I.to_init, I.set, I.to_top]

theorem elab_initializer_int {ee : ExprElab} {l : loc} {env : Env.t} {e t}
    (run : ee l env e = pure (t, env)) (ty : t.etyp = .TInt .IInt []) (root : String) :
    elab_initializer ee l env root (.TInt .IInt []) (.SINGLE_INIT e) =
      pure (.TInt .IInt [], some (.Init_single t), env) := by
  have top : I.top env root (.TInt .IInt []) =
      pure (.Ztop root (.TInt .IInt []), .Init_single (intconst 0 .IInt)) := rfl
  have legal : is_function_type env (.TInt .IInt []) = false := rfl
  have initEq : elab_init ee l env root (.TInt .IInt []) (.SINGLE_INIT e) =
      pure (.Init_single t, env) := by
    simp only [elab_init, legal, Bool.false_eq_true, ↓reduceIte, top, pure_bind, intItem run ty]
    rfl
  simp only [elab_initializer, elab_initial, initEq]
  rfl

end LCC.Cparser.Elab
