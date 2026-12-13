/-
  LCC — Lean C Compiler
  Port of cfrontend/C2C.ml (OCaml, unverified in CompCert too): the
  translation from the elaborated C AST (`LCC.Cparser.C`, the output of
  `Elab` and the C-level transformations) to CompCert C (`LCC.Csyntax`).
  Source of truth: /home/degen2/lcc/cfrontend/C2C.ml (1,574 lines) and the
  helpers it pulls in: `cparser/ExtendedAsm.ml` (ported separately as
  `LCC/Cparser/ExtendedAsm.lean`) and the processor-dependent
  `x86/CBuiltins.ml` (the `CBuiltins` section of this file).

  The unrestricted translator is unverified. Separate checked and direct
  results for fragments are documented in docs/progress/PostParity-c2c.md.
  Translation notes: docs/progress/C2C.md.

  Conventions of the port:
  * The OCaml module keeps its state in global mutable tables (`decl_atom`,
    `stringTable`, `wstringTable`, `stringNum`, `comp_env`,
    `currentLocation`, `currentFunction`) and in `Camlcoq`'s atom table.
    Here all of it is one `State` record threaded through the `C2CM` monad
    (`StateT State Diag`), where `Diag = LCC.Cparser.Diagnostics.Diag` is
    the diagnostics monad (`Diagnostics.ml`'s counters plus the `Abort`
    exception raised by `fatal_error`).
  * `Camlcoq.intern_string` / `extern_atom` use the pure table of
    `LCC.Atoms` (`LCC/Cfrontend/Atoms.lean`); `convertProgram` returns the
    final table together with the program.
  * `Clflags` is an explicit record (`State.flags`), as elsewhere in LCC;
    `Machine.config` is the constant x86-64 configuration of
    `LCC.Cparser.Machine`.
  * The `decl_atom` table and its queries (`atom_is_static`, ...) already
    live in `LCC/Common/Sections.lean` (namespace `LCC.C2C`) because the
    backend oracles need them; this file fills the table and re-exports
    the names.
  * `Debug.*` bookkeeping is threaded through `State.debugState`.  The
    collector is persistent and explicit; callers that collected source
    declarations seed that field, while its default empty state preserves
    the previous API.  AIS annotation validation is wired to the pure
    `LCC.AisAnnot` port and its diagnostics are replayed through
    `Cparser.Diagnostics`.
  * `process_pragma_hook` is not a ref: `convertGlobdecls` and
    `convertProgram` take the hook as an argument; `process_pragma` is the
    adapter for `CPragmas.process_pragma`.
  * `Env.set_builtins` returns a value in the Lean `Env`, so
    `convertProgram` takes the resulting `Env.Initial` as an argument
    instead of reading OCaml's `Env.Init` globals.
  * OCaml evaluates function/constructor arguments right-to-left.  Explicit
    monadic bindings preserve that discovery order (and upstream's explicit
    `let` sequencing), including fresh `__stringlit_N` names.  The resulting
    Csyntax operand and statement order is unchanged.
  * OCaml `assert false` becomes an `error` diagnostic plus a harmless
    default value.
-/
import Std.Data.HashMap
import Std.Data.HashSet
import LCC.Lib.OCamlHashtbl
import LCC.Cparser.C
import LCC.Cparser.Cutil
import LCC.Cparser.Env
import LCC.Cparser.Ceval
import LCC.Cparser.Machine
import LCC.Cparser.Diagnostics
import LCC.Cparser.Cprint
import LCC.Cparser.ExtendedAsm
import LCC.Cparser.Unblock
import LCC.Cfrontend.Csyntax
import LCC.Cfrontend.Ctyping
import LCC.Cfrontend.Initializers
import LCC.Cfrontend.Atoms
import LCC.Cfrontend.CPragmas
import LCC.Common.Sections
import LCC.Common.Memdata
import LCC.Backend.AisAnnot
import LCC.X86.Machregsaux
import LCC.Driver.Clflags
import LCC.Debug.DebugInformation

namespace LCC
namespace Cfrontend
namespace C2C

open LCC.Cparser
open LCC.Cparser.Diagnostics (Diag)
open LCC.Ctypes LCC.Csyntax LCC.Cop
open LCC.C (location)
open LCC.Debug

/-! ## Extracting information about global variables from their atom

  `inline_status`, `literal_status`, `atom_info`, the `decl_atom` table and
  its query functions (`atom_is_static`, `atom_is_external`,
  `atom_needs_GOT_access`, `atom_alignof`, `atom_is_aligned`,
  `atom_sections`, `atom_is_small_data`, `atom_is_rel_data`, `atom_inline`,
  `atom_is_iso_inline_definition`) are ported in `LCC/Common/Sections.lean`
  (namespace `LCC.C2C`), where the backend can reach them without importing
  the front end.  We re-export the names here. -/

/-- `C2C.inline_status`. -/
abbrev InlineStatus := LCC.C2C.InlineStatus
/-- `C2C.literal_status`. -/
abbrev LiteralStatus := LCC.C2C.LiteralStatus
/-- `C2C.atom_info`. -/
abbrev AtomInfo := LCC.C2C.AtomInfo
/-- `C2C.decl_atom`, as a value. -/
abbrev AtomTable := LCC.C2C.AtomTable

export LCC.C2C (atom_is_static atom_is_external atom_needs_GOT_access
  atom_alignof atom_is_aligned atom_sections atom_is_small_data
  atom_is_rel_data atom_inline atom_is_iso_inline_definition emptyAtoms)

/-- `C2C.atom_location`. -/
def atom_location (atoms : AtomTable) (a : Ident) : location :=
  match PTree.get a atoms with
  | some info => info.a_loc
  | none => Cutil.no_loc

/-- `C2C.atom_literal`. -/
def atom_literal (atoms : AtomTable) (a : Ident) : LiteralStatus :=
  match PTree.get a atoms with
  | some info => info.a_literal
  | none => .No_literal

/-! ## Configuration facts that the OCaml reads from `Configuration` -/

/-- `Configuration.elf_target` (`driver/Configuration.ml`):
    `system <> "macos" && system <> "cygwin"`. -/
def elf_target : Bool :=
  Configuration.system != "macos" && Configuration.system != "cygwin"

/-! ## The state of the translation (the OCaml module's global refs) -/

/-- The mutable state of `C2C.ml` gathered in one record. -/
structure State : Type where
  /-- The command-line flags (`Clflags`), read-only. -/
  flags : Clflags := {}
  /-- Immutable custom-attribute classification shared with elaboration.
      Upstream initializes this registry once in `Frontend.init`; keeping it
      in the per-unit state also supports caller-provided extensions. -/
  attributeRegistry : Cutil.attribute_registry := Cutil.frontend_attribute_registry
  /-- `Camlcoq`'s atom table (`intern_string` / `extern_atom`). -/
  atoms : Atoms.Table := {}
  /-- `C2C.decl_atom`. -/
  decl_atom : AtomTable := emptyAtoms
  /-- `C2C.comp_env`: the current environment of composite definitions. -/
  comp_env : composite_env := PTree.empty composite
  /-- `C2C.currentLocation`. -/
  currentLocation : location := Cutil.no_loc
  /-- `C2C.currentFunction`. -/
  currentFunction : String := ""
  /-- `C2C.stringNum`: number of next global for string literals. -/
  stringNum : Nat := 0
  /-- `C2C.stringTable`. -/
  stringTable : Std.HashMap String Ident := {}
  /-- `C2C.wstringTable`. -/
  wstringTable : Std.HashMap (List Int × C.ikind) Ident := {}
  /-- OCaml `Hashtbl.clear` retains the bucket arrays across conversions.
      The lookup caches above keep their public export-replay interface;
      `globals_for_strings` reconstructs their ordered tables. -/
  stringTableBuckets : Nat := 64
  wstringTableBuckets : Nat := 64
  /-- The section tables of `Sections.ml` (`#pragma section` /
      `#pragma use_section` update them, `for_variable` & co. read them). -/
  sections : Sections.State := Sections.initialize
  /-- `CPragmas.reserved_registers` (kept here so that the pragma hook,
      which runs inside `C2CM`, can update it). -/
  reserved_registers : List mreg := []
  /-- Persistent counterpart of the selected `Debug.implem` collector.
      Source declaration collection happens before C2C, so callers can seed
      this field; the empty default keeps every existing state literal and
      conversion entry point usable without debug integration. -/
  debugState : DebugInformation.State := DebugInformation.initial_state
  /-- Explicit callback implementation paired with `debugState`.  The
      default is the real persistent collector; callers can replace it with
      another implementation without changing any conversion API. -/
  debugImplementation : DebugInformation.Implem := DebugInformation.default_debug

instance : Inhabited State := ⟨{}⟩

/-- Immutable pragma-derived metadata retained after one C2C translation.
    Keeping this projection separate from the full translator state gives the
    backend a narrow per-compilation-unit handoff. -/
structure PragmaMetadata : Type where
  reserved_registers : List mreg := []
  deriving Repr, DecidableEq, Inhabited

/-- Project the pragma metadata produced by this compilation unit. -/
def State.pragmaMetadata (st : State) : PragmaMetadata :=
  { reserved_registers := st.reserved_registers }

/-- The translation monad: the OCaml global state on top of the
    diagnostics monad (whose `Abort` exception is `fatal_error`). -/
abbrev C2CM (α : Type) : Type := StateT State Diag α

instance [Inhabited α] : Inhabited (C2CM α) := ⟨pure default⟩
instance : Inhabited Ctypes.type := ⟨.Tvoid⟩
instance : Inhabited Csyntax.expr := ⟨.Eval (.Vint I32.zero) type_int32s⟩
instance : Inhabited Csyntax.statement := ⟨.Sskip⟩
instance : Inhabited Csyntax.labeled_statements := ⟨.LSnil⟩
instance : Inhabited Csyntax.exprlist := ⟨.Enil⟩
instance : Inhabited Initializers.initializer := ⟨.Init_array .Init_nil⟩
instance : Inhabited Initializers.initializer_list := ⟨.Init_nil⟩
instance : Inhabited Ctypes.composite_definition :=
  ⟨.Composite .xH .Struct [] noattr⟩

/-- `Camlcoq.intern_string`. -/
def intern_string (s : String) : C2CM Ident := do
  let st ← get
  let (a, atoms) := Atoms.intern_string st.atoms s
  set { st with atoms }
  pure a

/-- `Camlcoq.extern_atom`. -/
def extern_atom (a : Ident) : C2CM String :=
  return Atoms.extern_atom (← get).atoms a

/-- `Hashtbl.add decl_atom id info`. -/
def add_decl_atom (id : Ident) (info : AtomInfo) : C2CM Unit :=
  modify fun st => { st with decl_atom := PTree.set id info st.decl_atom }

/-- `!Clflags.xxx`. -/
def getFlags : C2CM Clflags := return (← get).flags

/-- `!comp_env`. -/
def getCompEnv : C2CM composite_env := return (← get).comp_env

/-- Project the explicit debug-information state from a C2C run. -/
def getDebugState : C2CM DebugInformation.State := return (← get).debugState

/-- Replace the explicit debug-information state before or during a C2C run. -/
def setDebugState (debugState : DebugInformation.State) : C2CM Unit :=
  modify fun st => { st with debugState }

/-- Project the selected explicit debug callback implementation. -/
def getDebugImplementation : C2CM DebugInformation.Implem :=
  return (← get).debugImplementation

/-- Select the callback implementation used with `debugState`. -/
def setDebugImplementation (debugImplementation : DebugInformation.Implem) : C2CM Unit :=
  modify fun st => { st with debugImplementation }

/-- Run one callback against the explicit collector state.  In the OCaml
    driver `-g0` installs `Debug.no_debug`; retaining both callback and state
    unchanged here is its explicit-state equivalent. -/
def runDebugCallback
    (callback : DebugInformation.Implem → DebugInformation.M Unit) : C2CM Unit := do
  let st ← get
  if st.flags.option_g then
    let (_, debugState) := callback st.debugImplementation st.debugState
    set { st with debugState }

/-! ## Debug declaration and scope boundary

These entry points let the elaboration/unblocking side of the frontend feed
the same explicit callback/state pair that C2C later completes with atoms and
member layouts.  They do not change the legacy conversion signatures. -/

namespace DebugCallbacks

/-- `Debug.insert_global_declaration`. -/
def insert_global_declaration (env : Env.t) (declaration : C.globdecl) : C2CM Unit :=
  runDebugCallback fun debug => debug.insert_global_declaration env declaration

/-- `Debug.insert_local_declaration`. -/
def insert_local_declaration (storage : C.storage) (id : C.ident)
    (ty : C.typ) (loc : C.location) : C2CM Unit :=
  runDebugCallback fun debug => debug.insert_local_declaration storage id ty loc

/-- `Debug.enter_function_scope`. -/
def enter_function_scope (functionId scopeId : Nat) : C2CM Unit :=
  runDebugCallback fun debug =>
    debug.enter_function_scope (Int.ofNat functionId) (Int.ofNat scopeId)

/-- `Debug.enter_scope`. -/
def enter_scope (functionId parentId scopeId : Nat) : C2CM Unit :=
  runDebugCallback fun debug =>
    debug.enter_scope (Int.ofNat functionId) (Int.ofNat parentId) (Int.ofNat scopeId)

/-- `Debug.add_lvar_scope`. -/
def add_lvar_scope (functionId : Nat) (variableId : C.ident) (scopeId : Nat) :
    C2CM Unit :=
  runDebugCallback fun debug =>
    debug.add_lvar_scope (Int.ofNat functionId) variableId (Int.ofNat scopeId)

/-- Replay the scope callback emitted by `Unblock.programWithDebug`. -/
def replayUnblockEvent : Unblock.DebugEvent → C2CM Unit
  | .localDecl functionId id scopeId => add_lvar_scope functionId id scopeId
  | .enterFunctionScope functionId scopeId => enter_function_scope functionId scopeId
  | .enterScope functionId parentId scopeId => enter_scope functionId parentId scopeId

/-- Replay `Unblock` callbacks in their source execution order. -/
def replayUnblockEvents (events : List Unblock.DebugEvent) : C2CM Unit :=
  events.forM replayUnblockEvent

/-- `Debug.atom_global`. -/
def atom_global (id : C.ident) (atom : Ident) : C2CM Unit :=
  runDebugCallback fun debug => debug.atom_global id atom

/-- `Debug.set_composite_size`. -/
def set_composite_size (id : C.ident) (atom : Ident) (su : C.struct_or_union)
    (size : Option Int) : C2CM Unit :=
  runDebugCallback fun debug => debug.set_composite_size id atom su size

/-- `Debug.set_member_atom`. -/
def set_member_atom (strId : Ident) (field : String) (fieldId : Ident) : C2CM Unit :=
  runDebugCallback fun debug => debug.set_member_atom strId field fieldId

/-- `Debug.set_member_offset`. -/
def set_member_offset (strId fieldId : Ident) (offset : Int) : C2CM Unit :=
  runDebugCallback fun debug => debug.set_member_offset strId fieldId offset

/-- `Debug.set_bitfield_offset`. -/
def set_bitfield_offset (strId fieldId : Ident) (bitOffset byteOffset size : Int) :
    C2CM Unit :=
  runDebugCallback fun debug =>
    debug.set_bitfield_offset strId fieldId bitOffset byteOffset size

/-- `Debug.atom_parameter`. -/
def atom_parameter (functionId parameterId : C.ident) (atom : Ident) : C2CM Unit :=
  runDebugCallback fun debug => debug.atom_parameter functionId parameterId atom

/-- `Debug.atom_local_variable`. -/
def atom_local_variable (id : C.ident) (atom : Ident) : C2CM Unit :=
  runDebugCallback fun debug => debug.atom_local_variable id atom

end DebugCallbacks

/-- The pragma hook `C2C.process_pragma_hook` (overridden by `CPragmas`):
    given the pragma text, process it and say whether it was recognized.
    Passed explicitly to `convertGlobdecls` / `convertProgram` because the
    hook runs in `C2CM` and therefore cannot be stored in `State`. -/
abbrev PragmaHook := String → C2CM Bool

/-- The default hook: `fun (_: string) -> false`. -/
def defaultPragmaHook : PragmaHook := fun _ => pure false

/-! ## Error handling -/

/-- `C2C.updateLoc`. -/
def updateLoc (l : location) : C2CM Unit :=
  modify fun st => { st with currentLocation := l }

/-- `C2C.updateFunction`. -/
def updateFunction (f : String) : C2CM Unit :=
  modify fun st => { st with currentFunction := f }

/-- `C2C.error fmt`: an error at the current location. -/
def error (msg : String) : C2CM Unit := do
  Diagnostics.error (← get).currentLocation msg

/-- `C2C.fatal_error fmt`. -/
def fatal_error (msg : String) : C2CM α := do
  Diagnostics.fatal_error (← get).currentLocation msg

/-- `C2C.unsupported msg`. -/
def unsupported (msg : String) : C2CM Unit :=
  error s!"unsupported feature: {msg}"

/-- `C2C.warning t msg`. -/
def warning (t : Diagnostics.warning_type) (msg : String) : C2CM Unit := do
  Diagnostics.warning (← get).currentLocation t msg

private def aisWarningType : AisAnnot.DiagnosticKind → Diagnostics.warning_type
  | .Unused_ais_parameter => .Unused_ais_parameter
  | _ => .Wrong_ais_parameter

/-- Replay the pure AIS validator's diagnostics at their original source
    locations.  Validation errors are ordinary C2C errors; the two source
    warning classes retain their `-W...` categories. -/
private def reportAisDiagnostics (diagnostics : List AisAnnot.Diagnostic) :
    C2CM Unit := do
  for diagnostic in diagnostics do
    match diagnostic.severity with
    | .Error => Diagnostics.error diagnostic.loc diagnostic.message
    | .Warning =>
        Diagnostics.warning diagnostic.loc (aisWarningType diagnostic.kind)
          diagnostic.message

/-- `C2C.string_of_errmsg`. -/
def string_of_errmsg (msg : Errmsg) : C2CM String := do
  let atoms := (← get).atoms
  pure <| String.join <| msg.map fun
    | .MSG s => s
    | .CTX i => Atoms.extern_atom atoms i
    | .POS i => toString i.toNat

/-! ## The pragma hook installed by `CPragmas` -/

/-- `CPragmas.process_pragma`, seen as the `C2C.process_pragma_hook` that
    `Frontend` installs (OCaml `CPragmas.initialize ()` does
    `C2C.process_pragma_hook := process_pragma`).  `CPragmas.State` is the
    projection of `C2C.State` on the section, atom and reserved-register
    fields; the diagnostics that the pure hook accumulates are replayed
    here as `Diagnostics` messages at the current location. -/
def process_pragma : PragmaHook := fun name => do
  let st ← get
  let cst : CPragmas.State :=
    { sections := st.sections
      atoms := st.atoms
      reserved_registers := st.reserved_registers }
  let (cst', recognized) := CPragmas.process_pragma name cst
  set { st with sections := cst'.sections, atoms := cst'.atoms,
                reserved_registers := cst'.reserved_registers }
  for m in CPragmas.messages_in_order cst' do
    match m.kind with
    | .error => error m.text
    | .warning => warning .Unnamed m.text
  pure recognized

/-- Reset processor-dependent reservations at a compilation-unit boundary,
    matching `Frontend.parse_c_file`'s call to `CPragmas.reset ()`. -/
def resetPragmaReservations : C2CM Unit :=
  modify fun st => { st with reserved_registers := [] }

/-! ## Processor-dependent builtins (`x86/CBuiltins.ml`) -/

namespace CBuiltins

/-- `CBuiltins.va_list_type`, `va_list_scalar`, `size_va_list` (x86). -/
def va_list_type : C.typ :=
  if Archi.ptr64 then
    if Archi.win64 then .TPtr (.TVoid []) []
    else .TArray (.TInt .IULong []) (some 3) []
  else .TPtr (.TVoid []) []

/-- `CBuiltins.va_list_scalar`: is `va_list` just a pointer? -/
def va_list_scalar : Bool :=
  if Archi.ptr64 then Archi.win64 else true

/-- `CBuiltins.size_va_list`. -/
def size_va_list : Nat :=
  if Archi.ptr64 then (if Archi.win64 then 8 else 3 * 8) else 4

/-- `CBuiltins.builtins` (x86). -/
def builtins : C.builtins :=
  { builtin_typedefs := [("__builtin_va_list", va_list_type)]
    builtin_functions := [
      -- Float arithmetic
      ("__builtin_fmax",
        (.TFloat .FDouble [], [.TFloat .FDouble [], .TFloat .FDouble []], false)),
      ("__builtin_fmin",
        (.TFloat .FDouble [], [.TFloat .FDouble [], .TFloat .FDouble []], false)),
      ("__builtin_fmadd",
        (.TFloat .FDouble [],
         [.TFloat .FDouble [], .TFloat .FDouble [], .TFloat .FDouble []], false)),
      ("__builtin_fmsub",
        (.TFloat .FDouble [],
         [.TFloat .FDouble [], .TFloat .FDouble [], .TFloat .FDouble []], false)),
      ("__builtin_fnmadd",
        (.TFloat .FDouble [],
         [.TFloat .FDouble [], .TFloat .FDouble [], .TFloat .FDouble []], false)),
      ("__builtin_fnmsub",
        (.TFloat .FDouble [],
         [.TFloat .FDouble [], .TFloat .FDouble [], .TFloat .FDouble []], false)),
      -- Memory accesses
      ("__builtin_read16_reversed",
        (.TInt .IUShort [], [.TPtr (.TInt .IUShort [.AConst]) []], false)),
      ("__builtin_read32_reversed",
        (.TInt .IUInt [], [.TPtr (.TInt .IUInt [.AConst]) []], false)),
      ("__builtin_write16_reversed",
        (.TVoid [], [.TPtr (.TInt .IUShort []) [], .TInt .IUShort []], false)),
      ("__builtin_write32_reversed",
        (.TVoid [], [.TPtr (.TInt .IUInt []) [], .TInt .IUInt []], false)) ] }

/-- `CBuiltins.asm_mem_argument`: expand memory references inside extended
    asm statements. -/
def asm_mem_argument (arg : String) : String := s!"0({arg})"

end CBuiltins

/-! ## The builtin environment -/

/-- `C2C.ais_annot_functions`: Ais annotations, only available for ELF
    targets. -/
def ais_annot_functions : List (String × (C.typ × List C.typ × Bool)) :=
  if elf_target then
    [("__builtin_ais_annot",
      (.TVoid [], [.TPtr (.TInt .IChar [.AConst]) []], true))]
  else []

/-- `C2C.builtins_generic`. -/
def builtins_generic : C.builtins :=
  { builtin_typedefs := []
    builtin_functions :=
      ais_annot_functions ++ [
      -- Integer arithmetic
      ("__builtin_bswap64", (.TInt .IULongLong [], [.TInt .IULongLong []], false)),
      ("__builtin_bswap", (.TInt .IUInt [], [.TInt .IUInt []], false)),
      ("__builtin_bswap32", (.TInt .IUInt [], [.TInt .IUInt []], false)),
      ("__builtin_bswap16", (.TInt .IUShort [], [.TInt .IUShort []], false)),
      ("__builtin_clz", (.TInt .IInt [], [.TInt .IUInt []], false)),
      ("__builtin_clzl", (.TInt .IInt [], [.TInt .IULong []], false)),
      ("__builtin_clzll", (.TInt .IInt [], [.TInt .IULongLong []], false)),
      ("__builtin_ctz", (.TInt .IInt [], [.TInt .IUInt []], false)),
      ("__builtin_ctzl", (.TInt .IInt [], [.TInt .IULong []], false)),
      ("__builtin_ctzll", (.TInt .IInt [], [.TInt .IULongLong []], false)),
      -- Floating-point absolute value
      ("__builtin_fabs", (.TFloat .FDouble [], [.TFloat .FDouble []], false)),
      ("__builtin_fabsf", (.TFloat .FFloat [], [.TFloat .FFloat []], false)),
      -- Float arithmetic
      ("__builtin_fsqrt", (.TFloat .FDouble [], [.TFloat .FDouble []], false)),
      ("__builtin_sqrt", (.TFloat .FDouble [], [.TFloat .FDouble []], false)),
      -- Block copy
      ("__builtin_memcpy_aligned",
        (.TVoid [],
         [.TPtr (.TVoid []) [], .TPtr (.TVoid [.AConst]) [],
          .TInt .IULong [], .TInt .IULong []], false)),
      -- Selection
      ("__builtin_sel", (.TVoid [], [.TInt .IBool []], true)),
      -- Annotations
      ("__builtin_annot", (.TVoid [], [.TPtr (.TInt .IChar [.AConst]) []], true)),
      ("__builtin_annot_intval",
        (.TInt .IInt [], [.TPtr (.TInt .IChar [.AConst]) [], .TInt .IInt []], false)),
      -- Software memory barrier
      ("__builtin_membar", (.TVoid [], [], false)),
      -- Variable arguments
      -- va_start(ap,n)
      --   (preprocessing) --> __builtin_va_start(ap, arg)
      --   (elaboration)   --> __builtin_va_start(ap)
      ("__builtin_va_start", (.TVoid [], [.TPtr (.TVoid []) []], false)),
      -- va_arg(ap, ty)
      --   (preprocessing) --> __builtin_va_arg(ap, ty)
      --   (parsing)       --> __builtin_va_arg(ap, sizeof(ty))
      ("__builtin_va_arg", (.TVoid [], [.TPtr (.TVoid []) [], .TInt .IUInt []], false)),
      ("__builtin_va_copy",
        (.TVoid [], [.TPtr (.TVoid []) [], .TPtr (.TVoid []) []], false)),
      ("__builtin_va_end", (.TVoid [], [.TPtr (.TVoid []) []], false)),
      -- Optimization hints
      ("__builtin_unreachable", (.TVoid [], [], false)),
      ("__builtin_expect", (.TInt .ILong [], [.TInt .ILong [], .TInt .ILong []], false)) ] }

/-- `C2C.builtins`: generic plus processor-dependent builtins. -/
def builtins : C.builtins :=
  { builtin_typedefs :=
      builtins_generic.builtin_typedefs ++ CBuiltins.builtins.builtin_typedefs
    builtin_functions :=
      builtins_generic.builtin_functions ++ CBuiltins.builtins.builtin_functions }

/-! ## The known attributes -/

/-- `C2C.attributes`. -/
def attributes : List (String × Cutil.attribute_class) := [
  -- type-related -- currently none
  -- struct-related
  ("packed", .Attr_struct),
  -- function-related
  ("noreturn", .Attr_function),
  ("noinline", .Attr_function),
  -- name-related
  ("aligned", .Attr_name),
  -- object-related
  ("section", .Attr_object),
  ("unused", .Attr_object) ]

/-! ## Handling of inlined memcpy functions -/

/-- `C2C.constant_size_t`. -/
def constant_size_t (a : expr) : C2CM (Option Int) := do
  match Initializers.constval_cast (← getCompEnv) a Ctyping.size_t with
  | .ok (.Vint n) => pure (some (I32.unsigned n))
  | .ok (.Vlong n) => pure (some (I64.unsigned n))
  | _ => pure none

/-- `Z.is_power2`. -/
private def is_power2 (n : Int) : Bool :=
  n > 0 && (n.toNat &&& (n.toNat - 1)) == 0

/-- `C2C.make_builtin_memcpy`. -/
def make_builtin_memcpy (args : exprlist) : C2CM expr := do
  match args with
  | .Econs dst (.Econs src (.Econs sz (.Econs al .Enil))) =>
      let sz1 ←
        match ← constant_size_t sz with
        | some n => pure n
        | none => do
            error "size argument of '__builtin_memcpy_aligned' must be a constant"
            pure 0
      let al1 ←
        match ← constant_size_t al with
        | some n => pure n
        | none => do
            error "alignment argument of '__builtin_memcpy_aligned' must be a constant"
            pure 1
      if !is_power2 al1 then
        error "alignment argument of '__builtin_memcpy_aligned' must be a power of 2"
      if al1 != 0 && sz1 % al1 != 0 then
        error "alignment argument of '__builtin_memcpy_aligned' must be a divisor of the size"
      -- Issue #28: must decay array types to pointer types
      pure (.Ebuiltin (.EF_memcpy sz1 al1)
              [typeconv (typeof dst), typeconv (typeof src)]
              (.Econs dst (.Econs src .Enil)) .Tvoid)
  | _ =>
      -- `assert false`
      error "wrong number of arguments to '__builtin_memcpy_aligned'"
      pure default

/-! ## Translation of `va_arg` for variadic functions -/

/-- `C2C.va_list_ptr`. -/
def va_list_ptr (e : expr) : C2CM expr := do
  if !CBuiltins.va_list_scalar then pure e else
  match e with
  | .Evalof e' _ => pure (.Eaddrof e' (.Tpointer (typeof e) noattr))
  | _ => do error "bad use of a va_list object"; pure e

/-- `C2C.make_builtin_va_arg_by_val`. -/
def make_builtin_va_arg_by_val (helper : String) (ty ty_ret : Ctypes.type)
    (arg : expr) : C2CM expr := do
  let ty_fun : Ctypes.type :=
    .Tfunction [.Tpointer .Tvoid noattr] ty_ret cc_default
  let h ← intern_string helper
  let a ← va_list_ptr arg
  pure (.Ecast
    (.Ecall (.Evalof (.Evar h ty_fun) ty_fun) (.Econs a .Enil) ty_ret)
    ty)

/-- `C2C.make_builtin_va_arg_by_ref`. -/
def make_builtin_va_arg_by_ref (helper : String) (ty : Ctypes.type)
    (arg : expr) : C2CM expr := do
  let ty_fun : Ctypes.type :=
    .Tfunction [.Tpointer .Tvoid noattr, Ctyping.size_t]
      (.Tpointer .Tvoid noattr) cc_default
  let ty_ptr : Ctypes.type := .Tpointer ty noattr
  let h ← intern_string helper
  let a ← va_list_ptr arg
  let call : expr :=
    .Ecall (.Evalof (.Evar h ty_fun) ty_fun)
      (.Econs a (.Econs (.Esizeof ty Ctyping.size_t) .Enil))
      (.Tpointer .Tvoid noattr)
  pure (.Evalof (.Ederef (.Ecast call ty_ptr) ty) ty)

/-- `C2C.make_builtin_va_arg`. -/
def make_builtin_va_arg (ty : Ctypes.type) (e : expr) : C2CM expr := do
  match ty with
  | .Tint .. =>
      make_builtin_va_arg_by_val "__compcert_va_int32" ty
        (.Tint .I32 .Unsigned noattr) e
  | .Tpointer .. =>
      if !Archi.ptr64 then
        make_builtin_va_arg_by_val "__compcert_va_int32" ty
          (.Tint .I32 .Unsigned noattr) e
      else
        make_builtin_va_arg_by_val "__compcert_va_int64" ty
          (.Tlong .Unsigned noattr) e
  | .Tlong .. =>
      make_builtin_va_arg_by_val "__compcert_va_int64" ty
        (.Tlong .Unsigned noattr) e
  | .Tfloat .. =>
      make_builtin_va_arg_by_val "__compcert_va_float64" ty
        (.Tfloat .F64 noattr) e
  | .Tstruct .. | .Tunion .. =>
      make_builtin_va_arg_by_ref "__compcert_va_composite" ty e
  | _ => do
      unsupported "va_arg at this type"
      pure (.Eval (.Vint I32.zero) type_int32s)

/-! ## Translation functions -/

/-! ### Constants -/

/-- `C2C.convertInt32 n = coqint_of_camlint (Int64.to_int32 n)`. -/
def convertInt32 (n : Int) : Int32 := I32.repr n
/-- `C2C.convertInt64`. -/
def convertInt64 (n : Int) : Int64 := I64.repr n
/-- `C2C.convertIntZ`. -/
def convertIntZ (n : Int) : Int := n

/-! ### Attributes -/

/-- `C2C.log2` (on a positive power of 2). -/
def log2 (n : Nat) : Nat := Nat.log2 n

/-- `C2C.convertAttr`. -/
def convertAttr (a : C.attributes) : attr :=
  { attr_volatile := a.contains .AVolatile
    attr_alignas :=
      let n := Cutil.alignas_attribute a
      if n > 0 then some (log2 n.toNat) else none }

/-- `C2C.convertCallconv`. -/
def convertCallconv (_tres : C.typ) (targs : Option (List (C.ident × C.typ)))
    (va : Bool) (attr : C.attributes) : CallingConvention :=
  let vararg : Option Int :=
    match targs with
    | none => none
    | some tl => if va then some tl.length else none
  let sr := Cutil.find_custom_attributes ["structreturn", "__structreturn"] attr
  { cc_vararg := vararg
    cc_unproto := targs.isNone
    cc_structret := !sr.isEmpty }

/-! ### Types -/

/-- `C2C.convertIkind`. -/
def convertIkind (k : C.ikind) (a : attr) : Ctypes.type :=
  match k with
  | .IBool => .Tint .IBool .Unsigned a
  | .IChar => .Tint .I8 (if Machine.config.char_signed then .Signed else .Unsigned) a
  | .ISChar => .Tint .I8 .Signed a
  | .IUChar => .Tint .I8 .Unsigned a
  | .IInt => .Tint .I32 .Signed a
  | .IUInt => .Tint .I32 .Unsigned a
  | .IShort => .Tint .I16 .Signed a
  | .IUShort => .Tint .I16 .Unsigned a
  | .ILong => if Machine.config.sizeof_long == 8 then .Tlong .Signed a
              else .Tint .I32 .Signed a
  | .IULong => if Machine.config.sizeof_long == 8 then .Tlong .Unsigned a
               else .Tint .I32 .Unsigned a
  | .ILongLong => .Tlong .Signed a
  | .IULongLong => .Tlong .Unsigned a

/-- `C2C.convertFkind`. -/
def convertFkind (k : C.fkind) (a : attr) : C2CM Ctypes.type := do
  match k with
  | .FFloat16 =>
      unsupported "'_Float16' type"
      pure (.Tfloat .F32 a)
  | .FFloat => pure (.Tfloat .F32 a)
  | .FDouble => pure (.Tfloat .F64 a)
  | .FLongDouble =>
      if !(← getFlags).option_flongdouble then unsupported "'long double' type"
      pure (.Tfloat .F64 a)

/-- `C2C.checkResultType`. -/
def checkResultType (env : Env.t) (ty : C.typ) : C2CM Unit := do
  if !(← getFlags).option_fstruct_passing && Cutil.is_composite_type env ty then
    unsupported "function returning a struct or union (consider adding option [-fstruct-passing])"

/-- `C2C.checkArgumentType`. -/
def checkArgumentType (env : Env.t) (ty : C.typ) : C2CM Unit := do
  if !(← getFlags).option_fstruct_passing && Cutil.is_composite_type env ty then
    unsupported "function parameter of struct or union type (consider adding option [-fstruct-passing])"

/-- `C2C.checkFunctionType`. -/
def checkFunctionType (env : Env.t) (tres : C.typ)
    (targs : Option (List (C.ident × C.typ))) : C2CM Unit := do
  checkResultType env tres
  match targs with
  | none => pure ()
  | some l => l.forM fun (_, ty) => checkArgumentType env ty

mutual

/-- Executable node count for source types.  The compiler-generated `SizeOf`
    instance for this nested inductive is proof-only, so fuel uses this
    structurally recursive count instead. -/
private def typNodes : C.typ → Nat
  | .TVoid _ | .TInt _ _ | .TFloat _ _ | .TNamed _ _
  | .TStruct _ _ | .TUnion _ _ | .TEnum _ _ => 1
  | .TPtr ty _ | .TArray ty _ _ => typNodes ty + 1
  | .TFun ret none _ _ => typNodes ret + 1
  | .TFun ret (some params) _ _ => typNodes ret + paramTypeNodes params + 1

/-- Executable node count for a function parameter list. -/
private def paramTypeNodes : List (C.ident × C.typ) → Nat
  | [] => 1
  | (_, ty) :: params => typNodes ty + paramTypeNodes params + 1

end

/-
  A source-produced environment has an acyclic typedef graph.  Along any
  recursive conversion path, every syntactic type node and every typedef body
  can therefore be visited at most once.  Their aggregate executable node
  count, plus one, is a conservative bound.  The zero case below is reachable
  for a malformed cyclic environment; it fails explicitly instead of looping.
-/
private def typedefBodiesSize (env : Env.t) : Nat :=
  env.env_typedef.toList.foldl
    (fun n (_, bindings) =>
      bindings.foldl (fun n (_, ty) => n + typNodes ty) n)
    0

private def typTraversalFuel (env : Env.t) (t : C.typ) : Nat :=
  typNodes t + typedefBodiesSize env + 1

private def paramsTraversalFuel (env : Env.t)
    (params : List (C.ident × C.typ)) : Nat :=
  paramTypeNodes params + typedefBodiesSize env + 1

mutual

private def convertTypFuel : Nat → Env.t → C.typ → Option Int → C2CM Ctypes.type
  | 0, _, _, _ =>
      fatal_error "malformed type: cyclic typedef expansion"
  | fuel + 1, env, t, bitwidth => do
      match t with
      | .TVoid _ => pure .Tvoid
      | .TInt ik a => pure (convertIkind ik (convertAttr a))
      | .TFloat fk a => convertFkind fk (convertAttr a)
      | .TPtr ty a =>
          return .Tpointer (← convertTypFuel fuel env ty none) (convertAttr a)
      | .TArray ty none a =>
          -- Cparser verified that the type ty[] occurs only in
          -- contexts that are safe for Clight, so just treat as ty[0].
          -- (warning "array type of unspecified size";)
          return .Tarray (← convertTypFuel fuel env ty none) 0 (convertAttr a)
      | .TArray ty (some sz) a =>
          return .Tarray (← convertTypFuel fuel env ty none) (convertIntZ sz)
            (convertAttr a)
      | .TFun tres targs va a =>
          checkFunctionType env tres targs
          let args ← match targs with
            | none => pure []
            | some tl => convertParamsFuel fuel env tl
          let res ← convertTypFuel fuel env tres none
          pure (.Tfunction args res (convertCallconv tres targs va a))
      | .TNamed id a =>
          match Env.find_typedef env id with
          | .ok ty =>
              let registry := (← get).attributeRegistry
              convertTypFuel fuel env
                (Cutil.add_attributes_type_in registry a ty) bitwidth
          | .error e => fatal_error (Env.error_message e)
      | .TStruct id a =>
          return .Tstruct (← intern_string id.name) (convertAttr a)
      | .TUnion id a =>
          return .Tunion (← intern_string id.name) (convertAttr a)
      | .TEnum id a =>
          let ik ← match bitwidth with
            | none => pure Cutil.enum_ikind
            | some w => do
                let info ← match Env.find_enum env id with
                  | .ok info => pure info
                  | .error e => fatal_error (Env.error_message e)
                let representable (sg : Bool) : Bool :=
                  info.ei_members.all fun (_, v, _) =>
                    Cutil.int_representable v w.toNat sg
                if representable false then
                  pure (Cutil.unsigned_ikind_of Cutil.enum_ikind)
                else if representable true then
                  pure (Cutil.signed_ikind_of Cutil.enum_ikind)
                else
                  pure Cutil.enum_ikind
          pure (convertIkind ik (convertAttr a))

private def convertParamsFuel : Nat → Env.t → List (C.ident × C.typ) →
    C2CM (List Ctypes.type)
  | 0, _, _ => fatal_error "malformed type: cyclic typedef expansion"
  | _ + 1, _, [] => pure []
  | fuel + 1, env, (_, ty) :: rem =>
      return (← convertTypFuel fuel env ty none) ::
        (← convertParamsFuel fuel env rem)

end

/-- `C2C.convertTyp env ?bitwidth t`. -/
def convertTyp (env : Env.t) (t : C.typ) (bitwidth : Option Int := none) :
    C2CM Ctypes.type :=
  convertTypFuel (typTraversalFuel env t) env t bitwidth

/-- Expose the existing type conversion workers for proofs by induction on
    prototype syntax. These abbreviations do not change the executable. -/
abbrev Proof.typeWorker := convertTypFuel
abbrev Proof.paramWorker := convertParamsFuel
abbrev Proof.typeNodes := typNodes
abbrev Proof.paramNodes := paramTypeNodes

theorem Proof.convertTyp_eq (env : Env.t) (t : C.typ) :
    ∃ n, typeNodes t ≤ n ∧ convertTyp env t = typeWorker n env t none :=
  ⟨typTraversalFuel env t, by unfold typTraversalFuel typeNodes; omega, rfl⟩

/-- `C2C.convertParams`. -/
def convertParams (env : Env.t) (params : List (C.ident × C.typ)) :
    C2CM (List Ctypes.type) :=
  convertParamsFuel (paramsTraversalFuel env params) env params

/-- `C2C.convertTypArgs`: convert types for the arguments to a function
    call.  The types for fixed arguments are taken from the function
    prototype.  The types for other arguments (variable-argument function or
    unprototyped K&R functions) are taken from the types of the function
    arguments, after default argument conversion. -/
def convertTypArgs (env : Env.t) : List (C.ident × C.typ) → List C.exp →
    C2CM (List Ctypes.type)
  | _, [] => pure []
  | [], e1 :: el =>
      return (← convertTyp env (Cutil.default_argument_conversion env e1.etyp)) ::
        (← convertTypArgs env [] el)
  | (_, t1) :: tl, _ :: el =>
      return (← convertTyp env t1) :: (← convertTypArgs env tl el)

/-- `C2C.convertTypAnnotArgs`: convert types for the arguments to inline
    asm statements and to the special built-in functions `__builtin_annot`,
    `__builtin_ais_annot_` and `__builtin_debug`.  The types are taken from
    the types of the arguments, after performing the usual unary
    conversions.  Hence char becomes int but float remains float and is not
    promoted to double.  The goal is to preserve the representation of the
    arguments and avoid inserting compiled code to convert the arguments. -/
def convertTypAnnotArgs (env : Env.t) : List C.exp → C2CM (List Ctypes.type)
  | [] => pure []
  | e1 :: el =>
      return (← convertTyp env (Cutil.unary_conversion env e1.etyp)) ::
        (← convertTypAnnotArgs env el)

/-- `C2C.convertField`. -/
def convertField (env : Env.t) (sid : Ident) (f : C.field) : C2CM member := do
  let id ← intern_string f.fld_name
  let ty ← convertTyp env f.fld_typ f.fld_bitfield
  DebugCallbacks.set_member_atom sid f.fld_name id
  match f.fld_bitfield with
  | none => pure (.Member_plain id ty)
  | some w =>
      match ty with
      | .Tint sz sg a => pure (.Member_bitfield id sz sg a w (f.fld_name == ""))
      | _ => fatal_error "bitfield must have type int"

/-- `C2C.convertCompositedef`. -/
def convertCompositedef (env : Env.t) (su : C.struct_or_union) (id : C.ident)
    (attr : C.attributes) (members : List C.field) : C2CM composite_definition := do
  if !(Cutil.find_custom_attributes ["packed", "__packed__"] attr).isEmpty then
    unsupported "packed struct (consider adding option [-fpacked-structs])"
  let intern_name ← intern_string id.name
  let su' : Ctypes.struct_or_union :=
    match su with
    | .Struct => .Struct
    | .Union => .Union
  let sourceType : C.typ :=
    match su with
    | .Struct => .TStruct id attr
    | .Union => .TUnion id attr
  DebugCallbacks.set_composite_size id intern_name su
    ((Cutil.sizeof env sourceType).map Int.ofNat)
  let ms ← members.mapM (convertField env intern_name)
  pure (.Composite intern_name su' ms (convertAttr attr))

/-- Bounded worker for `projFunType`.  Exhaustion denotes a malformed cyclic
    typedef graph; the elaborator never produces one. -/
private def projFunTypeFuel : Nat → Cutil.attribute_registry → Env.t → C.typ →
    Option (C.typ × Option (List (C.ident × C.typ)) × Bool)
  | 0, _, _, _ => none
  | fuel + 1, registry, env, ty =>
      match ty with
      | .TFun res args vararg _ => some (res, args, vararg)
      | .TPtr ty' _ => projFunTypeFuel fuel registry env ty'
      | .TNamed id a =>
          match Env.find_typedef env id with
          | .ok ty' =>
              projFunTypeFuel fuel registry env
                (Cutil.add_attributes_type_in registry a ty')
          | .error _ => none
      | _ => none

/-- Registry-aware form of `C2C.projFunType`. -/
def projFunTypeIn (registry : Cutil.attribute_registry) (env : Env.t) (ty : C.typ) :
    Option (C.typ × Option (List (C.ident × C.typ)) × Bool) :=
  projFunTypeFuel (typTraversalFuel env ty) registry env ty

/-- `C2C.projFunType`. -/
def projFunType (env : Env.t) (ty : C.typ) :
    Option (C.typ × Option (List (C.ident × C.typ)) × Bool) :=
  projFunTypeIn Cutil.frontend_attribute_registry env ty

/-- `C2C.string_of_type`. -/
def string_of_type (ty : C.typ) : String :=
  Cprint.typ {} ty

/-- `C2C.is_int64`.  (The OCaml `assert false` case answers `false`.) -/
def is_int64 (env : Env.t) (ty : C.typ) : Bool :=
  match Cutil.unroll env ty with
  | .TInt k _ => Cutil.sizeof_ikind k == 8
  | .TEnum _ _ => false
  | _ => false

/-! ### String literals -/

/-- Worker for `gensym_string_literal`.  Candidate suffixes strictly increase,
    while the atom table is unchanged during the search.  Therefore a table
    with `n` names can collide with at most `n` candidates, and `n + 1` fuel
    makes the fallback unreachable for every `Atoms.Table`. -/
private def gensymStringLiteralFuel : Nat → C2CM String
  | 0 => fatal_error "internal error: exhausted fresh string-literal names"
  | fuel + 1 => do
      let st ← get
      let n := st.stringNum + 1
      set { st with stringNum := n }
      let name := s!"__stringlit_{n}"
      if Atoms.mem st.atoms name then gensymStringLiteralFuel fuel else pure name

/-- `C2C.gensym_string_literal`: a fresh `__stringlit_N` name, making sure
    the name is not already used in the source program. -/
def gensym_string_literal : C2CM String := do
  let st ← get
  gensymStringLiteralFuel (st.atoms.atom_of_string.size + 1)

/-- `C2C.is_C_string`. -/
def is_C_string (s : String) : Bool := !s.contains '\x00'

/-- The bytes of a C string literal.  The elaborator stores the characters
    of the literal one per `Char` (compare `Cutil.type_of_constant`, which
    also uses `s.length + 1` for the array size), so `String.toList` is the
    OCaml `String.get`. -/
private def string_bytes (s : String) : List Nat := s.toList.map Char.toNat

/-- `C2C.name_for_string_literal`. -/
def name_for_string_literal (s : String) : C2CM Ident := do
  let st ← get
  match st.stringTable[s]? with
  | some id => pure id
  | none =>
      let name ← gensym_string_literal
      let id ← intern_string name
      let mergeable := if is_C_string s then 1 else 0
      let sections := (← get).sections
      add_decl_atom id
        { a_storage := .Storage_static
          a_defined := true
          a_alignment := some 1
          a_size := some (s.length + 1)
          a_sections := (Sections.for_stringlit sections mergeable).toList
          a_access := .Access_default
          a_inline := .No_specifier
          a_literal := .String_literal
          a_loc := Cutil.no_loc }
      modify fun st => { st with stringTable := st.stringTable.insert s id }
      pure id

/-- `C2C.typeStringLiteral`. -/
def typeStringLiteral (s : String) : Ctypes.type :=
  let sg : signedness := if Machine.config.char_signed then .Signed else .Unsigned
  .Tarray (.Tint .I8 sg noattr) (s.length + 1) noattr

/-- `C2C.global_for_string`. -/
def global_for_string (s : String) (id : Ident) :
    Ident × Globdef Csyntax.fundef Ctypes.type :=
  let init : List InitData :=
    (string_bytes s).map (fun c => .Init_int8 (I32.repr c)) ++ [.Init_int8 I32.zero]
  (id, .Gvar { gvar_info := typeStringLiteral s, gvar_init := init,
               gvar_readonly := true, gvar_volatile := false })

/-- `C2C.is_C_wide_string`. -/
def is_C_wide_string (s : List Int) : Bool := !s.contains 0

/-- `C2C.name_for_wide_string_literal`. -/
def name_for_wide_string_literal (s : List Int) (ik : C.ikind) : C2CM Ident := do
  let st ← get
  match st.wstringTable[(s, ik)]? with
  | some id => pure id
  | none =>
      let name ← gensym_string_literal
      let id ← intern_string name
      let wchar_size := Cutil.sizeof_ikind ik
      let mergeable := if is_C_wide_string s then wchar_size else 0
      let sections := (← get).sections
      add_decl_atom id
        { a_storage := .Storage_static
          a_defined := true
          a_alignment := some wchar_size
          a_size := some ((s.length + 1) * wchar_size)
          a_sections := (Sections.for_stringlit sections mergeable).toList
          a_access := .Access_default
          a_inline := .No_specifier
          a_literal := .Wide_string_literal
          a_loc := Cutil.no_loc }
      modify fun st => { st with wstringTable := st.wstringTable.insert (s, ik) id }
      pure id

/-- `C2C.typeWideStringLiteral`. -/
def typeWideStringLiteral (s : List Int) (ik : C.ikind) : Ctypes.type :=
  .Tarray (convertIkind ik noattr) (s.length + 1) noattr

/-- `C2C.global_for_wide_string`.  The OCaml `assert false` for a wide
    character size other than 2 or 4 is reported as an error. -/
def global_for_wide_string (s : List Int) (ik : C.ikind) (id : Ident) :
    C2CM (Ident × Globdef Csyntax.fundef Ctypes.type) := do
  let init_of_char : Int → InitData ←
    match Cutil.sizeof_ikind ik with
    | 2 => pure fun z => .Init_int16 (I32.repr z)
    | 4 => pure fun z => .Init_int32 (I32.repr z)
    | _ => do
        error "wide string literal with an unsupported character size"
        pure fun z => .Init_int32 (I32.repr z)
  let init := (s ++ [0]).map init_of_char
  pure (id, .Gvar { gvar_info := typeWideStringLiteral s ik, gvar_init := init,
                    gvar_readonly := true, gvar_volatile := false })

/-- The key of upstream `wstringTable` is `int64 list * C.ikind`.
    `ikind` is an immediate constructor, in the order of `cparser/C.mli`;
    each list element is a boxed OCaml `int64`, not an immediate integer. -/
private instance : OCamlHashable (List Int × C.ikind) where
  toOCamlValue := fun (s, ik) => .block 0 [OCamlValue.ofList (s.map .int64),
    .int (match ik with
      | .IBool => 0 | .IChar => 1 | .ISChar => 2 | .IUChar => 3
      | .IInt => 4 | .IUInt => 5 | .IShort => 6 | .IUShort => 7
      | .ILong => 8 | .IULong => 9 | .ILongLong => 10 | .IULongLong => 11)]

/-- Reconstruct the upstream table from the lookup cache.  Each new literal
    gets a strictly increasing `__stringlit_N` name before insertion, so
    sorting by that suffix recovers insertion order, including collisions
    with source identifiers and canonical-export replay (whose numeric atom
    identifiers have changed).  Keeping lookup caches separate avoids making
    export clients depend on the OCaml table representation. -/
private def orderedStringTable {α : Type} [OCamlHashable α]
    (buckets : Nat) (bindings : List (α × Ident)) : C2CM (OCamlHashtbl α Ident) := do
  let atoms := (← get).atoms
  let numbered ← bindings.mapM fun (s, id) => do
    let name := Atoms.extern_atom atoms id
    let some n := (name.drop "__stringlit_".length).toNat?
      | fatal_error "internal error: invalid cached string-literal name"
    unless name.startsWith "__stringlit_" do
      fatal_error "internal error: invalid cached string-literal name"
    pure (n, (s, id))
  let bindings := (numbered.mergeSort (fun a b => a.1 ≤ b.1)).map (·.2)
  pure (OCamlHashtbl.ofList buckets bindings)

/-- Empty literal caches have no discovery-order metadata to reconstruct. -/
theorem Proof.ordered_empty {α : Type} [OCamlHashable α] (buckets : Nat) :
    orderedStringTable (α := α) buckets [] = pure (OCamlHashtbl.create buckets) := by
  simp [orderedStringTable, OCamlHashtbl.ofList]
  rfl

/-- `C2C.globals_for_strings`: fold OCaml's buckets in ascending order,
    newest cell first, prepending each definition as in `C2C.ml`. -/
def globals_for_strings (globs : List (Ident × Globdef Csyntax.fundef Ctypes.type)) :
    C2CM (List (Ident × Globdef Csyntax.fundef Ctypes.type)) := do
  let st ← get
  let wstrings ← orderedStringTable st.wstringTableBuckets st.wstringTable.toList
  let strings ← orderedStringTable st.stringTableBuckets st.stringTable.toList
  modify fun st =>
    { st with
      stringTableBuckets := strings.bucketCount
      wstringTableBuckets := wstrings.bucketCount }
  let globs1 ← wstrings.foldM (init := globs) fun l (s, ik) id => do
    pure ((← global_for_wide_string s ik id) :: l)
  let globs2 := strings.fold (init := globs1) fun l s id =>
    global_for_string s id :: l
  pure globs2

/-! ### Floating point constants -/

/-- `C2C.z_of_str hex str fst`: the natural number denoted by `str`
    (from position `fst` on), in base 16 or 10.  Digits outside the base
    (the OCaml `assert`) count as 0. -/
def z_of_str (hex : Bool) (str : String) (fst : Nat) : Nat :=
  let base := if hex then 16 else 10
  (str.toList.drop fst).foldl (init := 0) fun res c =>
    let d : Nat :=
      if hex && 'a' ≤ c && c ≤ 'f' then c.toNat - 'a'.toNat + 10
      else if hex && 'A' ≤ c && c ≤ 'F' then c.toNat - 'A'.toNat + 10
      else if '0' ≤ c && c ≤ '9' then c.toNat - '0'.toNat
      else 0
    base * res + d

/-- `C2C.checkFloatOverflow`. -/
def checkFloatOverflow {prec emax : Nat} (f : Flocq.BinaryFloat prec emax)
    (typ : String) : C2CM Unit := do
  match f with
  | .B754_finite .. => pure ()
  | .B754_zero _ =>
      warning .Literal_range
        s!"magnitude of floating-point constant too small for type '{typ}'"
  | .B754_infinity _ =>
      warning .Literal_range
        s!"magnitude of floating-point constant too large for type '{typ}'"
  | .B754_nan .. =>
      warning .Literal_range "floating-point converts converts to 'NaN'"

/-- `C2C.convertFloat`. -/
def convertFloat (f : C.float_cst) (kind : C.fkind) : C2CM expr := do
  let mant := z_of_str f.hex (f.intPart ++ f.fracPart) 0
  if mant == 0 then
    match kind with
    | .FFloat16 =>
        unsupported "'_Float16' type"
        pure (Ctyping.econst_single (Float.to_single Float.zero))
    | .FFloat =>
        pure (Ctyping.econst_single (Float.to_single Float.zero))
    | .FDouble | .FLongDouble =>
        pure (Ctyping.econst_float Float.zero)
  else
    let c0 := f.exp.toList.headD ' '
    let sgExp := c0 == '+' || c0 == '-'
    let exp : Int := z_of_str false f.exp (if sgExp then 1 else 0)
    let exp := if c0 == '-' then -exp else exp
    let shift_exp : Int := (if f.hex then 4 else 1) * f.fracPart.length
    let exp := exp - shift_exp
    let base : Pos := Pos.ofNat (if f.hex then 2 else 10)
    match kind with
    | .FFloat16 =>
        unsupported "'_Float16' type"
        pure (Ctyping.econst_single (Float.to_single Float.zero))
    | .FFloat =>
        -- `Pos.ofNat` (LCC/Lib/Positive.lean) is *unary* — `succ` applied
        -- `n` times — so a decimal mantissa such as `314159265` costs
        -- 3·10^8 nested calls and blows the stack.  `Pos.ofNat2`
        -- (LCC/Flocq/Bits.lean) is the binary conversion, proved equal by
        -- `Pos.toNat_ofNat2`.  See `docs/progress/Frontend-e2e.md`.
        let f := Float32'.from_parsed base (Pos.ofNat2 mant) exp
        checkFloatOverflow f "float"
        pure (Ctyping.econst_single f)
    | .FDouble | .FLongDouble =>
        let f := Float.from_parsed base (Pos.ofNat2 mant) exp
        checkFloatOverflow f "double"
        pure (Ctyping.econst_float f)

/-! ### Expressions -/

/-- `C2C.check_volatile_bitfield`. -/
def check_volatile_bitfield (env : Env.t) (e : C.exp) : C2CM Unit := do
  if Cutil.is_bitfield env e
      && (Cutil.attributes_of_type env e.etyp).contains .AVolatile then
    warning .Unnamed
      "access to a volatile bit field, the 'volatile' qualifier is ignored"

/-- `C2C.ezero`. -/
def ezero : expr := .Eval (.Vint I32.zero) type_int32s

/-- `C2C.ewrap`. -/
def ewrap : Res expr → C2CM expr
  | .ok e => pure e
  | .error msg => do
      error s!"retyping error: {← string_of_errmsg msg}"
      pure ezero

/-- The `Cop` operator matching a `C` arithmetic, bitwise, shift or
    comparison operator (the first `C.EBinop` case of `convertExpr`);
    `none` for the operators that `convertExpr` handles separately. -/
def convertBinaryOp : C.binary_operator → Option binary_operation
  | .Oadd => some .Oadd
  | .Osub => some .Osub
  | .Omul => some .Omul
  | .Odiv => some .Odiv
  | .Omod => some .Omod
  | .Oand => some .Oand
  | .Oor  => some .Oor
  | .Oxor => some .Oxor
  | .Oshl => some .Oshl
  | .Oshr => some .Oshr
  | .Oeq  => some .Oeq
  | .One  => some .One
  | .Olt  => some .Olt
  | .Ogt  => some .Ogt
  | .Ole  => some .Ole
  | .Oge  => some .Oge
  | _ => none

/-- The `Cop` operator underlying a `C` compound assignment (the
    `C.Oadd_assign`, ... case of `convertExpr`). -/
def convertBinaryAssignOp : C.binary_operator → Option binary_operation
  | .Oadd_assign => some .Oadd
  | .Osub_assign => some .Osub
  | .Omul_assign => some .Omul
  | .Odiv_assign => some .Odiv
  | .Omod_assign => some .Omod
  | .Oand_assign => some .Oand
  | .Oor_assign  => some .Oor
  | .Oxor_assign => some .Oxor
  | .Oshl_assign => some .Oshl
  | .Oshr_assign => some .Oshr
  | _ => none

mutual

/-- Executable size measure for expression conversion.  Compound initializers
    are leaves here because `convertExpr` rejects compound literals. -/
private def expNodes : C.exp → Nat
  | .mk desc _ => expDescNodes desc + 1

private def expDescNodes : C.exp_desc → Nat
  | .EUnop _ e | .ECast _ e => expNodes e + 1
  | .EBinop _ e1 e2 _ => expNodes e1 + expNodes e2 + 1
  | .EConditional e1 e2 e3 =>
      expNodes e1 + expNodes e2 + expNodes e3 + 1
  | .ECall fn args => expNodes fn + expListNodes args + 1
  | _ => 1

private def expListNodes : List C.exp → Nat
  | [] => 1
  | e :: es => expNodes e + expListNodes es + 1

end

mutual

/-- `C2C.convertExpr`.

    Match OCaml's right-to-left argument evaluation where conversions occur
    inside a constructor or function application.  Explicit upstream `let`
    bindings (e.g. assignments) retain their stated order.  This controls
    literal discovery, not the evaluation order of the generated C program. -/
private def convertExprFuel (fuel : Nat) (env : Env.t) (e : C.exp) :
    C2CM expr :=
  match fuel with
| 0 => fatal_error "internal error: exhausted expression-conversion fuel"
| fuel + 1 => do
  match e with
  | .mk (.EConst (.CStr _)) _ | .mk (.EConst (.CWStr _ _)) _
  | .mk (.EVar _) _ | .mk (.EUnop .Oderef _) _
  | .mk (.EUnop (.Odot _) _) _ | .mk (.EUnop (.Oarrow _) _) _
  | .mk (.EBinop .Oindex _ _ _) _ =>
      let l ← convertLvalueFuel fuel env e
      check_volatile_bitfield env e
      ewrap (Ctyping.evalof l)

  | .mk (.EConst (.CInt i k _)) _ =>
      let sg : signedness := if Cutil.is_signed_ikind k then .Signed else .Unsigned
      if Cutil.sizeof_ikind k == 8 then
        pure (Ctyping.econst_long (convertInt64 i) sg)
      else
        pure (Ctyping.econst_int (convertInt32 i) sg)
  | .mk (.EConst (.CFloat f k)) _ =>
      match k with
      | .FLongDouble =>
          if !(← getFlags).option_flongdouble then
            unsupported "'long double' floating-point constant"
          convertFloat f k
      | _ => convertFloat f k
  | .mk (.EConst (.CEnum _ i)) _ =>
      pure (Ctyping.econst_int (convertInt32 i) .Signed)
  | .mk (.ESizeof ty1) _ => return Ctyping.esizeof (← convertTyp env ty1)
  | .mk (.EAlignof ty1) _ => return Ctyping.ealignof (← convertTyp env ty1)

  | .mk (.EUnop .Ominus e1) _ =>
      ewrap (Ctyping.eunop .Oneg (← convertExprFuel fuel env e1))
  | .mk (.EUnop .Oplus e1) _ => convertExprFuel fuel env e1
  | .mk (.EUnop .Olognot e1) _ =>
      ewrap (Ctyping.eunop .Onotbool (← convertExprFuel fuel env e1))
  | .mk (.EUnop .Onot e1) _ =>
      ewrap (Ctyping.eunop .Onotint (← convertExprFuel fuel env e1))
  | .mk (.EUnop .Oaddrof e1) _ =>
      ewrap (Ctyping.eaddrof (← convertLvalueFuel fuel env e1))
  | .mk (.EUnop .Opreincr e1) _ =>
      ewrap (Ctyping.epreincr (← convertLvalueFuel fuel env e1))
  | .mk (.EUnop .Opredecr e1) _ =>
      ewrap (Ctyping.epredecr (← convertLvalueFuel fuel env e1))
  | .mk (.EUnop .Opostincr e1) _ =>
      ewrap (Ctyping.epostincr (← convertLvalueFuel fuel env e1))
  | .mk (.EUnop .Opostdecr e1) _ =>
      ewrap (Ctyping.epostdecr (← convertLvalueFuel fuel env e1))

  | .mk (.EBinop .Oassign e1 e2 _) _ =>
      let e1' ← convertLvalueFuel fuel env e1
      let e2' ← convertExprFuel fuel env e2
      if Cutil.is_composite_type env e1.etyp
          && (Cutil.attributes_of_type env e1.etyp).contains .AVolatile then
        warning .Unnamed
          "assignment to an lvalue of volatile composite type, the 'volatile' qualifier is ignored"
      if Cutil.is_composite_type env e2.etyp
          && (Cutil.attributes_of_type env e2.etyp).contains .AVolatile then
        warning .Unnamed
          "assignment of a value of volatile composite type, the 'volatile' qualifier is ignored"
      check_volatile_bitfield env e1
      ewrap (Ctyping.eassign e1' e2')
  | .mk (.EBinop .Ocomma e1 e2 _) _ =>
      let e2' ← convertExprFuel fuel env e2
      let e1' ← convertExprFuel fuel env e1
      ewrap (Ctyping.ecomma e1' e2')
  | .mk (.EBinop .Ologand e1 e2 _) _ =>
      let e2' ← convertExprFuel fuel env e2
      let e1' ← convertExprFuel fuel env e1
      ewrap (Ctyping.eseqand e1' e2')
  | .mk (.EBinop .Ologor e1 e2 _) _ =>
      let e2' ← convertExprFuel fuel env e2
      let e1' ← convertExprFuel fuel env e1
      ewrap (Ctyping.eseqor e1' e2')
  | .mk (.EBinop op e1 e2 _) _ =>
      match convertBinaryOp op, convertBinaryAssignOp op with
      | some op', _ =>
          let e2' ← convertExprFuel fuel env e2
          let e1' ← convertExprFuel fuel env e1
          ewrap (Ctyping.ebinop op' e1' e2')
      | _, some op' =>
          let e1' ← convertLvalueFuel fuel env e1
          let e2' ← convertExprFuel fuel env e2
          check_volatile_bitfield env e1
          ewrap (Ctyping.eassignop op' e1' e2')
      | _, _ =>
          -- `assert false` (`C.Oindex` is handled as an lvalue above)
          error "illegal binary operator"
          pure ezero

  | .mk (.EConditional e1 e2 e3) _ =>
      let e3' ← convertExprFuel fuel env e3
      let e2' ← convertExprFuel fuel env e2
      let e1' ← convertExprFuel fuel env e1
      ewrap (Ctyping.econdition e1' e2' e3')
  | .mk (.ECast ty1 e1) _ =>
      let e1' ← convertExprFuel fuel env e1
      let ty1' ← convertTyp env ty1
      ewrap (Ctyping.ecast ty1' e1')
  | .mk (.ECompound _ _) _ =>
      unsupported "compound literals"
      pure ezero

  | .mk (.ECall fn args) _ => convertCallFuel fuel env e fn args

/-- The `C.ECall` cases of `C2C.convertExpr` that are not one of the
    specially-treated built-in functions. -/
private def convertCallDefaultFuel (fuel : Nat) (env : Env.t) (e fn : C.exp)
    (args : List C.exp) : C2CM expr :=
  match fuel with
| 0 => fatal_error "internal error: exhausted expression-conversion fuel"
| fuel + 1 => do
  match projFunTypeIn (← get).attributeRegistry env fn.etyp with
  | none => error "wrong type for function part of a call"
  | some (_tres, targs, va) =>
      if targs.isNone && !(← getFlags).option_funprototyped then
        unsupported "call to unprototyped function (consider adding option [-funprototyped])"
      if va && !(← getFlags).option_fvararg_calls then
        unsupported "call to variable-argument function (consider adding option [-fvararg-calls])"
  checkResultType env e.etyp
  args.forM fun arg => checkArgumentType env arg.etyp
  let args' ← convertExprListFuel fuel env args
  let fn' ← convertExprFuel fuel env fn
  ewrap (Ctyping.ecall fn' args')

/-- The `C.ECall` cases of `C2C.convertExpr`: the built-in functions that
    are expanded here, then the general case. -/
private def convertCallFuel (fuel : Nat) (env : Env.t) (e fn : C.exp)
    (args : List C.exp) : C2CM expr :=
  match fuel with
| 0 => fatal_error "internal error: exhausted expression-conversion fuel"
| fuel + 1 => do
  match fn, args with
  | .mk (.EVar ⟨"__builtin_debug", _⟩) _, args =>
      if args.length < 2 then
        error "too few arguments to function call, expected at least 2, have 0"
        pure ezero
      else
        let (kind, args1) ←
          match args with
          | .mk (.EConst (.CInt n _ _)) _ :: rem =>
              if n != 0 then pure (n, rem) else do
                error "argument 1 of '__builtin_debug' must be a non-zero constant"
                pure ((1 : Int), rem)
          | _ :: rem => do
              error "argument 1 of '__builtin_debug' must be a non-zero constant"
              pure ((1 : Int), rem)
          | [] => pure ((1 : Int), [])   -- caught earlier
        let (text, args2) ←
          match args1 with
          | .mk (.EConst (.CStr txt)) _ :: rem => pure (txt, rem)
          | .mk (.EVar id) _ :: rem => pure (id.name, rem)
          | _ :: rem => do
              error "argument 2 of '__builtin_debug' must be either a string literal or a variable"
              pure ("", rem)
          | [] => pure ("", [])          -- caught earlier
        let targs2 ← convertTypAnnotArgs env args2
        let txt' ← intern_string text
        let args2' ← convertExprListFuel fuel env args2
        let ty ← convertTyp env e.etyp
        pure (.Ebuiltin (.EF_debug (Pos.ofNat kind.toNat) txt'
                           (targs2.map typ_of_type)) targs2 args2' ty)

  | .mk (.EVar ⟨"__builtin_annot", _⟩) _,
      .mk (.EConst (.CStr txt)) _ :: args1 =>
      let targs1 ← convertTypAnnotArgs env args1
      let args1' ← convertExprListFuel fuel env args1
      let ty ← convertTyp env e.etyp
      pure (.Ebuiltin (.EF_annot (Pos.ofNat 1) txt (targs1.map typ_of_type))
              targs1 args1' ty)
  | .mk (.EVar ⟨"__builtin_annot", _⟩) _, _ =>
      error "argument 1 of '__builtin_annot' must be a string literal"
      pure ezero

  | .mk (.EVar ⟨"__builtin_annot_intval", _⟩) _,
      [.mk (.EConst (.CStr txt)) _, arg] =>
      let targ ← convertTyp env (Cutil.default_argument_conversion env arg.etyp)
      let args' ← convertExprListFuel fuel env [arg]
      let ty ← convertTyp env e.etyp
      pure (.Ebuiltin (.EF_annot_val (Pos.ofNat 1) txt (typ_of_type targ))
              [targ] args' ty)
  | .mk (.EVar ⟨"__builtin_annot_intval", _⟩) _, _ =>
      error "argument 1 of '__builtin_annot_intval' must be a string literal"
      pure ezero

  | .mk (.EVar ⟨"__builtin_ais_annot", _⟩) _,
      .mk (.EConst (.CStr txt)) _ :: args1 =>
      if !elf_target then convertCallDefaultFuel fuel env e fn args else
      let st ← get
      reportAisDiagnostics
        (AisAnnot.validate_ais_annot env st.currentLocation txt args1).diagnostics
      let (file, line) := st.currentLocation
      let loc_string := s!"# file:{file} line:{line} function:{st.currentFunction}\n"
      let targs1 ← convertTypAnnotArgs env args1
      let args1' ← convertExprListFuel fuel env args1
      let ty ← convertTyp env e.etyp
      pure (.Ebuiltin
              (.EF_annot (Pos.ofNat 2) (loc_string ++ txt)
                 (targs1.map typ_of_type)) targs1 args1' ty)
  | .mk (.EVar ⟨"__builtin_ais_annot", _⟩) _, _ =>
      if !elf_target then convertCallDefaultFuel fuel env e fn args else do
      error "argument 1 of '__builtin_ais_annot' must be a string literal"
      pure ezero

  | .mk (.EVar ⟨"__builtin_memcpy_aligned", _⟩) _, args =>
      make_builtin_memcpy (← convertExprListFuel fuel env args)

  | .mk (.EVar ⟨"__builtin_fabs", _⟩) _, [arg] =>
      ewrap (Ctyping.eunop .Oabsfloat (← convertExprFuel fuel env arg))

  | .mk (.EVar ⟨"__builtin_va_start", _⟩) _, [arg] =>
      let fn' ← convertExprFuel fuel env fn
      let arg' ← va_list_ptr (← convertExprFuel fuel env arg)
      let ty ← convertTyp env e.etyp
      pure (.Ecall fn' (.Econs arg' .Enil) ty)

  | .mk (.EVar ⟨"__builtin_va_arg", _⟩) _, [arg1, _arg2] =>
      let ty ← convertTyp env e.etyp
      make_builtin_va_arg ty (← convertExprFuel fuel env arg1)

  | .mk (.EVar ⟨"__builtin_va_end", _⟩) _, [arg] =>
      return .Ecast (← convertExprFuel fuel env arg) .Tvoid

  | .mk (.EVar ⟨"__builtin_va_copy", _⟩) _, [arg1, arg2] =>
      let dst ← convertExprFuel fuel env arg1
      let src ← convertExprFuel fuel env arg2
      let dst' ← va_list_ptr dst
      let src' ← va_list_ptr src
      pure (.Ebuiltin (.EF_memcpy (Int.ofNat CBuiltins.size_va_list) 4)
              [.Tpointer .Tvoid noattr, .Tpointer .Tvoid noattr]
              (.Econs dst' (.Econs src' .Enil)) .Tvoid)

  | .mk (.EVar ⟨"__builtin_sel", _⟩) _, [arg1, arg2, arg3] =>
      let arg3' ← convertExprFuel fuel env arg3
      let arg2' ← convertExprFuel fuel env arg2
      let arg1' ← convertExprFuel fuel env arg1
      ewrap (Ctyping.eselection arg1' arg2' arg3')

  | .mk (.EVar ⟨"__builtin_expect", _⟩) _, [arg1, _arg2] =>
      convertExprFuel fuel env arg1

  | .mk (.EVar ⟨"printf", _⟩) _, args =>
      if !(← getFlags).option_interp then convertCallDefaultFuel fuel env e fn args else
      let targs ← convertTypArgs env [] args
      let tres ← convertTyp env e.etyp
      let sg := signature_of_type targs tres
                  { cc_vararg := some 1, cc_unproto := false, cc_structret := false }
      let args' ← convertExprListFuel fuel env args
      pure (.Ebuiltin (.EF_external "printf" sg) targs args' tres)

  | _, _ => convertCallDefaultFuel fuel env e fn args

/-- `C2C.convertLvalue`. -/
private def convertLvalueFuel (fuel : Nat) (env : Env.t) (e : C.exp) :
    C2CM expr :=
  match fuel with
| 0 => fatal_error "internal error: exhausted expression-conversion fuel"
| fuel + 1 => do
  match e with
  | .mk (.EVar id) _ =>
      return .Evar (← intern_string id.name) (← convertTyp env e.etyp)
  | .mk (.EUnop .Oderef e1) _ =>
      ewrap (Ctyping.ederef (← convertExprFuel fuel env e1))
  | .mk (.EUnop (.Odot id) e1) _ =>
      let e1' ← convertExprFuel fuel env e1
      let id' ← intern_string id
      ewrap (Ctyping.efield (← getCompEnv) e1' id')
  | .mk (.EUnop (.Oarrow id) e1) _ =>
      let e1' ← convertExprFuel fuel env e1
      let e2' ← ewrap (Ctyping.ederef e1')
      let e3' ← ewrap (Ctyping.evalof e2')
      let id' ← intern_string id
      ewrap (Ctyping.efield (← getCompEnv) e3' id')
  | .mk (.EBinop .Oindex e1 e2 _) _ =>
      let e1' ← convertExprFuel fuel env e1
      let e2' ← convertExprFuel fuel env e2
      let e3' ← ewrap (Ctyping.ebinop .Oadd e1' e2')
      ewrap (Ctyping.ederef e3')
  | .mk (.EConst (.CStr s)) _ =>
      let ty := typeStringLiteral s
      return .Evar (← name_for_string_literal s) ty
  | .mk (.EConst (.CWStr s ik)) _ =>
      let ty := typeWideStringLiteral s ik
      return .Evar (← name_for_wide_string_literal s ik) ty
  | _ =>
      error "illegal lvalue"
      pure ezero

/-- `C2C.convertExprList`. -/
private def convertExprListFuel : Nat → Env.t → List C.exp → C2CM exprlist
  | 0, _, _ => fatal_error "internal error: exhausted expression-conversion fuel"
  | _ + 1, _, [] => pure .Enil
  | fuel + 1, env, e1 :: el' => do
      let rest ← convertExprListFuel fuel env el'
      return .Econs (← convertExprFuel fuel env e1) rest

end

/- Eight fuel steps per counted node covers the dispatcher transitions
   (`convertExpr` → lvalue/call/default/list) as well as structural descent.
   Consequently these wrappers cannot exhaust fuel on any finite `C.exp`; the
   fallback above only protects malformed direct calls to the private workers. -/
private def expressionFuel (nodes : Nat) : Nat := 8 * nodes + 8

/-- `C2C.convertExpr`. -/
def convertExpr (env : Env.t) (e : C.exp) : C2CM expr :=
  convertExprFuel (expressionFuel (expNodes e)) env e

/-- Proof interface for reasoning about the actual private expression
    worker at every sufficient recursion budget. The public translator
    keeps its existing size-derived budget and all runtime checks. -/
abbrev Proof.exprWorker := convertExprFuel

/-- The node count used by `convertExpr`. -/
abbrev Proof.exprNodes := expNodes

theorem Proof.convertExpr_eq (env : Env.t) (e : C.exp) :
    convertExpr env e = exprWorker (8 * exprNodes e + 8) env e := rfl

/-- The general `C.ECall` conversion. -/
def convertCallDefault (env : Env.t) (e fn : C.exp) (args : List C.exp) :
    C2CM expr :=
  convertCallDefaultFuel
    (expressionFuel (expNodes fn + expListNodes args)) env e fn args

/-- The special and general `C.ECall` conversion. -/
def convertCall (env : Env.t) (e fn : C.exp) (args : List C.exp) : C2CM expr :=
  convertCallFuel (expressionFuel (expNodes fn + expListNodes args)) env e fn args

/-- `C2C.convertLvalue`. -/
def convertLvalue (env : Env.t) (e : C.exp) : C2CM expr :=
  convertLvalueFuel (expressionFuel (expNodes e)) env e

/-- `C2C.convertExprList`. -/
def convertExprList (env : Env.t) (es : List C.exp) : C2CM exprlist :=
  convertExprListFuel (expressionFuel (expListNodes es)) env es

/-! ### Extended assembly -/

/-- `C2C.convertAsm`: lower a GCC extended `asm` statement (already
    normalized by `LCC.Cparser.ExtendedAsm.transf_asm`) to an `EF_inline_asm`
    builtin call, plus an assignment to the output operand if there is one. -/
def convertAsm (loc : location) (env : Env.t) (txt : String)
    (outputs inputs : List C.asm_operand) (clobber : List String) : C2CM expr := do
  let (txt', output', inputs') ←
    ExtendedAsm.transf_asm loc env txt outputs inputs clobber
  let clobber' := clobber.map String.toUpper
  let ty_res : C.typ :=
    match output' with
    | none => .TVoid []
    | some e => e.etyp
  -- Build the `Ebuiltin` expression
  let tinputs ← convertTypAnnotArgs env inputs'
  let toutput ← convertTyp env ty_res
  let inputs'' ← convertExprList env inputs'
  let e : expr :=
    .Ebuiltin (.EF_inline_asm txt' (signature_of_type tinputs toutput cc_default)
                 clobber')
      tinputs inputs'' toutput
  -- Add an assignment to the output, if any
  match output' with
  | none => pure e
  | some lhs => return .Eassign (← convertLvalue env lhs) e (typeof e)

/-! ### Statements -/

/-- `C2C.swrap`. -/
def swrap : Res statement → C2CM statement
  | .ok s => pure s
  | .error msg => do
      error s!"retyping error: {← string_of_errmsg msg}"
      pure .Sskip

mutual

/-- Executable size measure for statement and switch conversion.  Nested
    blocks are leaves because this pass rejects them before descending. -/
private def stmtNodes : C.stmt → Nat
  | .mk desc _ => stmtDescNodes desc + 1

private def stmtDescNodes : C.stmt_desc → Nat
  | .Sseq s1 s2 | .Sif _ s1 s2 => stmtNodes s1 + stmtNodes s2 + 1
  | .Swhile _ s | .Sdowhile s _ | .Sswitch _ s | .Slabeled _ s =>
      stmtNodes s + 1
  | .Sfor s1 _ s2 s3 => stmtNodes s1 + stmtNodes s2 + stmtNodes s3 + 1
  | _ => 1

end

private theorem stmtNodes_pos (s : C.stmt) : 0 < stmtNodes s := by
  rcases s with ⟨desc, loc⟩
  cases desc <;> simp [stmtNodes, stmtDescNodes] <;> omega

mutual

/-- `C2C.convertStmt`. -/
def convertStmt (env : Env.t) (s : C.stmt) : C2CM statement := do
  updateLoc s.sloc
  match s with
  | .mk .Sskip _ => pure .Sskip
  | .mk (.Sdo e) _ => swrap (Ctyping.sdo (← convertExpr env e))
  | .mk (.Sseq s1 s2) _ =>
      let s1' ← convertStmt env s1
      let s2' ← convertStmt env s2
      pure (.Ssequence s1' s2')
  | .mk (.Sif e s1 s2) _ =>
      let te ← convertExpr env e
      let s2' ← convertStmt env s2
      let s1' ← convertStmt env s1
      swrap (Ctyping.sifthenelse te s1' s2')
  | .mk (.Swhile e s1) _ =>
      let te ← convertExpr env e
      swrap (Ctyping.swhile te (← convertStmt env s1))
  | .mk (.Sdowhile s1 e) _ =>
      let te ← convertExpr env e
      swrap (Ctyping.sdowhile te (← convertStmt env s1))
  | .mk (.Sfor s1 e s2 s3) _ =>
      let te ← convertExpr env e
      let s3' ← convertStmt env s3
      let s2' ← convertStmt env s2
      let s1' ← convertStmt env s1
      swrap (Ctyping.sfor s1' te s2' s3')
  | .mk .Sbreak _ => pure .Sbreak
  | .mk .Scontinue _ => pure .Scontinue
  | .mk (.Sswitch e s1) _ =>
      let te ← convertExpr env e
      let sl ← convertSwitch env (is_int64 env e.etyp) s1
      swrap (Ctyping.sswitch te sl)
  | .mk (.Slabeled (.Slabel lbl) s1) _ =>
      let s1' ← convertStmt env s1
      return .Slabel (← intern_string lbl) s1'
  | .mk (.Slabeled (.Scase _ _) _) _ =>
      unsupported "'case' statement not in 'switch' statement"
      pure .Sskip
  | .mk (.Slabeled .Sdefault _) _ =>
      unsupported "'default' statement not in 'switch' statement"
      pure .Sskip
  | .mk (.Sgoto lbl) _ => return .Sgoto (← intern_string lbl)
  | .mk (.Sreturn none) _ => pure (.Sreturn none)
  | .mk (.Sreturn (some e)) _ => return .Sreturn (some (← convertExpr env e))
  | .mk (.Sblock _) _ =>
      unsupported "nested blocks"
      pure .Sskip
  | .mk (.Sdecl _) _ =>
      unsupported "inner declarations"
      pure .Sskip
  | .mk (.Sasm _attrs txt outputs inputs clobber) _ =>
      if !(← getFlags).option_finline_asm then
        unsupported "inline 'asm' statement (consider adding option [-finline-asm])"
      return .Sdo (← convertAsm s.sloc env txt outputs inputs clobber)
termination_by (stmtNodes s, 0)
decreasing_by
  all_goals
    try have hs1 := stmtNodes_pos s1
    try have hs2 := stmtNodes_pos s2
    try have hs3 := stmtNodes_pos s3
    simp_all [stmtNodes, stmtDescNodes]
    exact Prod.Lex.left _ _ (by omega)

/-- `C2C.convertSwitch`.  The OCaml `assert false` (the body of a `switch`
    is not a sequence of labeled statements, which `SwitchNorm` guarantees)
    is reported as an error. -/
def convertSwitch (env : Env.t) (is_64 : Bool) (s : C.stmt) :
    C2CM labeled_statements := do
  match s with
  | .mk .Sskip _ => pure .LSnil
  | .mk (.Slabeled lbl s1) _ => convertSwitchCase env is_64 lbl s1 .LSnil
  | .mk (.Sseq (.mk (.Slabeled lbl s1) _) rem) _ =>
      convertSwitchCase env is_64 lbl s1 (← convertSwitch env is_64 rem)
  | _ =>
      error "ill-formed 'switch' statement"
      pure .LSnil
termination_by (stmtNodes s, 0)
decreasing_by
  all_goals
    try have hs1 := stmtNodes_pos s1
    try have hrem := stmtNodes_pos rem
    simp_all [stmtNodes, stmtDescNodes]
    exact Prod.Lex.left _ _ (by omega)

/-- `C2C.convertSwitchCase`. -/
def convertSwitchCase (env : Env.t) (is_64 : Bool) (lbl : C.slabel)
    (s : C.stmt) (k : labeled_statements) : C2CM labeled_statements := do
  let lbl' : Option Int ←
    match lbl with
    | .Sdefault => pure none
    | .Scase _ v =>
        pure (some (if is_64 then I64.unsigned (I64.repr v)
                    else I32.unsigned (I32.repr v)))
    | .Slabel _ => do
        -- `assert false`
        error "ill-formed 'switch' statement"
        pure none
  return .LScons lbl' (← convertStmt env s) k
termination_by (stmtNodes s, 1)
decreasing_by
  exact Prod.Lex.right _ (by omega)

end

/-! ### Function definitions -/

/-- The type of the CompCert C global definitions produced here. -/
abbrev globdef := Globdef Csyntax.fundef Ctypes.type

/-- `C2C.convertFundef`. -/
def convertFundef (loc : location) (env : Env.t) (fd : C.fundef) :
    C2CM (Ident × globdef) := do
  checkFunctionType env fd.fd_ret (some fd.fd_params)
  updateFunction fd.fd_name.name
  if fd.fd_vararg && !(← getFlags).option_fvararg_calls then
    unsupported "variable-argument function (consider adding option [-fvararg-calls])"
  let ret ← convertTyp env fd.fd_ret
  let params ← fd.fd_params.mapM fun (id, ty) => do
    let id' ← intern_string id.name
    DebugCallbacks.atom_parameter fd.fd_name id id'
    return (id', ← convertTyp env ty)
  let vars ← fd.fd_locals.mapM fun d => do
    if d.sto == .Storage_extern || d.sto == .Storage_static then
      unsupported "'static' or 'extern' local variable"
    if d.init.isSome then
      unsupported "initialized local variable"
    let id' ← intern_string d.id.name
    DebugCallbacks.atom_local_variable d.id id'
    return (id', ← convertTyp env d.ty)
  let body' ← convertStmt env fd.fd_body
  let id' ← intern_string fd.fd_name.name
  let noinline :=
    !(Cutil.find_custom_attributes ["noinline", "__noinline__"] fd.fd_attrib).isEmpty
  let inline : InlineStatus :=
    if noinline || fd.fd_vararg then    -- PR#15
      .Noinline
    else if fd.fd_inline then
      .Inline
    else
      .No_specifier
  DebugCallbacks.atom_global fd.fd_name id'
  let sections := (← get).sections
  add_decl_atom id'
    { a_storage := fd.fd_storage
      a_defined := true
      a_alignment := none
      a_size := none
      -- the OCaml `assert false` of `Sections.for_function` becomes `[]`
      a_sections := (Sections.for_function sections id' fd.fd_attrib).getD []
      a_access := .Access_default
      a_inline := inline
      a_literal := .No_literal
      a_loc := loc }
  pure (id', .Gfun (.Internal
    { fn_return := ret
      fn_callconv :=
        convertCallconv fd.fd_ret (some fd.fd_params) fd.fd_vararg fd.fd_attrib
      fn_params := params
      fn_vars := vars
      fn_body := body' }))

/-! ### External function declaration -/

/-- `C2C.re_builtin`, as a prefix test. -/
def re_builtin (name : String) : Bool := "__builtin_".isPrefixOf name

/-- `C2C.convertFundecl`. -/
def convertFundecl (env : Env.t) (d : C.decl) : C2CM (Ident × globdef) := do
  let (args, res, cconv) ←
    match ← convertTyp env d.ty with
    | .Tfunction args res cconv => pure (args, res, cconv)
    | _ => do
        -- `assert false`
        error "function declaration with a non-function type"
        pure ([], Ctypes.type.Tvoid, cc_default)
  let name := d.id.name
  let id' ← intern_string name
  let sg := signature_of_type args res cconv
  let ef : ExternalFunction :=
    if name == "malloc" then .EF_malloc else
    if name == "free" then .EF_free else
    if re_builtin name && builtins.builtin_functions.any (·.1 == name)
    then .EF_builtin name sg
    else .EF_external name sg
  pure (id', .Gfun (.External ef args res cconv))

/-! ### Initializers -/

mutual

/-- Executable size measures for structurally recursive initializer
    conversion.  Expressions are handled by the separate expression measure. -/
private def initNodes : C.init → Nat
  | .Init_single _ => 1
  | .Init_array il => initListNodes il + 1
  | .Init_struct _ flds => fieldInitListNodes flds + 1
  | .Init_union _ _ i => initNodes i + 1

private def initListNodes : List C.init → Nat
  | [] => 1
  | i :: il => initNodes i + initListNodes il + 1

private def fieldInitListNodes : List (C.field × C.init) → Nat
  | [] => 1
  | (_, i) :: flds => initNodes i + fieldInitListNodes flds + 1

end

mutual

/-- `C2C.convertInit`. -/
def convertInit (env : Env.t) (i : C.init) :
    C2CM Initializers.initializer := do
  match i with
  | .Init_single e => return .Init_single (← convertExpr env e)
  | .Init_array il =>
      return .Init_array (← convertInitListReverse env il .Init_nil)
  | .Init_struct _ flds =>
      return .Init_struct (← convertFieldInitListReverse env flds .Init_nil)
  | .Init_union _ fld i =>
      let i' ← convertInit env i
      return .Init_union (← intern_string fld.fld_name) i'
termination_by initNodes i
decreasing_by
  all_goals simp_all [initNodes] <;> omega

/-- `C2C.convertInitList`. -/
def convertInitList (env : Env.t) (il : List C.init)
    (accu : Initializers.initializer_list) : C2CM Initializers.initializer_list := do
  match il with
  | [] => pure accu
  | i :: il' => convertInitList env il' (.Init_cons (← convertInit env i) accu)
termination_by initListNodes il
decreasing_by
  all_goals simp_all [initListNodes] <;> omega

/-- Convert an initializer list from right to left while preserving its order
    in the result.  This is the structurally recursive form of the OCaml
    `convertInitList (List.rev il) Init_nil`, including its state-effect order. -/
private def convertInitListReverse (env : Env.t) (il : List C.init)
    (accu : Initializers.initializer_list) : C2CM Initializers.initializer_list := do
  match il with
  | [] => pure accu
  | i :: il' =>
      let rest ← convertInitListReverse env il' accu
      return .Init_cons (← convertInit env i) rest
termination_by initListNodes il
decreasing_by
  all_goals simp_all [initListNodes] <;> omega

/-- Struct-field counterpart of `convertInitListReverse`; it avoids building
    the intermediate `List.rev_map snd` while retaining OCaml evaluation order. -/
private def convertFieldInitListReverse (env : Env.t)
    (flds : List (C.field × C.init))
    (accu : Initializers.initializer_list) : C2CM Initializers.initializer_list := do
  match flds with
  | [] => pure accu
  | (_, i) :: flds' =>
      let rest ← convertFieldInitListReverse env flds' accu
      return .Init_cons (← convertInit env i) rest
termination_by fieldInitListNodes flds
decreasing_by
  all_goals simp_all [fieldInitListNodes] <;> omega

end

/-- `C2C.convertInitializer`. -/
def convertInitializer (env : Env.t) (ty : C.typ) (i : C.init) :
    C2CM (List InitData) := do
  let ce ← getCompEnv
  let ty' ← convertTyp env ty
  let i' ← convertInit env i
  match Initializers.transl_init ce ty' i' with
  | .ok init => pure init
  | .error msg =>
      error s!"initializer element is not a compile-time constant ({← string_of_errmsg msg})"
      pure []

/-! ### Global variables -/

/-- `C2C.convertGlobvar`. -/
def convertGlobvar (loc : location) (env : Env.t) (d : C.decl) :
    C2CM (Ident × globdef) := do
  let sto := d.sto
  let ty := d.ty
  let optinit := d.init
  let id' ← intern_string d.id.name
  DebugCallbacks.atom_global d.id id'
  let ty' ← convertTyp env ty
  let ce ← getCompEnv
  let sz := Ctypes.sizeof ce ty'
  let al := max (Ctypes.alignof ce ty') (min_safe_alignment sz)
  let attr := Cutil.attributes_of_type env ty
  let init' ← match optinit with
    | none => pure (if sto == .Storage_extern then [] else [InitData.Init_space sz])
    | some i => convertInitializer env ty i
  let initialized : Sections.Initialized :=
    if optinit.isNone then .Uninit
    else if init'.any (fun | .Init_addrof _ _ => true | _ => false) then .Init_reloc
    else .Init
  -- the OCaml `Sections.for_variable` reads the attributes and the size out
  -- of `env` and `ty`; here they are arguments.  Its `assert false` becomes
  -- "no section".
  let (section', access) :=
    match Sections.for_variable (← getFlags) (← get).sections id' attr
            (Cutil.sizeof env ty) initialized with
    | some (sec, acc) => ([sec], acc)
    | none => ([], Sections.AccessMode.Access_default)
  if sz > 0xFFFFFFFF then
    error s!"'{d.id.name}' is too big ({sz} bytes)"
  if sto != .Storage_extern && Cutil.incomplete_type env ty then
    error s!"'{d.id.name}' has incomplete type"
  add_decl_atom id'
    { a_storage := sto
      a_defined := optinit.isSome
      a_alignment := some al.toNat
      a_size := some sz
      a_sections := section'
      a_access := access
      a_inline := .No_specifier
      a_literal := .No_literal
      a_loc := loc }
  let volatile := attr.contains .AVolatile
  let readonly := attr.contains .AConst && !volatile
  pure (id', .Gvar { gvar_info := ty', gvar_init := init',
                     gvar_readonly := readonly, gvar_volatile := volatile })

/-! ### Global declarations -/

/-- `C2C.convertGlobdecls`: convert a list of global declarations.  The
    result is a list of CompCert C global declarations (functions +
    variables).  The OCaml `!process_pragma_hook` is the explicit `hook`
    argument. -/
def convertGlobdecls (hook : PragmaHook) (env : Env.t)
    (res : List (Ident × globdef)) (gl : C.program) :
    C2CM (List (Ident × globdef)) := do
  match gl with
  | [] => pure res.reverse
  | g :: gl' =>
      updateLoc g.gloc
      match g.gdesc with
      | .Gdecl d =>
          -- Functions become external declarations.
          -- Other types become variable declarations.
          match Cutil.unroll env d.ty with
          | .TFun _tres targs _va _a =>
              if targs.isNone then
                warning .Unnamed
                  s!"'{d.id.name}' is declared without a function prototype"
              convertGlobdecls hook env ((← convertFundecl env d) :: res) gl'
          | _ =>
              convertGlobdecls hook env ((← convertGlobvar g.gloc env d) :: res) gl'
      | .Gfundef fd =>
          convertGlobdecls hook env ((← convertFundef g.gloc env fd) :: res) gl'
      | .Gcompositedecl .. | .Gcompositedef .. | .Gtypedef .. | .Genumdef .. =>
          -- Composites are treated in a separate pass, typedefs are
          -- unrolled, and enum tags are folded.  So we just skip their
          -- declarations.
          convertGlobdecls hook env res gl'
      | .Gpragma s =>
          if !(← hook s) then
            warning .Unknown_pragmas "unknown pragma ignored"
          convertGlobdecls hook env res gl'

/-- `C2C.convertCompositedefs`: convert struct and union declarations.  The
    result is a list of CompCert C composite declarations. -/
def convertCompositedefs (env : Env.t) (res : List composite_definition)
    (gl : C.program) : C2CM (List composite_definition) := do
  match gl with
  | [] => pure res.reverse
  | g :: gl' =>
      updateLoc g.gloc
      match g.gdesc with
      | .Gcompositedef su id a m =>
          convertCompositedefs env ((← convertCompositedef env su id a m) :: res) gl'
      | _ => convertCompositedefs env res gl'

/-! ### Helper functions (for varargs and for int64 arithmetic) -/

/-- `C2C.helper_functions`. -/
def helper_functions : List (String × Ctypes.type × List Ctypes.type) := [
  ("__compcert_va_int32", .Tint .I32 .Unsigned noattr, [.Tpointer .Tvoid noattr]),
  ("__compcert_va_int64", .Tlong .Unsigned noattr, [.Tpointer .Tvoid noattr]),
  ("__compcert_va_float64", .Tfloat .F64 noattr, [.Tpointer .Tvoid noattr]),
  ("__compcert_va_composite", .Tpointer .Tvoid noattr,
     [.Tpointer .Tvoid noattr, convertIkind (Cutil.size_t_ikind ()) noattr]),
  ("__compcert_i64_dtos", .Tlong .Signed noattr, [.Tfloat .F64 noattr]),
  ("__compcert_i64_dtou", .Tlong .Unsigned noattr, [.Tfloat .F64 noattr]),
  ("__compcert_i64_stod", .Tfloat .F64 noattr, [.Tlong .Signed noattr]),
  ("__compcert_i64_utod", .Tfloat .F64 noattr, [.Tlong .Unsigned noattr]),
  ("__compcert_i64_stof", .Tfloat .F32 noattr, [.Tlong .Signed noattr]),
  ("__compcert_i64_utof", .Tfloat .F32 noattr, [.Tlong .Unsigned noattr]),
  ("__compcert_i64_sdiv", .Tlong .Signed noattr,
     [.Tlong .Signed noattr, .Tlong .Signed noattr]),
  ("__compcert_i64_udiv", .Tlong .Unsigned noattr,
     [.Tlong .Unsigned noattr, .Tlong .Unsigned noattr]),
  ("__compcert_i64_smod", .Tlong .Signed noattr,
     [.Tlong .Signed noattr, .Tlong .Signed noattr]),
  ("__compcert_i64_umod", .Tlong .Unsigned noattr,
     [.Tlong .Unsigned noattr, .Tlong .Unsigned noattr]),
  ("__compcert_i64_shl", .Tlong .Signed noattr,
     [.Tlong .Signed noattr, .Tint .I32 .Signed noattr]),
  ("__compcert_i64_shr", .Tlong .Unsigned noattr,
     [.Tlong .Unsigned noattr, .Tint .I32 .Signed noattr]),
  ("__compcert_i64_sar", .Tlong .Signed noattr,
     [.Tlong .Signed noattr, .Tint .I32 .Signed noattr]),
  ("__compcert_i64_smulh", .Tlong .Signed noattr,
     [.Tlong .Signed noattr, .Tlong .Signed noattr]),
  ("__compcert_i64_umulh", .Tlong .Unsigned noattr,
     [.Tlong .Unsigned noattr, .Tlong .Unsigned noattr]) ]

/-- `C2C.helper_function_declaration`. -/
def helper_function_declaration :
    String × Ctypes.type × List Ctypes.type → C2CM (Ident × globdef)
  | (name, tyres, tyargs) => do
      let ef : ExternalFunction :=
        .EF_runtime name (signature_of_type tyargs tyres cc_default)
      return ((← intern_string name), .Gfun (.External ef tyargs tyres cc_default))

/-- `C2C.add_helper_functions`. -/
def add_helper_functions (globs : List (Ident × globdef)) :
    C2CM (List (Ident × globdef)) := do
  return (← helper_functions.mapM helper_function_declaration) ++ globs

/-! ### Environment of typedefs, structs, unions and enums -/

/-- `C2C.translEnv`. -/
def translEnv (env : Env.t) : C.program → Env.t
  | [] => env
  | g :: gl =>
      let env' :=
        match g.gdesc with
        | .Gcompositedecl su id attr =>
            Env.add_composite env id (Cutil.composite_info_decl su attr)
        | .Gcompositedef su id attr fld =>
            Env.add_composite env id (Cutil.composite_info_def env su attr fld)
        | .Gtypedef id ty => Env.add_typedef env id ty
        | .Genumdef id attr members =>
            Env.add_enum env id { ei_members := members, ei_attr := attr }
        | _ => env
      translEnv env' gl

/-! ### Elimination of multiple declarations of globals -/

/-- `C2C.IdentSet`. -/
abbrev IdentSet := Std.HashSet C.ident

/-- `C2C.cleanupGlobals`. -/
def cleanupGlobals (p : C.program) : C2CM C.program := do
  -- First pass: determine what is defined
  let mut strong : IdentSet := {}   -- def functions or variables with inits
  let mut weak : IdentSet := {}     -- variables without inits
  let mut extern : IdentSet := {}   -- extern decls (never read back, as in the OCaml)
  for g in p do
    updateLoc g.gloc
    match g.gdesc with
    | .Gfundef fd =>
        if strong.contains fd.fd_name then
          error s!"multiple definitions of {fd.fd_name.name}"
        strong := strong.insert fd.fd_name
    | .Gdecl d =>
        match d.sto, d.init with
        | .Storage_extern, _ => extern := extern.insert d.id
        | _, some _ =>
            if strong.contains d.id then
              error s!"multiple definitions of {d.id.name}"
            strong := strong.insert d.id
        | _, none => weak := weak.insert d.id
    | _ => pure ()
  let _ := extern
  -- Second pass: keep the "best" definition for each identifier
  let mut defs : IdentSet := {}
  let mut accu : C.program := []
  for g in p.reverse do
    updateLoc g.gloc
    match g.gdesc with
    | .Gdecl d =>
        let better_def_exists :=
          if d.sto == .Storage_extern then
            strong.contains d.id || weak.contains d.id
          else if d.init.isNone then
            strong.contains d.id
          else
            false
        if defs.contains d.id || better_def_exists then
          pure ()
        else
          defs := defs.insert d.id
          accu := g :: accu
    | .Gfundef fd =>
        defs := defs.insert fd.fd_name
        accu := g :: accu
    | _ =>
        accu := g :: accu
  pure accu

/-! ### The list of public (non-static) names -/

/-- `C2C.public_globals`. -/
def public_globals (atoms : AtomTable) (gl : List (Ident × globdef)) : List Ident :=
  gl.foldl (fun accu (id, _) => if atom_is_static atoms id then accu else id :: accu) []

/-! ### Completing struct-member debug locations -/

/-- `C2C.debug_set_struct_mem_ofs`.  `Ctypes.layout_struct` reports a
    little-endian bit position from the least-significant end of the storage
    unit.  The debug format expects the target-dependent position used by the
    OCaml callback, so the x86 configuration reverses that position. -/
def debug_set_struct_mem_ofs (sid : Ident)
    (layout : Ident × Int × Ctypes.bitfield) : C2CM Unit := do
  let (id, byteOfs, bits) := layout
  match bits with
  | .Full =>
      DebugCallbacks.set_member_offset sid id byteOfs
  | .Bits sz _ bitPos width =>
      let storageBits := Ctypes.bitalignof_intsize sz
      let bitPos :=
        if !Machine.config.bitfields_msb_first then
          storageBits - bitPos - width
        else
          bitPos
      DebugCallbacks.set_bitfield_offset sid id bitPos byteOfs (storageBits / 8)

/-- `C2C.debug_set_struct_ofs`.  The layout list is deliberately consumed in
    the order returned by `Ctypes.layout_struct` (reverse member order, just
    like the extracted OCaml function).  A layout error is ignored exactly as
    upstream does.  That fallback is only reachable for malformed hand-built
    C ASTs (for example, an over-wide bitfield); elaboration rejects those
    before C2C. -/
def debug_set_struct_ofs (env : composite_env)
    (types : List composite_definition) : C2CM Unit := do
  if (← getFlags).option_g then
    for type in types do
      match type with
      | .Composite sid .Struct members _ =>
          match Ctypes.layout_struct env members with
          | .ok layout =>
              for memberLayout in layout do
                debug_set_struct_mem_ofs sid memberLayout
          | .error _ => pure ()
      | .Composite _ .Union _ _ => pure ()

/-! ### Conversion of a `C.program` into a `Csyntax.program` -/

/-- Shared body of `convertProgram` after compilation-unit mutable state has
    been prepared by the selected entry point. -/
private def convertProgramCore (init : Env.Initial) (hook : PragmaHook)
    (p : C.program) : C2CM Csyntax.program := do
  let p ← cleanupGlobals (Env.initial_declarations init ++ p)
  let env := translEnv Env.empty p
  let typs ← convertCompositedefs env [] p
  match build_composite_env typs with
  | .error msg =>
      fatal_error s!"incorrect struct or union definition: {← string_of_errmsg msg}"
  | .ok ce =>
      modify fun st => { st with comp_env := ce }
      let gl1 ← convertGlobdecls hook env [] p
      let gl2 ← globals_for_strings gl1
      let gl3 ← add_helper_functions gl2
      modify fun st => { st with comp_env := PTree.empty composite }
      let main ← intern_string (← getFlags).main_function_name
      let publics := public_globals (← get).decl_atom gl3
      -- `Ctypes.program` carries the proof that `prog_comp_env` is built
      -- from `prog_types`, so the record is built by `make_program`
      -- (which recomputes `build_composite_env typs = OK ce`).
      match make_program typs gl3 publics main with
      | .error msg =>
          fatal_error s!"incorrect struct or union definition: {← string_of_errmsg msg}"
      | .ok p' =>
          debug_set_struct_ofs ce typs
          Diagnostics.check_errors
          pure p'

/-- `C2C.convertProgram`.

    The OCaml reads the initial environment out of the global state of
    `Env` (set by `Env.set_builtins C2C.builtins` in `Frontend`); here the
    result of `Env.set_builtins` is the explicit `init` argument, and the
    pragma hook (`CPragmas.process_pragma`) is the explicit `hook`
    argument.  Debug callbacks update the explicit `State.debugState`; its
    empty default preserves the old call pattern, and callers can project the
    completed collector from the resulting state.  The final `Camlcoq` atom
    table is the `atoms` field of the resulting `State`. -/
def convertProgram (init : Env.Initial) (hook : PragmaHook) (p : C.program) :
    C2CM Csyntax.program := do
  Diagnostics.reset
  resetPragmaReservations
  modify fun st =>
    { st with stringNum := 0, decl_atom := emptyAtoms,
              stringTable := {}, wstringTable := {} }
  convertProgramCore init hook p

/-- Canonical-export replay entry point.  The caller supplies the exact
    unit-local `stringTable`, `wstringTable`, `stringNum`, and literal-only
    `decl_atom` metadata discovered by an earlier conversion.  Retaining that
    cache makes `name_for_string_literal` reuse the same fresh names while the
    shared conversion body and all normal per-unit pragma resets remain
    identical to `convertProgram`. -/
def convertProgramWithLiteralCache (init : Env.Initial) (hook : PragmaHook)
    (p : C.program) : C2CM Csyntax.program := do
  Diagnostics.reset
  resetPragmaReservations
  convertProgramCore init hook p

/-- Debug-aware companion to `convertProgram`.  The caller seeds
    `State.debugState` with the collector returned by elaboration; this entry
    point replays `Unblock.programWithDebug`'s ordered scope events into that
    same state before running the unchanged C2C conversion. -/
def convertProgramWithDebugEvents (init : Env.Initial) (hook : PragmaHook)
    (events : List Unblock.DebugEvent) (p : C.program) : C2CM Csyntax.program := do
  DebugCallbacks.replayUnblockEvents events
  convertProgram init hook p

/-! ## Focused checks -/

#guard re_builtin "__builtin_fabs"
#guard !re_builtin "malloc"
#guard convertBinaryOp .Oadd == some .Oadd
#guard convertBinaryOp .Oadd_assign == none
#guard convertBinaryAssignOp .Oshr_assign == some .Oshr
#guard convertBinaryAssignOp .Oshr == none
#guard z_of_str true "ff" 0 == 255
#guard z_of_str false "123" 1 == 23
#guard helper_functions.length == 19
#guard builtins.builtin_functions.any (·.1 == "__builtin_memcpy_aligned")
#guard builtins.builtin_typedefs.any (·.1 == "__builtin_va_list")
#guard ({ reserved_registers := [.BX, .R12] : State }).pragmaMetadata ==
  { reserved_registers := [.BX, .R12] }

private def c2cNoErrors {α : Type} (m : C2CM α) (st : State := {}) : Bool :=
  match Diagnostics.Diag.run (StateT.run m st) with
  | .ok ((_, _), diagnostics) => diagnostics.num_errors == 0
  | .error _ => false

private def c2cChecks (m : C2CM Bool) (st : State := {}) : Bool :=
  match Diagnostics.Diag.run (StateT.run m st) with
  | .ok ((true, _), diagnostics) => diagnostics.num_errors == 0
  | _ => false

private def c2cHasErrors {α : Type} (m : C2CM α) (st : State := {}) : Bool :=
  match Diagnostics.Diag.run (StateT.run m st) with
  | .ok ((_, _), diagnostics) => diagnostics.num_errors > 0
  | .error _ => false

private def c2cAborts {α : Type} (m : C2CM α) (st : State := {}) : Bool :=
  match Diagnostics.Diag.run (StateT.run m st) with
  | .ok _ => false
  | .error _ => true

private def guardIdent (name : String) (stamp : Nat) : C.ident :=
  { name, stamp }

private def guardIntType : C.typ := .TInt .IInt []

private def guardIntExpr (n : Int) : C.exp :=
  .mk (.EConst (.CInt n .IInt (toString n))) guardIntType

private def nestedUnaryExpr : Nat → C.exp → C.exp
  | 0, e => e
  | n + 1, e => nestedUnaryExpr n (.mk (.EUnop .Oplus e) e.etyp)

private def nestedBuiltinExpr : C.exp :=
  let arg := nestedUnaryExpr 64 (guardIntExpr 7)
  let fnTy := C.typ.TFun guardIntType
    (some [(guardIdent "value" 9101, guardIntType),
           (guardIdent "expected" 9102, guardIntType)]) false []
  let fn := C.exp.mk (.EVar (guardIdent "__builtin_expect" 9100)) fnTy
  .mk (.ECall fn [arg, guardIntExpr 7]) guardIntType

private def nestedInit : C.init :=
  .Init_array
    [.Init_array
      [.Init_single (nestedUnaryExpr 16 (guardIntExpr 1)),
       .Init_array [.Init_single (guardIntExpr 2)]]]

private def guardLoc : location := ("c2c-guard.c", 1)

private def normalizedSwitch : C.stmt :=
  let first := C.stmt.mk
    (.Slabeled (.Scase (guardIntExpr 1) 1)
      (.mk (.Sdo (nestedUnaryExpr 8 (guardIntExpr 11))) guardLoc)) guardLoc
  let last := C.stmt.mk (.Slabeled .Sdefault (.mk .Sskip guardLoc)) guardLoc
  .mk (.Sswitch (guardIntExpr 1) (.mk (.Sseq first last) guardLoc)) guardLoc

private def nestedTypedefEnv : Env.t :=
  let terminal := guardIdent "guard_terminal" 9202
  let pointer := guardIdent "guard_pointer" 9201
  let root := guardIdent "guard_root" 9200
  let env := Env.add_typedef Env.empty terminal guardIntType
  let env := Env.add_typedef env pointer (.TPtr (.TNamed terminal []) [])
  Env.add_typedef env root (.TNamed pointer [])

private def nestedTypedefCheck : C2CM Bool := do
  let ty ← convertTyp nestedTypedefEnv (.TNamed (guardIdent "guard_root" 9200) [])
  pure <| match ty with
    | .Tpointer (.Tint .I32 .Signed _) _ => true
    | _ => false

private def attributeTypedefId := guardIdent "guard_attribute_array" 9250

private def attributeTypedefEnv : Env.t :=
  Env.add_typedef Env.empty attributeTypedefId
    (.TArray guardIntType (some 4) [])

private def attributeTypedefUse : C.typ :=
  .TNamed attributeTypedefId [.Attr "aligned" [.AInt 16]]

private def attributeRegistryCheck : C2CM Bool := do
  let ty ← convertTyp attributeTypedefEnv attributeTypedefUse
  pure <| match ty with
    | .Tarray (.Tint .I32 .Signed elementAttr) 4 arrayAttr =>
        elementAttr.attr_alignas == some 4 && arrayAttr.attr_alignas.isNone
    | _ => false

private def cyclicTypedefEnv : Env.t :=
  let a := guardIdent "guard_cycle_a" 9300
  let b := guardIdent "guard_cycle_b" 9301
  let env := Env.add_typedef Env.empty a (.TNamed b [])
  Env.add_typedef env b (.TNamed a [])

private def stringCollisionState : State :=
  let (_, atoms) := Atoms.intern_string {} "__stringlit_1"
  let (_, atoms) := Atoms.intern_string atoms "__stringlit_2"
  { atoms }

private def stringCollisionCheck : C2CM Bool := do
  let name ← gensym_string_literal
  pure (name == "__stringlit_3" && (← get).stringNum == 3)

private def pragmaGlob (line : Int) (text : String) : C.globdecl :=
  { gdesc := .Gpragma text, gloc := ("pragma-guard.c", line) }

private def pragmaScopeCheck : C2CM Bool := do
  let _ ← convertProgram {} process_pragma
    [pragmaGlob 1 "reserve_register rbx", pragmaGlob 2 "reserve_register R12"]
  let first := (← get).pragmaMetadata
  let _ ← convertProgram {} process_pragma []
  let second := (← get).pragmaMetadata
  pure <| first.reserved_registers == [.R12, .BX] &&
    second == ({} : PragmaMetadata)

/-! Debug callback guards.  These start from the state that source
    declaration collection supplies; C2C only fills atoms, sizes, and final
    member locations, exactly like the OCaml pass. -/

private abbrev GuardFieldSummary :=
  String × Option String × Option Int × Option Int × Option Int

private def guardAtomName (atoms : Atoms.Table) : Option Ident → Option String
  | none => none
  | some atom => some (Atoms.extern_atom atoms atom)

private def guardCompositeSummary (atoms : Atoms.Table) (name : String) :
    List (Int × DebugTypes.debug_types) →
      Option (Option Int × List GuardFieldSummary)
  | [] => none
  | (_, .CompositeType composite) :: rest =>
      if composite.ct_name == name then
        some (composite.ct_sizeof, composite.ct_members.map fun field =>
          (field.cfd_name, guardAtomName atoms field.cfd_atom,
            field.cfd_byte_offset, field.cfd_bit_offset, field.cfd_byte_size))
      else
        guardCompositeSummary atoms name rest
  | _ :: rest => guardCompositeSummary atoms name rest

private def guardFunctionSummary (atoms : Atoms.Table) (name : String) :
    List (Int × DebugTypes.definition_type) →
      Option (Option String × List (Option String))
  | [] => none
  | (_, .Function function) :: rest =>
      if function.fun_name == name then
        some (guardAtomName atoms function.fun_atom,
          function.fun_parameter.map fun parameter =>
            guardAtomName atoms parameter.parameter_atom)
      else
        guardFunctionSummary atoms name rest
  | _ :: rest => guardFunctionSummary atoms name rest

private def guardFunctionScope (name : String) :
    List (Int × DebugTypes.definition_type) → Option (Option Int)
  | [] => none
  | (_, .Function function) :: rest =>
      if function.fun_name == name then some function.fun_scope
      else guardFunctionScope name rest
  | _ :: rest => guardFunctionScope name rest

private def guardGlobalSummary (atoms : Atoms.Table) (name : String) :
    List (Int × DebugTypes.definition_type) → Option (Option String)
  | [] => none
  | (_, .GlobalVariable info) :: rest =>
      if info.gvar_name == name then
        some (guardAtomName atoms info.gvar_atom)
      else
        guardGlobalSummary atoms name rest
  | _ :: rest => guardGlobalSummary atoms name rest

private def guardLocalSummary (atoms : Atoms.Table) (name : String) :
    List (Int × DebugTypes.local_information) → Option (Option String)
  | [] => none
  | (_, .LocalVariable info) :: rest =>
      if info.lvar_name == name then
        some (guardAtomName atoms info.lvar_atom)
      else
        guardLocalSummary atoms name rest
  | _ :: rest => guardLocalSummary atoms name rest

private def guardLocalInformation (id : Int) :
    List (Int × DebugTypes.local_information) → Option DebugTypes.local_information
  | [] => none
  | (candidate, information) :: rest =>
      if candidate == id then some information else guardLocalInformation id rest

private def guardScopeTree (atoms : Atoms.Table) (root : Int)
    (locals : List (Int × DebugTypes.local_information)) : Bool :=
  match guardLocalInformation root locals with
  | some (.Scope rootScope) =>
      match rootScope.scope_variables with
      | [child] =>
          match guardLocalInformation child locals with
          | some (.Scope childScope) =>
              match childScope.scope_variables with
              | [localId] =>
                  match guardLocalInformation localId locals with
                  | some (.LocalVariable information) =>
                      information.lvar_name == "debug_local" &&
                        guardAtomName atoms information.lvar_atom == some "debug_local"
                  | _ => false
              | _ => false
          | _ => false
      | _ => false
  | _ => false

private def debugInnerId := guardIdent "debug_inner" 9400
private def debugOuterId := guardIdent "debug_outer" 9401

private def debugInnerFields : List C.field :=
  [ { fld_name := "head", fld_typ := guardIntType,
      fld_bitfield := none, fld_anonymous := false }
  , { fld_name := "low", fld_typ := guardIntType,
      fld_bitfield := some 3, fld_anonymous := false }
  , { fld_name := "high", fld_typ := guardIntType,
      fld_bitfield := some 5, fld_anonymous := false } ]

private def debugOuterFields : List C.field :=
  [ { fld_name := "nested", fld_typ := .TStruct debugInnerId [],
      fld_bitfield := none, fld_anonymous := false }
  , { fld_name := "tail", fld_typ := guardIntType,
      fld_bitfield := none, fld_anonymous := false } ]

private def debugCompositeEnv : Env.t :=
  let inner := Cutil.composite_info_def Env.empty .Struct [] debugInnerFields
  let env := Env.add_composite Env.empty debugInnerId inner
  let outer := Cutil.composite_info_def env .Struct [] debugOuterFields
  Env.add_composite env debugOuterId outer

private def debugCompositeDeclaration (id : C.ident) (fields : List C.field)
    (line : Int) : C.globdecl :=
  { gdesc := .Gcompositedef .Struct id [] fields
    gloc := ("c2c-debug-guard.c", line) }

private def debugCompositeSeed : DebugInformation.State :=
  let inner := debugCompositeDeclaration debugInnerId debugInnerFields 1
  let outer := debugCompositeDeclaration debugOuterId debugOuterFields 2
  let state := DebugInformation.insert_global_declaration
    debugCompositeEnv inner DebugInformation.initial_state
  DebugInformation.insert_global_declaration debugCompositeEnv outer state

private def debugCompositeCheck : C2CM Bool := do
  let inner ← convertCompositedef debugCompositeEnv .Struct debugInnerId [] debugInnerFields
  let outer ← convertCompositedef debugCompositeEnv .Struct debugOuterId [] debugOuterFields
  match build_composite_env [inner, outer] with
  | .error _ => pure false
  | .ok env =>
      debug_set_struct_ofs env [inner, outer]
      let state ← get
      let innerSummary := guardCompositeSummary state.atoms debugInnerId.name
        state.debugState.types
      let outerSummary := guardCompositeSummary state.atoms debugOuterId.name
        state.debugState.types
      pure <| innerSummary == some (some 8,
          [ ("head", some "head", some 0, none, none)
          , ("low", some "low", some 4, some 29, some 4)
          , ("high", some "high", some 4, some 24, some 4) ]) &&
        outerSummary == some (some 12,
          [ ("nested", some "nested", some 0, none, none)
          , ("tail", some "tail", some 8, none, none) ])

private def malformedCompositeId := guardIdent "debug_malformed" 9410

private def malformedCompositeFields : List C.field :=
  [ { fld_name := "too_wide", fld_typ := guardIntType,
      fld_bitfield := some 40, fld_anonymous := false } ]

private def malformedCompositeEnv : Env.t :=
  Env.add_composite Env.empty malformedCompositeId
    (Cutil.composite_info_def Env.empty .Struct [] malformedCompositeFields)

private def malformedCompositeSeed : DebugInformation.State :=
  DebugInformation.insert_global_declaration malformedCompositeEnv
    (debugCompositeDeclaration malformedCompositeId malformedCompositeFields 3)
    DebugInformation.initial_state

private def malformedCompositeCheck : C2CM Bool := do
  let composite ← convertCompositedef malformedCompositeEnv .Struct
    malformedCompositeId [] malformedCompositeFields
  match build_composite_env [composite] with
  | .error _ => pure false
  | .ok env =>
      debug_set_struct_ofs env [composite]
      let state ← get
      pure <| guardCompositeSummary state.atoms malformedCompositeId.name
        state.debugState.types == some (some 12,
          [("too_wide", some "too_wide", none, none, none)])

private def debugFunctionId := guardIdent "debug_function" 9420
private def debugParameterId := guardIdent "debug_parameter" 9421
private def debugLocalId := guardIdent "debug_local" 9422
private def debugGlobalId := guardIdent "debug_global" 9423

private def debugFunction : C.fundef :=
  { fd_storage := .Storage_default
    fd_inline := false
    fd_name := debugFunctionId
    fd_attrib := []
    fd_ret := guardIntType
    fd_params := [(debugParameterId, guardIntType)]
    fd_vararg := false
    fd_locals := [.mk .Storage_default debugLocalId guardIntType none]
    fd_body := .mk .Sskip guardLoc }

private def debugGlobal : C.decl :=
  .mk .Storage_default debugGlobalId guardIntType none

private def debugAtomSeed : DebugInformation.State :=
  let functionState := DebugInformation.insert_global_declaration Env.empty
    { gdesc := .Gfundef debugFunction, gloc := guardLoc }
    DebugInformation.initial_state
  let localState := DebugInformation.insert_local_declaration .Storage_default
    debugLocalId guardIntType guardLoc functionState
  DebugInformation.insert_global_declaration Env.empty
    { gdesc := .Gdecl debugGlobal, gloc := guardLoc } localState

private def debugAtomCheck (enabled : Bool) : C2CM Bool := do
  let _ ← convertFundef guardLoc Env.empty debugFunction
  let _ ← convertGlobvar guardLoc Env.empty debugGlobal
  let state ← get
  let functionSummary := guardFunctionSummary state.atoms debugFunctionId.name
    state.debugState.definitions
  let localSummary := guardLocalSummary state.atoms debugLocalId.name
    state.debugState.local_variables
  let globalSummary := guardGlobalSummary state.atoms debugGlobalId.name
    state.debugState.definitions
  if enabled then
    pure <| functionSummary == some (some "debug_function", [some "debug_parameter"]) &&
      localSummary == some (some "debug_local") &&
      globalSummary == some (some "debug_global")
  else
    pure <| functionSummary == some (none, [none]) &&
      localSummary == some none && globalSummary == some none

private def tracedDebugAction (marker : String)
    (action : DebugInformation.M Unit) : DebugInformation.M Unit :=
  fun state =>
    let (_, state) := action state
    ((), { state with file_name := state.file_name ++ marker })

/-- A guard-only implementation that delegates to the real collector and
    leaves callback-order markers in `file_name`. -/
private def tracingDebugImplementation : DebugInformation.Implem :=
  let debug := DebugInformation.default_debug
  { debug with
    insert_global_declaration := fun env declaration =>
      tracedDebugAction "D" (debug.insert_global_declaration env declaration)
    insert_local_declaration := fun storage id ty loc =>
      tracedDebugAction "L" (debug.insert_local_declaration storage id ty loc)
    enter_function_scope := fun functionId scopeId =>
      tracedDebugAction "F" (debug.enter_function_scope functionId scopeId)
    enter_scope := fun functionId parentId scopeId =>
      tracedDebugAction "S" (debug.enter_scope functionId parentId scopeId)
    add_lvar_scope := fun functionId variableId scopeId =>
      tracedDebugAction "A" (debug.add_lvar_scope functionId variableId scopeId)
    atom_global := fun id atom =>
      tracedDebugAction "G" (debug.atom_global id atom) }

private def debugBoundaryCheck (enabled : Bool) : C2CM Bool := do
  setDebugImplementation tracingDebugImplementation
  DebugCallbacks.insert_global_declaration Env.empty
    { gdesc := .Gfundef debugFunction, gloc := guardLoc }
  DebugCallbacks.insert_local_declaration .Storage_default debugLocalId guardIntType guardLoc
  DebugCallbacks.replayUnblockEvents
    [ .enterFunctionScope debugFunctionId.stamp 51
    , .enterScope debugFunctionId.stamp 51 52
    , .localDecl debugFunctionId.stamp debugLocalId 52 ]
  let _ ← convertFundef guardLoc Env.empty debugFunction
  let state ← get
  if enabled then
    let functionSummary := guardFunctionSummary state.atoms debugFunctionId.name
      state.debugState.definitions
    let functionScope := guardFunctionScope debugFunctionId.name
      state.debugState.definitions
    let scopeTree := match functionScope with
      | some (some root) => guardScopeTree state.atoms root state.debugState.local_variables
      | _ => false
    pure <| state.debugState.file_name == "DLFSAG" &&
      functionSummary == some (some "debug_function", [some "debug_parameter"]) &&
      scopeTree
  else
    pure <| state.debugState.file_name == "" &&
      state.debugState.definitions.isEmpty && state.debugState.local_variables.isEmpty &&
      state.debugState.scope_to_local.isEmpty

#guard c2cNoErrors (convertExpr Env.empty nestedBuiltinExpr)
#guard c2cNoErrors (convertInit Env.empty nestedInit)
#guard c2cNoErrors (convertStmt Env.empty normalizedSwitch)
#guard match Diagnostics.Diag.run (StateT.run nestedTypedefCheck {}) with
  | .ok ((true, _), diagnostics) => diagnostics.num_errors == 0
  | _ => false
#guard c2cChecks attributeRegistryCheck
  { attributeRegistry :=
      Cutil.declare_attribute Cutil.frontend_attribute_registry
        "aligned" .Attr_type }
#guard c2cNoErrors stringCollisionCheck stringCollisionState
#guard c2cChecks pragmaScopeCheck { reserved_registers := [.R13] }
#guard c2cChecks debugCompositeCheck
  { flags := { option_g := true }, debugState := debugCompositeSeed }
#guard c2cChecks malformedCompositeCheck
  { flags := { option_g := true }, debugState := malformedCompositeSeed }
#guard c2cChecks (debugAtomCheck true)
  { flags := { option_g := true }, debugState := debugAtomSeed }
#guard c2cChecks (debugAtomCheck false) { debugState := debugAtomSeed }
#guard c2cChecks (debugBoundaryCheck true) { flags := { option_g := true } }
#guard c2cChecks (debugBoundaryCheck false)

-- Malformed direct inputs take explicit diagnostic paths instead of looping.
#guard c2cAborts
  (convertTyp cyclicTypedefEnv (.TNamed (guardIdent "guard_cycle_a" 9300) []))
#guard c2cAborts (convertExprFuel 0 Env.empty (guardIntExpr 0))
#guard c2cHasErrors (convertSwitch Env.empty false (.mk (.Sdo (guardIntExpr 0)) guardLoc))

private def aisDiagnosticReplayCheck : C2CM Unit :=
  reportAisDiagnostics
    [ { severity := .Warning
        kind := .Unused_ais_parameter
        loc := ("ais.c", 7)
        message := "unused parameter 0 of ais annotation" }
    , { severity := .Error
        kind := .Floating_point_parameter
        loc := ("ais.c", 7)
        message := "floating point parameter" } ]

#guard match Diagnostics.Diag.run (StateT.run aisDiagnosticReplayCheck {}) with
  | .ok ((_, _), diagnostics) =>
      diagnostics.num_warnings = 1 && diagnostics.num_errors = 1 &&
        diagnostics.messages.size = 2 &&
        diagnostics.messages[0]!.key = some "-Wunused-ais-parameter" &&
        diagnostics.messages[1]!.kind = .ErrorMsg
  | .error _ => false

end C2C
end Cfrontend
end LCC
