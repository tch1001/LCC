/-
  LCC — Lean C Compiler
  Port of cfrontend/C2C.ml (OCaml, unverified in CompCert too): the
  translation from the elaborated C AST (`LCC.Cparser.C`, the output of
  `Elab` and the C-level transformations) to CompCert C (`LCC.Csyntax`).
  Source of truth: /home/degen2/lcc/cfrontend/C2C.ml (1,574 lines) and the
  helpers it pulls in: `cparser/ExtendedAsm.ml` (193 lines, ported here as
  the `ExtendedAsm` section since no separate Lean module exists) and the
  processor-dependent `x86/CBuiltins.ml` (the `CBuiltins` section).

  UNVERIFIED GLUE.  No proofs live here.  Progress notes:
  docs/progress/C2C.md.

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
  * `Debug.*` calls (DWARF debug-info bookkeeping) and
    `AisAnnot.validate_ais_annot` have no Lean counterpart yet and are
    dropped (they do not influence the generated program).
  * OCaml `assert false` becomes an `error` diagnostic plus a harmless
    default value.
-/
import Std.Data.HashMap
import LCC.Cparser.C
import LCC.Cparser.Cutil
import LCC.Cparser.Env
import LCC.Cparser.Ceval
import LCC.Cparser.Machine
import LCC.Cparser.Diagnostics
import LCC.Cparser.Cprint
import LCC.Cfrontend.Csyntax
import LCC.Cfrontend.Ctyping
import LCC.Cfrontend.Initializers
import LCC.Cfrontend.Atoms
import LCC.Common.Sections
import LCC.Common.Memdata
import LCC.X86.Machregsaux
import LCC.Driver.Clflags

namespace LCC
namespace Cfrontend
namespace C2C

open LCC.Cparser
open LCC.Cparser.Diagnostics (Diag)
open LCC.Ctypes LCC.Csyntax LCC.Cop
open LCC.C (location)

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
  /-- The section tables of `Sections.ml` (`#pragma section` /
      `#pragma use_section` update them, `for_variable` & co. read them). -/
  sections : Sections.State := Sections.initialize
  /-- `CPragmas.reserved_registers` (kept here so that the pragma hook,
      which runs inside `C2CM`, can update it). -/
  reserved_registers : List mreg := []

instance : Inhabited State := ⟨{}⟩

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

/-- `C2C.string_of_errmsg`. -/
def string_of_errmsg (msg : Errmsg) : C2CM String := do
  let atoms := (← get).atoms
  pure <| String.join <| msg.map fun
    | .MSG s => s
    | .CTX i => Atoms.extern_atom atoms i
    | .POS i => toString i.toNat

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

/-- `C2C.convertTyp env ?bitwidth t`. -/
partial def convertTyp (env : Env.t) (t : C.typ) (bitwidth : Option Int := none) :
    C2CM Ctypes.type := do
  match t with
  | .TVoid _ => pure .Tvoid
  | .TInt ik a => pure (convertIkind ik (convertAttr a))
  | .TFloat fk a => convertFkind fk (convertAttr a)
  | .TPtr ty a => return .Tpointer (← convertTyp env ty) (convertAttr a)
  | .TArray ty none a =>
      -- Cparser verified that the type ty[] occurs only in
      -- contexts that are safe for Clight, so just treat as ty[0].
      -- (warning "array type of unspecified size";)
      return .Tarray (← convertTyp env ty) 0 (convertAttr a)
  | .TArray ty (some sz) a =>
      return .Tarray (← convertTyp env ty) (convertIntZ sz) (convertAttr a)
  | .TFun tres targs va a =>
      checkFunctionType env tres targs
      let args ← match targs with
        | none => pure []
        | some tl => convertParams env tl
      let res ← convertTyp env tres
      pure (.Tfunction args res (convertCallconv tres targs va a))
  | .TNamed _ _ => convertTyp env (Cutil.unroll env t) bitwidth
  | .TStruct id a => return .Tstruct (← intern_string id.name) (convertAttr a)
  | .TUnion id a => return .Tunion (← intern_string id.name) (convertAttr a)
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

/-- `C2C.convertParams`. -/
partial def convertParams (env : Env.t) : List (C.ident × C.typ) →
    C2CM (List Ctypes.type)
  | [] => pure []
  | (_, ty) :: rem => return (← convertTyp env ty) :: (← convertParams env rem)

end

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

/-- `C2C.convertField`.  (`Debug.set_member_atom` is dropped.) -/
def convertField (env : Env.t) (_sid : Ident) (f : C.field) : C2CM member := do
  let id ← intern_string f.fld_name
  let ty ← convertTyp env f.fld_typ f.fld_bitfield
  match f.fld_bitfield with
  | none => pure (.Member_plain id ty)
  | some w =>
      match ty with
      | .Tint sz sg a => pure (.Member_bitfield id sz sg a w (f.fld_name == ""))
      | _ => fatal_error "bitfield must have type int"

/-- `C2C.convertCompositedef`.  (`Debug.set_composite_size` is dropped.) -/
def convertCompositedef (env : Env.t) (su : C.struct_or_union) (id : C.ident)
    (attr : C.attributes) (members : List C.field) : C2CM composite_definition := do
  if !(Cutil.find_custom_attributes ["packed", "__packed__"] attr).isEmpty then
    unsupported "packed struct (consider adding option [-fpacked-structs])"
  let intern_name ← intern_string id.name
  let su' : Ctypes.struct_or_union :=
    match su with
    | .Struct => .Struct
    | .Union => .Union
  let ms ← members.mapM (convertField env intern_name)
  pure (.Composite intern_name su' ms (convertAttr attr))

/-- `C2C.projFunType`. -/
partial def projFunType (env : Env.t) (ty : C.typ) :
    Option (C.typ × Option (List (C.ident × C.typ)) × Bool) :=
  match Cutil.unroll env ty with
  | .TFun res args vararg _ => some (res, args, vararg)
  | .TPtr ty' _ => projFunType env ty'
  | _ => none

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

/-- `C2C.gensym_string_literal`: a fresh `__stringlit_N` name, making sure
    the name is not already used in the source program. -/
partial def gensym_string_literal : C2CM String := do
  let st ← get
  let n := st.stringNum + 1
  set { st with stringNum := n }
  let name := s!"__stringlit_{n}"
  if Atoms.mem st.atoms name then gensym_string_literal else pure name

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

/-- `C2C.globals_for_strings`: prepend the globals for all string literals
    seen so far.  (`Hashtbl.fold` order is unspecified in OCaml; here it is
    the `Std.HashMap.fold` order.) -/
def globals_for_strings (globs : List (Ident × Globdef Csyntax.fundef Ctypes.type)) :
    C2CM (List (Ident × Globdef Csyntax.fundef Ctypes.type)) := do
  let st ← get
  let globs1 ← st.wstringTable.foldM (init := globs) fun l (s, ik) id => do
    pure ((← global_for_wide_string s ik id) :: l)
  let globs2 := st.stringTable.fold (init := globs1) fun l s id =>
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
        let f := Float32'.from_parsed base (Pos.ofNat mant) exp
        checkFloatOverflow f "float"
        pure (Ctyping.econst_single f)
    | .FDouble | .FLongDouble =>
        let f := Float.from_parsed base (Pos.ofNat mant) exp
        checkFloatOverflow f "double"
        pure (Ctyping.econst_float f)

end C2C
end Cfrontend
end LCC
