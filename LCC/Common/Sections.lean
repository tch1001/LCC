/-
  LCC — Lean C Compiler
  Port of CompCert `common/Sections.ml` (handling of linker sections).

  UNVERIFIED GLUE.  The OCaml module keeps two mutable hash tables (the
  current section table and the `#use_section` table).  The Lean port threads
  an explicit, immutable `Sections.State` through the same operations:

  * `initialize` is the initial state,
  * `define_section` / `use_section_for` return updated states,
  * `for_variable` / `for_function` / `for_stringlit` are pure queries.

  The C-side inputs of `for_variable` and `for_function` come from
  `LCC.Cparser.C` (the `C.mli` port): attributes are real `C.attributes`
  and `Cutil.find_custom_attributes` is ported locally.  `Cutil.sizeof env
  ty` and `Cutil.attributes_of_type env ty` need the elaboration
  environment, which is not available here, so `for_variable` takes the
  attribute list and the (optional) size already computed.  Instead of
  emitting a diagnostic, `get_attr_section` returns the error message in
  `Except`.

  The file also hosts a mirror of the `C2C.decl_atom` table
  (`cfrontend/C2C.ml`, namespace `C2C` below): the per-atom facts that the
  backend oracles read (`atom_is_static`, `atom_is_external`,
  `atom_needs_GOT_access`, `atom_inline`, ...).  They live here because
  `atom_info` is mostly about sections and access modes, and no
  `C2C.lean` exists yet; move them when `C2C.ml` is ported.
-/
import LCC.Common.AST
import LCC.Cparser.C
import LCC.Driver.Clflags

namespace LCC
namespace Sections

/-- `Sections.initialized`. -/
inductive Initialized : Type where
  | Uninit       -- uninitialized data area
  | Init         -- initialized with fixed, non-relocatable data
  | Init_reloc   -- initialized with relocatable data (symbol addresses)
  deriving DecidableEq, Repr, Inhabited

/-- `Sections.section_name`. -/
inductive SectionName : Type where
  | Section_text
  | Section_data (i : Initialized)
  | Section_small_data (i : Initialized)
  | Section_const (i : Initialized)
  | Section_small_const (i : Initialized)
  | Section_string (charSize : Nat)   -- character size; zero if unknown
  | Section_literal (litSize : Nat)   -- literal size; zero if unknown
  | Section_jumptable
  | Section_user (name : String) (writable executable : Bool)
  | Section_debug_abbrev
  | Section_debug_info (name : Option String)
  | Section_debug_loc
  | Section_debug_line (name : Option String)
  | Section_debug_ranges
  | Section_debug_str
  | Section_ais_annotation
  deriving DecidableEq, Repr, Inhabited

/-- `Sections.with_size`.  The OCaml asserts that the previous size was 0;
    here the size is simply overwritten. -/
def with_size (sz : Nat) : SectionName → SectionName
  | .Section_string _ => .Section_string sz
  | .Section_literal _ => .Section_literal sz
  | sec => sec

/-- `Sections.access_mode`. -/
inductive AccessMode : Type where
  | Access_default
  | Access_near
  | Access_far
  deriving DecidableEq, Repr, Inhabited

/-- `Sections.section_info`. -/
structure SectionInfo : Type where
  sec_name_init : SectionName
  sec_name_init_reloc : SectionName
  sec_name_uninit : SectionName
  sec_writable : Bool
  sec_executable : Bool
  sec_access : AccessMode
  deriving DecidableEq, Repr, Inhabited

/-- `Sections.default_section_info`. -/
def default_section_info : SectionInfo :=
  { sec_name_init := .Section_data .Init
    sec_name_init_reloc := .Section_data .Init_reloc
    sec_name_uninit := .Section_data .Uninit
    sec_writable := true
    sec_executable := false
    sec_access := .Access_default }

/-- `Sections.builtin_sections`. -/
def builtin_sections : List (String × SectionInfo) :=
  [ ("CODE",
      { sec_name_init := .Section_text
        sec_name_init_reloc := .Section_text
        sec_name_uninit := .Section_text
        sec_writable := false, sec_executable := true
        sec_access := .Access_default }),
    ("DATA",
      { sec_name_init := .Section_data .Init
        sec_name_init_reloc := .Section_data .Init_reloc
        sec_name_uninit := .Section_data .Uninit
        sec_writable := true, sec_executable := false
        sec_access := .Access_default }),
    ("SDATA",
      { sec_name_init := .Section_small_data .Init
        sec_name_init_reloc := .Section_small_data .Init_reloc
        sec_name_uninit := .Section_small_data .Uninit
        sec_writable := true, sec_executable := false
        sec_access := .Access_near }),
    ("CONST",
      { sec_name_init := .Section_const .Init
        sec_name_init_reloc := .Section_const .Init_reloc
        sec_name_uninit := .Section_const .Uninit
        sec_writable := false, sec_executable := false
        sec_access := .Access_default }),
    ("SCONST",
      { sec_name_init := .Section_small_const .Init
        sec_name_init_reloc := .Section_small_const .Init_reloc
        sec_name_uninit := .Section_small_const .Uninit
        sec_writable := false, sec_executable := false
        sec_access := .Access_near }),
    ("STRING",
      { sec_name_init := .Section_string 0
        sec_name_init_reloc := .Section_string 0
        sec_name_uninit := .Section_string 0
        sec_writable := false, sec_executable := false
        sec_access := .Access_default }),
    ("LITERAL",
      { sec_name_init := .Section_literal 0
        sec_name_init_reloc := .Section_literal 0
        sec_name_uninit := .Section_literal 0
        sec_writable := false, sec_executable := false
        sec_access := .Access_default }),
    ("JUMPTABLE",
      { sec_name_init := .Section_jumptable
        sec_name_init_reloc := .Section_jumptable
        sec_name_uninit := .Section_jumptable
        sec_writable := false, sec_executable := false
        sec_access := .Access_default }) ]

/-! ## Section tables (the OCaml module's mutable state) -/

/-- The two hash tables of `Sections.ml`: `current_section_table` (section
    name → info, association list with replace-on-define semantics) and
    `use_section_table` (global symbol → info). -/
structure State : Type where
  /-- `Sections.current_section_table`. -/
  current_section_table : List (String × SectionInfo)
  /-- `Sections.use_section_table`. -/
  use_section_table : PTree.t SectionInfo

/-- `Hashtbl.find current_section_table name`. -/
def find_section (st : State) (name : String) : Option SectionInfo :=
  (st.current_section_table.find? fun entry => entry.1 = name).map Prod.snd

/-- `Sections.initialize`: the builtin sections, no `#use_section` bindings.
    (`initialize` is a Lean keyword; the guillemets keep the OCaml name, and
    the qualified `Sections.initialize` reads as usual.) -/
def «initialize» : State :=
  { current_section_table := builtin_sections
    use_section_table := PTree.empty SectionInfo }

instance : Inhabited State := ⟨«initialize»⟩

/-- `Sections.define_section name ?iname ?uname ?writable ?executable ?access ()`.
    Defines or updates the named section; unspecified optional arguments keep
    the previous value (or `default_section_info` for a new section). -/
def define_section (st : State) (name : String)
    (iname uname : Option String := none)
    (writable executable : Option Bool := none)
    (access : Option AccessMode := none) : State :=
  let si := (find_section st name).getD default_section_info
  let writable := writable.getD si.sec_writable
  let executable := executable.getD si.sec_executable
  let access := access.getD si.sec_access
  let i := match iname with
    | some s => SectionName.Section_user s writable executable
    | none => si.sec_name_init
  let ir := match iname with
    | some s => SectionName.Section_user s writable executable
    | none => si.sec_name_init_reloc
  let u := match uname with
    | some s => SectionName.Section_user s writable executable
    | none => si.sec_name_uninit
  let new_si : SectionInfo :=
    { sec_name_init := i
      sec_name_init_reloc := ir
      sec_name_uninit := u
      sec_writable := writable
      sec_executable := executable
      sec_access := access }
  -- `Hashtbl.replace`: drop the old binding, add the new one.
  { st with current_section_table :=
      (name, new_si) :: st.current_section_table.filter fun entry => entry.1 ≠ name }

/-- `Sections.use_section_for id name`: explicitly associate a section to a
    global symbol.  The OCaml returns `false` when the section is unknown;
    here `none` signals that failure and `some st'` the updated state. -/
def use_section_for (st : State) (id : Ident) (name : String) : Option State :=
  match find_section st name with
  | some si =>
      some { st with use_section_table := PTree.set id si st.use_section_table }
  | none => none

/-- `Sections.gcc_section`: undeclared section attached to a global variable,
    GCC-style. -/
def gcc_section (name : String) (readonly exec : Bool) : SectionInfo :=
  let sn := SectionName.Section_user name (!readonly) exec
  { sec_name_init := sn, sec_name_init_reloc := sn, sec_name_uninit := sn
    sec_writable := !readonly, sec_executable := exec
    sec_access := .Access_default }

/-! ## `section` attributes -/

/-- `Cutil.find_custom_attributes names al` (`cparser/Cutil.ml`): the
    argument lists of the custom attributes named in `names`, in order. -/
def find_custom_attributes (names : List String) : C.attributes →
    List (List C.attr_arg)
  | [] => []
  | .Attr name args :: tl =>
      if names.contains name then args :: find_custom_attributes names tl
      else find_custom_attributes names tl
  | _ :: tl => find_custom_attributes names tl

/-- `Sections.get_attr_section loc attr`: check and extract whether a section
    was given as attribute.  Diagnostics are returned as `Except` errors
    instead of being reported through `Diagnostics.error loc` (where the
    OCaml reports and then answers `None`). -/
def get_attr_section (attr : C.attributes) : Except String (Option String) :=
  match find_custom_attributes ["section", "__section__"] attr with
  | [] => .ok none
  | [[.AString name]] => .ok (some name)
  | [[_]] => .error "'section' attribute requires a string"
  | _ => .error "ambiguous 'section' attribute"

/-- `get_attr_section` with the OCaml's error recovery: a bad attribute
    is reported (dropped here) and treated as "no section given". -/
def get_attr_section' (attr : C.attributes) : Option String :=
  match get_attr_section attr with
  | .ok r => r
  | .error _ => none

/-! ## Section selection -/

/-- `Sections.for_variable env loc id ty init`: determine the section for a
    variable definition.  Two C-level inputs are passed pre-computed because
    they need the elaboration environment: `attr` is
    `Cutil.attributes_of_type env ty` and `size` is `Cutil.sizeof env ty`
    (`none` = unknown size, treated as `max_int`, i.e. never "small").
    Returns the section name and access mode; `none` only if the default
    section table lost one of its builtin entries (the OCaml `assert false`). -/
def for_variable (flags : Clflags) (st : State) (id : Ident)
    (attr : C.attributes) (size : Option Nat) (init : Initialized) :
    Option (SectionName × AccessMode) :=
  let readonly := attr.contains .AConst && !attr.contains .AVolatile
  let si : Option SectionInfo :=
    match PTree.get id st.use_section_table with
    | some si =>
        -- 1- Section explicitly associated with #use_section
        some si
    | none =>
        match get_attr_section' attr with
        | some name =>
            -- 2- Section given as an attribute, gcc-style
            some (gcc_section name readonly false)
        | none =>
            -- 3- Default section appropriate for size and const-ness
            let name :=
              if readonly then
                if size.any (· ≤ flags.option_small_const) then "SCONST"
                else "CONST"
              else
                if size.any (· ≤ flags.option_small_data) then "SDATA"
                else "DATA"
            find_section st name
  si.map fun si =>
    let secname :=
      match init with
      | .Uninit => si.sec_name_uninit
      | .Init => si.sec_name_init
      | .Init_reloc => si.sec_name_init_reloc
    (secname, si.sec_access)

/-- `Sections.for_function env loc id attr`: determine the sections for a
    function definition, `[code; literal; jumptable]`.
    `none` only if a builtin section is missing (the OCaml `assert false`). -/
def for_function (st : State) (id : Ident) (attr : C.attributes) :
    Option (List SectionName) := do
  let si_code ←
    match PTree.get id st.use_section_table with
    | some si =>
        -- 1- Section explicitly associated with #use_section
        some si
    | none =>
        match get_attr_section' attr with
        | some name =>
            -- 2- Section given as an attribute, gcc-style
            some (gcc_section name true true)
        | none =>
            -- 3- Default section
            find_section st "CODE"
  let si_literal ← find_section st "LITERAL"
  let si_jumptbl ← find_section st "JUMPTABLE"
  pure [si_code.sec_name_init, si_literal.sec_name_init, si_jumptbl.sec_name_init]

/-- `Sections.for_stringlit sz`: determine the section for a string literal
    of character size `sz`. -/
def for_stringlit (st : State) (sz : Nat) : Option SectionName :=
  (find_section st "STRING").map fun si => with_size sz si.sec_name_init

end Sections

/-! ## `C2C.decl_atom` (`cfrontend/C2C.ml`, lines 30–130)

  The OCaml front end records one `atom_info` per global symbol in the
  hash table `C2C.decl_atom`; the backend oracles (`symbol_is_relocatable`
  in `x86/extractionMachdep.v`, `Inliningaux.should_inline`) and the
  assembly printer read it back.  The Lean port keeps the table as an
  explicit `AtomTable` value, and the queries take it as an argument. -/

namespace C2C

/-- `C2C.inline_status`. -/
inductive InlineStatus : Type where
  | No_specifier   -- no inline specifier and no noinline attribute
  | Noinline       -- the atom is declared with the noinline attribute
  | Inline         -- the atom is declared inline
  deriving DecidableEq, Repr, Inhabited

/-- `C2C.literal_status`. -/
inductive LiteralStatus : Type where
  | No_literal
  | String_literal
  | Wide_string_literal
  deriving DecidableEq, Repr, Inhabited

/-- `C2C.atom_info`.  `a_loc` (a `Cparser` source location) is kept as the
    `C.location` pair. -/
structure AtomInfo : Type where
  /-- `a_storage`: storage class. -/
  a_storage : C.storage
  /-- `a_defined`: defined in the current compilation unit? -/
  a_defined : Bool
  /-- `a_size`: size in bytes. -/
  a_size : Option Int
  /-- `a_alignment`. -/
  a_alignment : Option Nat
  /-- `a_sections`: 1 section for data, 3 (code/literal/jumptable) for
      functions. -/
  a_sections : List Sections.SectionName
  /-- `a_access`: access mode, e.g. small data area. -/
  a_access : Sections.AccessMode
  /-- `a_inline`: function declared inline? -/
  a_inline : InlineStatus
  /-- `a_literal`: is this a string literal? -/
  a_literal : LiteralStatus
  /-- `a_loc`: source location. -/
  a_loc : C.location
  deriving Repr

/-- `C2C.decl_atom`, as a value. -/
abbrev AtomTable := PTree.t AtomInfo

/-- The empty `decl_atom` table (every query answers as `Not_found`). -/
def emptyAtoms : AtomTable := PTree.empty AtomInfo

/-- `C2C.atom_is_static`. -/
def atom_is_static (atoms : AtomTable) (a : Ident) : Bool :=
  match PTree.get a atoms with
  | some info => info.a_storage = .Storage_static
  | none => false

/-- `C2C.atom_is_external`: is it possible for symbol `a` to be defined in
    a DLL?  Yes, unless `a` is defined in the current compilation unit, or
    is static.  (This criterion is appropriate for macOS and for Cygwin; for
    ELF, see `atom_needs_GOT_access` below.) -/
def atom_is_external (flags : Clflags) (atoms : AtomTable) (a : Ident) :
    Bool :=
  match PTree.get a atoms with
  | some info =>
      if info.a_defined then false
      else if info.a_storage = .Storage_static then false
      else if info.a_storage = .Storage_default && info.a_size.isSome then
        flags.option_fcommon
      else true
  | none => true

/-- `C2C.atom_needs_GOT_access`: in ELF PIC code, all non-static symbols
    must be accessed through the GOT, even if they are defined in the
    current compilation unit (to allow symbol interposition).  In ELF PIE
    code there is no interposition, so locally-defined symbols do not need
    GOT access.  In non-PIC, non-PIE mode the GOT is unused. -/
def atom_needs_GOT_access (flags : Clflags) (atoms : AtomTable)
    (a : Ident) : Bool :=
  if flags.option_fpic then !atom_is_static atoms a
  else if flags.option_fpie then atom_is_external flags atoms a
  else false

/-- `C2C.atom_alignof`. -/
def atom_alignof (atoms : AtomTable) (a : Ident) : Option Nat :=
  (PTree.get a atoms).bind (·.a_alignment)

/-- `C2C.atom_is_aligned`. -/
def atom_is_aligned (atoms : AtomTable) (a : Ident) (sz : Nat) : Bool :=
  match atom_alignof atoms a with
  | none => false
  | some align => align % sz = 0

/-- `C2C.atom_sections`. -/
def atom_sections (atoms : AtomTable) (a : Ident) :
    List Sections.SectionName :=
  match PTree.get a atoms with
  | some info => info.a_sections
  | none => []

/-- `C2C.atom_is_small_data`. -/
def atom_is_small_data (atoms : AtomTable) (a : Ident) (ofs : Int) : Bool :=
  match PTree.get a atoms with
  | some info =>
      info.a_access = .Access_near &&
        (match info.a_size with
         | none => false
         | some sz => 0 ≤ ofs && ofs < sz)
  | none => false

/-- `C2C.atom_is_rel_data`. -/
def atom_is_rel_data (atoms : AtomTable) (a : Ident) (_ofs : Int) : Bool :=
  match PTree.get a atoms with
  | some info => info.a_access = .Access_far
  | none => false

/-- `C2C.atom_inline`. -/
def atom_inline (atoms : AtomTable) (a : Ident) : InlineStatus :=
  match PTree.get a atoms with
  | some info => info.a_inline
  | none => .No_specifier

/-- `C2C.atom_is_iso_inline_definition`: ISO C99 inline definitions
    (inline specifier, no `extern`) provide no external definition. -/
def atom_is_iso_inline_definition (atoms : AtomTable) (a : Ident) : Bool :=
  match PTree.get a atoms with
  | some info =>
      match info.a_storage with
      | .Storage_default => info.a_inline = .Inline
      | _ => false
  | none => false

end C2C
end LCC
