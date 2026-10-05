/-
  LCC — Lean C Compiler
  Port of `backend/JsonAST.ml` (OCaml, unverified serialization glue).

  The CompCert JSON AST dump reads atom metadata from C2C's mutable table and
  process metadata from the driver.  This port keeps those inputs explicit in
  `Config` and returns JSON text instead of writing an OCaml formatter.  The
  x86 driver can therefore install its real atom table and choose the output
  file without introducing global state into the compiler core.
-/
import LCC.X86.Asm
import LCC.Common.Sections
import LCC.Backend.Json
import LCC.Lib.Responsefile
import LCC.Driver.Version

namespace LCC
namespace JsonAST

open Sections

/-! ## Driver/atom inputs -/

/-- Runtime information read by `JsonAST.ml` from global OCaml state. -/
structure Config where
  /-- `Camlcoq.extern_atom`. -/
  atom : Ident → String := fun id => "$" ++ toString id.toNat
  /-- C2C's declaration-atom table. -/
  atoms : C2C.AtomTable := C2C.emptyAtoms
  /-- `Configuration.arch`. -/
  architecture : String := "x86"
  /-- `Configuration.system`. -/
  system : String := "linux"
  /-- `Clflags.option_mthumb`. -/
  option_mthumb : Bool := false
  /-- `Version.version`. -/
  version : String := Version.version
  /-- `Sys.getcwd ()`. -/
  directory : String := "."
  /-- Complete argv, including the executable at position zero. -/
  argv : List String := ["lcc"]

instance : Inhabited Config := ⟨{}⟩

private def ppString (s : String) : String := Json.pp_jstring s

/-! ## Section and definition printers -/

def pp_storage (static : Bool) : String :=
  ppString (if static then "Static" else "Extern")

def pp_init (init : Initialized) : String :=
  ppString (match init with
    | .Uninit => "Uninit"
    | .Init => "Init"
    | .Init_reloc => "Init_reloc")

private def ppSectionMember (first : Bool) (name value : String) : String :=
  Json.pp_jmember first name (fun x => x) value

/-- `JsonAST.pp_section`. Debug sections intentionally produce no JSON value,
    matching the OCaml comment that no debug-section information is emitted. -/
def pp_section : SectionName → String
  | .Section_text => Json.pp_jsingle_object "Section Name" ppString "Text"
  | .Section_data init =>
      Json.pp_jobject_start ++ ppSectionMember true "Section Name" (ppString "Data") ++
        ppSectionMember false "Init" (pp_init init) ++ Json.pp_jobject_end
  | .Section_small_data init =>
      Json.pp_jobject_start ++ ppSectionMember true "Section Name" (ppString "Small Data") ++
        ppSectionMember false "Init" (pp_init init) ++ Json.pp_jobject_end
  | .Section_const init =>
      Json.pp_jobject_start ++ ppSectionMember true "Section Name" (ppString "Const") ++
        ppSectionMember false "Init" (pp_init init) ++ Json.pp_jobject_end
  | .Section_small_const init =>
      Json.pp_jobject_start ++ ppSectionMember true "Section Name" (ppString "Small Const") ++
        ppSectionMember false "Init" (pp_init init) ++ Json.pp_jobject_end
  | .Section_string size =>
      Json.pp_jobject_start ++ ppSectionMember true "Section Name" (ppString "String") ++
        ppSectionMember false "Size" (Json.pp_jint (Int.ofNat size)) ++ Json.pp_jobject_end
  | .Section_literal size =>
      Json.pp_jobject_start ++ ppSectionMember true "Section Name" (ppString "Literal") ++
        ppSectionMember false "Size" (Json.pp_jint (Int.ofNat size)) ++ Json.pp_jobject_end
  | .Section_jumptable => Json.pp_jsingle_object "Section Name" ppString "Jumptable"
  | .Section_user name writable executable =>
      Json.pp_jobject_start ++ ppSectionMember true "Section Name" (ppString name) ++
        ppSectionMember false "Writable" (Json.pp_jbool writable) ++
        ppSectionMember false "Executable" (Json.pp_jbool executable) ++
        Json.pp_jobject_end
  | .Section_debug_info _ | .Section_debug_abbrev | .Section_debug_line _
  | .Section_debug_loc | .Section_debug_ranges | .Section_debug_str
  | .Section_ais_annotation => ""

private def pp_int_opt : Option Nat → String
  | none => "0"
  | some value => Json.pp_jint (Int.ofNat value)

private def funSections (cfg : Config) (name : Ident) :
    SectionName × SectionName × SectionName :=
  match C2C.atom_sections cfg.atoms name with
  | [code, literals, jumptables] => (code, literals, jumptables)
  | _ => (.Section_text, .Section_literal 0, .Section_jumptable)

private def varSection (cfg : Config) (name : Ident) : SectionName :=
  match C2C.atom_sections cfg.atoms name with
  | [sec] => sec
  | _ => .Section_data .Uninit

/-- `JsonAST.pp_fundef`. -/
def pp_fundef (cfg : Config) (pp_inst : Asm.code → String)
    (entry : Ident × Asm.Function) : String :=
  let (name, fn) := entry
  let (codeSection, literalSection, jumptableSection) := funSections cfg name
  let body :=
    Json.pp_jobject_start ++
      ppSectionMember true "Fun Name" (Json.pp_atom cfg.atom name) ++
      ppSectionMember false "Fun Storage Class"
        (pp_storage (C2C.atom_is_static cfg.atoms name)) ++
      ppSectionMember false "Fun Alignment" (pp_int_opt (C2C.atom_alignof cfg.atoms name)) ++
      ppSectionMember false "Fun Section Code" (pp_section codeSection) ++
      ppSectionMember false "Fun Section Literals" (pp_section literalSection) ++
      ppSectionMember false "Fun Section Jumptable" (pp_section jumptableSection) ++
      ppSectionMember false "Fun Inline"
        (Json.pp_jbool (C2C.atom_inline cfg.atoms name == .Inline)) ++
      ppSectionMember false "Fun Code" (pp_inst fn.fn_code) ++
      Json.pp_jobject_end
  body

/-! ## Initializers and variables -/

private def ppAddrOf (cfg : Config) (address : Ident × Ptrofs) : String :=
  let (name, offset) := address
  Json.pp_jobject_start ++
    ppSectionMember true "Addr" (Json.pp_atom cfg.atom name) ++
    -- Upstream passes the extracted `Ptrofs.int` to `Json.pp_int`.
    -- Extraction represents both integer types as `Z`, but `pp_int` then
    -- converts through OCaml `int32`, so only the signed low 32 bits remain.
    ppSectionMember false "Offset" (Json.pp_int (BitVec.setWidth 32 offset)) ++
    Json.pp_jobject_end

def pp_init_data (cfg : Config) : InitData → String
  | .Init_int8 value => Json.pp_jsingle_object "Init_int8" Json.pp_int value
  | .Init_int16 value => Json.pp_jsingle_object "Init_int16" Json.pp_int value
  | .Init_int32 value => Json.pp_jsingle_object "Init_int32" Json.pp_int value
  | .Init_int64 value => Json.pp_jsingle_object "Init_int64" Json.pp_int64 value
  | .Init_float32 value => Json.pp_jsingle_object "Init_float32" Json.pp_float32 value
  | .Init_float64 value => Json.pp_jsingle_object "Init_float64" Json.pp_float64 value
  | .Init_space value => Json.pp_jsingle_object "Init_space" Json.pp_z value
  | .Init_addrof name offset =>
      Json.pp_jsingle_object "Init_addrof" (ppAddrOf cfg) (name, offset)

/-- `JsonAST.pp_vardef`. -/
def pp_vardef (cfg : Config) (entry : Ident × Globvar Unit) : String :=
  let (name, value) := entry
  Json.pp_jobject_start ++
    ppSectionMember true "Var Name" (Json.pp_atom cfg.atom name) ++
    ppSectionMember false "Var Readonly" (Json.pp_jbool value.gvar_readonly) ++
    ppSectionMember false "Var Volatile" (Json.pp_jbool value.gvar_volatile) ++
    ppSectionMember false "Var Storage Class"
      (pp_storage (C2C.atom_is_static cfg.atoms name)) ++
    ppSectionMember false "Var Alignment" (pp_int_opt (C2C.atom_alignof cfg.atoms name)) ++
    ppSectionMember false "Var Section" (pp_section (varSection cfg name)) ++
    ppSectionMember false "Var Init"
      (Json.pp_jarray (pp_init_data cfg) value.gvar_init) ++
    Json.pp_jobject_end

private def collectDefinitions (cfg : Config) (defs :
    List (Ident × Globdef Asm.fundef Unit)) :
    List (Ident × Globvar Unit) × List (Ident × Asm.Function) :=
  defs.foldl (fun (vars, funs) (name, definition) =>
    match definition with
    | .Gfun (.Internal fn) =>
        if C2C.atom_is_iso_inline_definition cfg.atoms name then
          (vars, funs)
        else
          (vars, (name, fn) :: funs)
    | .Gvar value =>
        if value.gvar_init.isEmpty then (vars, funs)
        else ((name, value) :: vars, funs)
    | .Gfun (.External _) => (vars, funs)) ([], [])

/-- `JsonAST.pp_program`, omitting external functions and uninitialized
    variables exactly as CompCert does. -/
def pp_program (cfg : Config) (pp_inst : Asm.code → String)
    (program : Asm.program) : String :=
  let (vars, funs) := collectDefinitions cfg program.prog_defs
  Json.pp_jobject_start ++
    ppSectionMember true "Global Variables"
      (Json.pp_jarray (pp_vardef cfg) vars) ++
    ppSectionMember false "Functions"
      (Json.pp_jarray (pp_fundef cfg pp_inst) funs) ++
    Json.pp_jobject_end

/-! ## Top-level dump -/

def pp_mnemonics (mnemonics : List String) : String :=
  String.intercalate "\n" mnemonics

private def commandLine (cfg : Config) : String :=
  let args := match cfg.argv with
    | [] => ["lcc"]
    | executable :: rest => executable :: rest.map Responsefile.gnu_quote
  String.intercalate " " args

private def jsonArchitecture (cfg : Config) : String :=
  if cfg.architecture == "arm" then
    if cfg.option_mthumb then "arm-thumb" else "arm-arm"
  else
    cfg.architecture

/-- Pure counterpart of `JsonAST.pp_ast`; the caller owns filesystem output. -/
def pp_ast (cfg : Config) (pp_inst : Asm.code → String)
    (ast : Asm.program) (sourcename : String) : String :=
  let compileInfo :=
    Json.pp_jobject_start ++
      ppSectionMember true "directory" (ppString cfg.directory) ++
      ppSectionMember false "command" (ppString (commandLine cfg)) ++
      ppSectionMember false "file" (ppString sourcename) ++
      Json.pp_jobject_end
  Json.pp_jobject_start ++
    ppSectionMember true "Version" (ppString ("CompCertJDUMPRelease: " ++ cfg.version)) ++
    ppSectionMember false "Architecture" (ppString (jsonArchitecture cfg)) ++
    ppSectionMember false "System" (ppString cfg.system) ++
    ppSectionMember false "Compile Info" compileInfo ++
    ppSectionMember false "Compilation Unit" (ppString sourcename) ++
    ppSectionMember false "Asm Ast" (pp_program cfg pp_inst ast) ++
    Json.pp_jobject_end

/-! ## Focused contract checks -/

#guard pp_mnemonics ["mov", "ret"] == "mov\nret"
#guard (pp_init_data { atom := fun _ => "target" }
  (.Init_addrof (Pos.ofNat 1) (I64.repr 0xFFFFFFFF))).contains "\"Offset\" :-1"
#guard (pp_ast {} (fun _ => "")
  { prog_defs := [], prog_public := [], prog_main := Pos.ofNat 1 } "unit.c").contains "CompCertJDUMPRelease"
#guard (pp_ast {} (fun _ => "")
  { prog_defs := [], prog_public := [], prog_main := Pos.ofNat 1 } "unit.c").contains "Global Variables"

end JsonAST
end LCC
