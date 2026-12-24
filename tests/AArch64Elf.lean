/-
  Test driver for `Executable.transf_c_executable`: compiles a preprocessed C
  file to a static ELF file for Linux on AArch64, without assembler or linker.
  Several files are compiled one by one to expanded assembly and then linked,
  with `Executable.transf_c_units`. A program that declares `malloc` or `free`
  is compiled with `Executable.transf_c_heap` or `transf_c_units_heap`.

  Usage: aarch64-elf [OPTION...] FILE.i ... OUT
-/
import LCC.AArch64.ExecutableUnits
import LCC.AArch64.ExecutableHeap
import LCC.AArch64.Pipeline

namespace LCC.AArch64.ElfFile

def option (flags : Clflags) : String → Option Clflags
  | "-fstruct-passing" => some { flags with option_fstruct_passing := true }
  | "-fpacked-structs" => some { flags with option_fpacked_structs := true }
  | "-funstructured-switch" => some { flags with option_funstructured_switch := true }
  | "-std=c11" => some flags
  | _ => none

/-- Every C file declares all builtin functions of the compiler. They are not
    exported here, so that those that are not used disappear. -/
def withoutBuiltins (p : Csyntax.program) : Csyntax.program :=
  let builtin := p.prog_defs.filterMap fun
    | (id, .Gfun (.External ef _ _ _)) => match ef with
      | .EF_external name _ => if name.startsWith "__builtin_" then some id else none
      | _ => some id
    | _ => none
  { p with prog_public := p.prog_public.filter fun id => !builtin.contains id }

/-- Does `Executable.hosted` change the program? Then the theorem speaks of
    the program whose volatile global variables are ordinary memory. -/
def volatile (p : Csyntax.program) : Bool := p.prog_defs.any fun
  | (_, .Gvar v) => v.gvar_volatile
  | _ => false

def note (changed : Bool) : String := if changed then ", volatile global variables as memory" else ""

/-- The stack that the program needs, with the part for library functions. -/
def stack (o : Pipeline.Options) (s : Pipeline.Source) : Except String (Option Nat) := do
  let lowered ← Pipeline.withOracles o s Compiler.lower
  let .ok mach := Stacking.transf_program (abi := ⟨o.abi⟩) lowered | throw "Stacking"
  let need := (PTree.get mach.prog_main (Expand.stackNeed o.abi mach)).getD 0
  let size := ((need + 15) / 16 * 16 + Expanded.libraryStack).toNat
  return if ExpandedBackend.bounded o.abi size lowered then some size else none

/-- Library functions that the program needs and `Machine.heapStub` lacks, and
    whether it needs one that `Machine.stub` lacks. -/
def undefined (o : Pipeline.Options) (s : Pipeline.Source) (need : Nat) : Except String (List String × Bool) := do
  let (p, _) ← Pipeline.withOracles o s fun syms => MachineCompiler.transf_c_program syms need Machine.Elf.codeStart (check := false)
  let used := Machine.externals (LCC.Genv.globalenv p)
  let names := used.filterMap fun (_, ef) =>
    if Machine.heapStub ef != [] then none else some <| match ef with
      | .EF_external name _ | .EF_builtin name _ | .EF_runtime name _ => name
      | _ => "a compiler builtin"
  return (names, used.any fun (_, ef) => Machine.stub ef == [])

def one (o : Pipeline.Options) (file text : String) : Except String (String × ByteArray) := do
  let (source, _) ← (Pipeline.parse o file text).mapError "\n".intercalate
  let changed := volatile source.program
  let source := { source with program := Executable.hosted (withoutBuiltins source.program) }
  let bound ← stack o source
  let need := bound.getD 0x100000
  let (names, heap) ← undefined o source need
  if !names.isEmpty then throw s!"undefined: {", ".intercalate names}"
  let f ← Pipeline.withOracles o source fun syms p =>
    if heap then Executable.transf_c_heap syms need p bound.isSome else Executable.transf_c_executable syms need p bound.isSome
  let margin ← Pipeline.withOracles o source fun syms p => match Executable.margin syms p with
    | some n => .ok n
    | none => .error (msg "no margin")
  return (s!"for {need} bytes of stack{if bound.isSome then "" else ", no static bound"}{if heap then ", with malloc" else ""}, margin {margin}{note changed}", f)

/-! ## Several units

An exported name has the same atom in all units. A name that a unit does not
export has another atom in each unit. The builtin functions and the helpers of
the compiler, which every file declares, are not exported either, so that those
that are not used disappear. -/

def isHelper (name : String) : Bool := name.startsWith "__builtin_" || name.startsWith "__compcert_"

/-- Export neither the builtin functions nor the helpers. -/
def withoutHelpers (atoms : Atoms.Table) (p : Csyntax.program) : Csyntax.program :=
  { p with prog_public := p.prog_public.filter fun id => !isHelper (Atoms.extern_atom atoms id) }

/-- Names that the unit does not export. -/
def private_ (atoms : Atoms.Table) (p : Csyntax.program) : List String :=
  p.prog_defs.filterMap fun (id, _) =>
    let name := Atoms.extern_atom atoms id
    if p.prog_public.contains id && !isHelper name then none else some name

structure Unit where
  program : Csyntax.program
  atoms : Atoms.Table
  decls : LCC.C2C.AtomTable

/-- Convert one more unit. `atoms` are those of the units before. -/
def convert (o : Pipeline.Options) (atoms : Atoms.Table) (file text : String) : Except String Unit := do
  let .ok (first, _) := (letI : ABI := ⟨o.abi⟩; FrontendHook.run { flags := o.flags } file text)
    | throw s!"{file}: front end"
  if !first.c2cState.pragmaMetadata.reserved_registers.isEmpty then throw s!"{file}: reserved registers"
  let own := private_ first.c2cState.atoms first.csyntax
  let start := { atoms with atom_of_string := own.foldl (fun m name => m.erase name) atoms.atom_of_string }
  let convert : LCC.AArch64.Cfrontend.C2C.C2CM Csyntax.program :=
    letI : ABI := ⟨o.abi⟩
    Cfrontend.C2C.convertProgramWithDebugEvents FrontendHook.initialEnvironment.1
      Cfrontend.C2C.process_pragma first.unblockEvents first.cAst
  let .ok ((p, state), _) := Cparser.Diagnostics.Diag.run (StateT.run convert
      { flags := o.flags, debugState := first.elabState.debugState, attributeRegistry := first.elabState.attributeRegistry,
        atoms := start }) {}
    | throw s!"{file}: conversion"
  let after := own.foldl (fun m name => match atoms.atom_of_string[name]? with
    | some a => m.insert name a
    | none => m.erase name) state.atoms.atom_of_string
  return ⟨withoutHelpers state.atoms p, { state.atoms with atom_of_string := after }, state.decl_atom⟩

def several (o : Pipeline.Options) (files : List (String × String)) : Except String (String × ByteArray) := do
  let mut units := []
  let mut atoms := Atoms.empty
  let mut decls := LCC.C2C.emptyAtoms
  let mut changed := false
  for (file, text) in files do
    let u ← convert o atoms file text
    changed := changed || volatile u.program
    units := Executable.hosted u.program :: units
    atoms := u.atoms
    decls := PTree.combine (fun
      | some a, some b => some (if b.a_defined then b else a)
      | a, b => a <|> b) decls u.decls
  let last :: rest := units | throw "no units"
  let ps := rest.foldl (fun l p => NList.ncons p l) (.nbase last)
  let some p := link_list ps | throw "the C units do not link"
  let source : Pipeline.Source := ⟨p, atoms, decls, []⟩
  let q ← Pipeline.withOracles o source fun syms _ => ExpandedCompiler.linkLinear syms ps
  let .ok mach := Stacking.transf_program (abi := ⟨o.abi⟩) q | throw "Stacking"
  let bound := (PTree.get mach.prog_main (Expand.stackNeed o.abi mach)).getD 0
  let size := ((bound + 15) / 16 * 16 + Expanded.libraryStack).toNat
  let bounded := ExpandedBackend.bounded o.abi size q
  let need := if bounded then size else 0x100000
  let linked ← Pipeline.withOracles o source fun syms _ =>
    (Target.compileUnits (ExpandedCompiler.compile syms) ps).bind ExpandedCompiler.link
  let names := linked.prog_defs.filterMap fun
    | (id, .Gfun (.External ef)) => if Machine.heapStub ef != [] then none else some (Atoms.extern_atom atoms id)
    | _ => none
  if !names.isEmpty then throw s!"undefined: {", ".intercalate names}"
  let heap := linked.prog_defs.any fun
    | (_, .Gfun (.External ef)) => Machine.stub ef == []
    | _ => false
  let f ← Pipeline.withOracles o source fun syms _ =>
    if heap then Executable.transf_c_units_heap syms need ps bounded else Executable.transf_c_units syms need ps bounded
  let some margin := Executable.linearMargin o.abi q | throw "no margin"
  return (s!"{files.length} units, for {need} bytes of stack{if bounded then "" else ", no static bound"}{if heap then ", with malloc" else ""}, margin {margin}{note changed}", f)

def main (args : List String) : IO UInt32 := do
  let (options, files) := args.partition (·.startsWith "-")
  let out :: files := files.reverse | throw (.userError "usage: aarch64-elf [OPTION...] FILE.i ... OUT")
  let some flags := options.foldlM option Clflags.defaultFlags | throw (.userError "unknown option")
  let o : Pipeline.Options := { abi := .AAPCS64, flags }
  let texts ← files.reverse.mapM fun (file : String) => do return (file, ← IO.FS.readFile file)
  let result := match texts with
    | [(file, text)] => one o file text
    | _ => several o texts
  match result with
  | .error e => do IO.eprintln e; return 1
  | .ok (how, f) =>
    IO.FS.writeBinFile out f
    IO.println s!"{f.size} bytes, {how}"
    return 0

end LCC.AArch64.ElfFile

def main := LCC.AArch64.ElfFile.main
