/-
  Test driver for `Executable.transf_c_executable`: compiles a preprocessed C
  file to a static ELF file for Linux on AArch64, without assembler or linker.

  Usage: aarch64-elf [OPTION...] FILE.i OUT
-/
import LCC.AArch64.Overflow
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

/-- The stack that the program needs, with the part for library functions. -/
def stack (o : Pipeline.Options) (s : Pipeline.Source) : Except String (Option Nat) := do
  let lowered ← Pipeline.withOracles o s Compiler.lower
  let .ok mach := Stacking.transf_program (abi := ⟨o.abi⟩) lowered | throw "Stacking"
  let need := (PTree.get mach.prog_main (Expand.stackNeed o.abi mach)).getD 0
  let size := ((need + 15) / 16 * 16 + Expanded.libraryStack).toNat
  return if ExpandedBackend.bounded o.abi size lowered then some size else none

/-- Library functions that the program needs and `Machine.stub` lacks. -/
def undefined (o : Pipeline.Options) (s : Pipeline.Source) (need : Nat) : Except String (List String) := do
  let (p, _) ← Pipeline.withOracles o s fun syms => MachineCompiler.transf_c_program syms need Machine.Elf.codeStart (check := false)
  return (Machine.externals (LCC.Genv.globalenv p)).filterMap fun (_, ef) =>
    if Machine.stub ef != [] then none else some <| match ef with
      | .EF_external name _ | .EF_builtin name _ | .EF_runtime name _ => name
      | _ => "a compiler builtin"

def main (args : List String) : IO UInt32 := do
  let out :: file :: options := args.reverse | throw (.userError "usage: aarch64-elf [OPTION...] FILE.i OUT")
  let some flags := options.reverse.foldlM option Clflags.defaultFlags | throw (.userError "unknown option")
  let o : Pipeline.Options := { abi := .AAPCS64, flags }
  let text ← IO.FS.readFile file
  let result : Except String (String × ByteArray) := do
    let (source, _) ← (Pipeline.parse o file text).mapError "\n".intercalate
    let source := { source with program := Executable.hosted (withoutBuiltins source.program) }
    let bound ← stack o source
    let need := bound.getD 0x100000
    let names ← undefined o source need
    if !names.isEmpty then throw s!"undefined: {", ".intercalate names}"
    let f ← Pipeline.withOracles o source fun syms p =>
      Executable.transf_c_executable syms need p bound.isSome
    let margin ← Pipeline.withOracles o source fun syms p => match Executable.margin syms p with
      | some n => .ok n
      | none => .error (msg "no margin")
    return (s!"for {need} bytes of stack{if bound.isSome then "" else ", no static bound"}, margin {margin}", f)
  match result with
  | .error e => do IO.eprintln e; return 1
  | .ok (how, f) =>
    IO.FS.writeBinFile out f
    IO.println s!"{f.size} bytes, {how}"
    return 0

end LCC.AArch64.ElfFile

def main := LCC.AArch64.ElfFile.main
