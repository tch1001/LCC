/-
  Opt-in checked Cminor execution, x86 and RISC-V listings, and x86-64 ELF verification.
  File loading and argument parsing are ordinary IO. The program never invokes
  a host compiler, assembler or linker and never executes supplied bytes.
-/
import LCC.Driver.Integration.Emit
import LCC.Driver.Integration.Candidate
import LCC.Driver.Integration.Scalar
import LCC.Driver.Integration.RiscV
import LCC.Target.Selection
import LCC.Driver.Integration.Direct
import LCC.Driver.Integration.SysV
import LCC.Driver.Integration.Interpret

open LCC LCC.Integration LCC.Cparser.Preprocess

private def usage : String :=
  "usage: lake env lean --run tools/CheckSource.lean [--header KEY FILE]... " ++
  "(emit source.c | emit-passes source.c | verify source.c source.o image | candidate source.c file.i source.o image)\n" ++
  "Experimental listing modes: (sysv | scalar | riscv) TARGET source.c\n" ++
  "Checked Cminor execution on all targets: interpret-all source.c\n" ++
  "KEY includes delimiters, for example '\"local.h\"' or '<local.h>'.\n" ++
  "ELF checks require a constant-return main. Scalar targets accept one return expression."

private def check (headers : Headers) : List String → IO UInt32
  | "--header" :: key :: path :: rest => do
    unless header [key] == some key && (headers.lookup key).isNone do
      throw (IO.userError "invalid or duplicate header key")
    let some contents := withSourceBytes (← IO.FS.readBinFile path) some
      | throw (IO.userError "invalid UTF-8 header")
    check ((key, contents) :: headers) rest
  | ["sysv", target, path] => do
    let some (.x86_64 sys) := Target.parse? target
      | throw (IO.userError "expected an x86-64 target")
    let bytes ← IO.FS.readBinFile path
    let some out := withSourceBytes bytes (compileSysV sys 1024 {headers} path)
      | IO.eprintln "Expected a checked program for x86-64 Linux, BSD or macOS."
        return 1
    IO.print (out.assembly (X86_64.options sys))
    return 0
  | ["riscv", target, path] => do
    let some t := (Target.parse? target).bind RISCV.Model.ofTarget
      | throw (IO.userError "expected riscv32-linux or riscv64-linux")
    let bytes ← IO.FS.readBinFile path
    let some out := withSourceBytes bytes (RiscV.compile t {headers} path)
      | IO.eprintln "Expected a supported signed int main(void) with one return expression."
        return 1
    IO.print out.text
    return 0
  | ["scalar", target, path] => do
    let some t := Target.parse? target | throw (IO.userError "unknown target")
    let bytes ← IO.FS.readBinFile path
    let some asm := withSourceBytes bytes (Scalar.compile t {headers} path)
      | IO.eprintln "Expected a checked scalar main for IA32 Linux, IA32 BSD or x86-64 Cygwin."
        return 1
    IO.print asm
    return 0
  | ["interpret-all", path] => do
    let bytes ← IO.FS.readBinFile path
    let some n := withSourceBytes bytes (fun s => Interpret.check {headers} path s 1024)
      | IO.eprintln "Expected a checked int main with silent execution on every target."
        return 1
    IO.println s!"All {Target.all.length} target Cminor interpreters returned {I32.signed n}."
    return 0
  | [mode, path] => do
    let prepare ← match mode with
      | "emit" => pure prepareLeaf
      | "emit-passes" => pure prepareByPass
      | _ => throw (IO.userError usage)
    let bytes ← IO.FS.readBinFile path
    let some out := withSourceBytes bytes (prepare {} 1024 {headers} path)
      | IO.eprintln "Source rejected by the checked constant-return compiler."
        return 1
    IO.print (out.assembly {})
    return 0
  | ["verify", path, object, image] => do
    let bytes ← IO.FS.readBinFile path
    let obj ← IO.FS.readBinFile object
    let exe ← IO.FS.readBinFile image
    let some out := withSourceBytes bytes (fun src => checkLeaf {} 1024 {headers} path src obj exe)
      | IO.eprintln "Source, object or image rejected by the checked constant-return compiler."
        return 1
    IO.println s!"Checked source and linked main. Projected EAX = {out.result.toNat}."
    return 0
  | ["candidate", path, transcript, object, image] => do
    let bytes ← IO.FS.readBinFile path
    let raw ← IO.FS.readBinFile transcript
    let obj ← IO.FS.readBinFile object
    let exe ← IO.FS.readBinFile image
    let some out := withSourceBytes bytes (fun src => withSourceBytes raw (fun candidate =>
        checkCandidate {} 1024 {headers} transcript src candidate obj exe))
      | IO.eprintln "Source, preprocessor transcript, object or image rejected."
        return 1
    IO.println s!"Checked source, transcript and linked main. Projected EAX = {out.result.toNat}."
    return 0
  | _ => throw (IO.userError usage)

def main (args : List String) : IO UInt32 := do
  if args == ["--help"] then
    IO.println usage
    return 0
  try check [] args
  catch e =>
    IO.eprintln s!"CheckSource: {e}"
    return 2
