/- Read-only command for the default Linux x86-64 validation profile.
   Build LCC.X86.Binary.Check, then run
     lake env lean --run tools/CheckBinary.lean [--require-execution] file.i file.o program
   This tool never executes the input program. -/
import LCC.X86.Binary.Check

open LCC LCC.Binary

private def checkFiles (args : List String) (strict : Bool) : IO UInt32 := do
  let [path,object,image] := args | do
    IO.eprintln "usage: CheckBinary.lean [--require-execution] file.i file.o program"
    return 2
  let text ← IO.FS.readFile path
  let obj ← IO.FS.readBinFile object
  let exe ← IO.FS.readBinFile image
  match checkSource path text obj exe with
  | .error .frontend =>
    IO.eprintln "Rejected preprocessed input in the default LCC frontend."
    return 1
  | .error .backend =>
    IO.eprintln "LCC compilation or expansion failed."
    return 1
  | .error .unsupportedOrMismatch =>
    IO.eprintln "Unsupported program or inconsistent object and executable."
    return 1
  | .ok .functions =>
    if strict then
      IO.eprintln "Function bytes validated. This program has no projected execution result."
      return 1
    IO.println "Validated AMD64 function bytes, symbols and relocations. Structural scope only."
    return 0
  | .ok (.constant n) =>
    IO.println s!"Validated main and its projected six-instruction return of EAX = {n.toNat}."
    return 0
  | .ok (.call n) =>
    IO.println s!"Validated main, direct call and projected 13-instruction return of EAX = {n.toNat}."
    return 0

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | "--require-execution" :: rest => checkFiles rest true
    | _ => checkFiles args false
  catch e =>
    IO.eprintln s!"Failed to read input files. {e}"
    return 2
