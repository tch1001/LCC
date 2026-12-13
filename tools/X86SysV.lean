/- Usage: lake env lean --run tools/X86SysV.lean x86_64-macos program.i > program.s -/
import LCC.X86.PlatformSource

def main (args : List String) : IO UInt32 := do
  let [name, file] := args | do
    IO.eprintln "usage: X86SysV TARGET PREPROCESSED.i"
    return 2
  let some t := LCC.Target.parse? name | do
    IO.eprintln s!"unknown target {name}"
    return 2
  let text ← IO.FS.readFile file
  match LCC.X86_64.compilePreprocessed t file text with
  | .error msg => IO.eprintln s!"{file}: {msg}"; return 2
  | .ok result =>
    for line in result.diagnostics do IO.eprint line
    IO.print result.output.text
    return 0
