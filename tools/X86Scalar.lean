/- Usage: lake env lean --run tools/X86Scalar.lean x86_32-linux example.i > example.s -/
import LCC.X86.ScalarSource

def main (args : List String) : IO UInt32 := do
  let [target, file] := args | do
    IO.eprintln "usage: X86Scalar TARGET PREPROCESSED.i"
    return 2
  let some t := LCC.Target.parse? target | do
    IO.eprintln s!"unknown target {target}"
    return 2
  let text ← IO.FS.readFile file
  match LCC.X86.ScalarSource.compile t file text with
  | .error msg => IO.eprintln s!"{file}: {msg}"; return 2
  | .ok asm => IO.print asm; return 0
