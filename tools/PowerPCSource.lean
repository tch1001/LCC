/-
  Emit a checked big-endian PowerPC integer function as raw bytes on
  stdout. This is a function entry, without an ELF header or startup.
-/
import LCC.Driver.Integration.PowerPC
import LCC.Driver.Integration.Emit
import LCC.Target.Selection

open LCC LCC.Integration

def main (args : List String) : IO UInt32 := do
  let [name, path] := args
    | IO.eprintln "usage: lake env lean --run tools/PowerPCSource.lean TARGET SOURCE.c > main.bin"
      return 2
  let some cfg := (Target.parse? name).bind PowerPC.Config.ofTarget
    | IO.eprintln "Expected a PowerPC target."
      return 2
  let bytes ← IO.FS.readBinFile path
  let some code := PPC.compileBytes cfg {} path bytes
    | IO.eprintln "Source rejected by the checked PowerPC integer compiler."
      return 1
  let out ← IO.getStdout
  out.write code
  out.flush
  return 0
