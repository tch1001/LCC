/- Experimental, preprocessed integer leaf input only.
   lake env lean --run tests/RISCVEmit.lean rv32|rv64 path/to/input.i -/
import LCC.RISCV.IntegerC

def main (args : List String) : IO UInt32 := do
  let [arch, path] := args | IO.eprintln "expected rv32|rv64 input.i"; return 2
  let model ← match arch with
    | "rv32" => pure LCC.RISCV.Model.rv32
    | "rv64" => pure LCC.RISCV.Model.rv64
    | _ => IO.eprintln "expected rv32 or rv64"; return 2
  match LCC.RISCV.IntegerC.compileText model path (← IO.FS.readFile path) with
  | .error e => IO.eprintln e; return 2
  | .ok asm => IO.print asm; return 0
