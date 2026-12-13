/- Experimental standalone input. Requires preprocessed arithmetic leaves.
   lake env lean --run tests/RISCVEmit.lean rv32|rv64 [--checked-main] input.i -/
import LCC.RISCV.CheckedMain

def main (args : List String) : IO UInt32 := do
  let some (arch, checked, path) := (match args with
    | [arch, path] => some (arch, false, path)
    | [arch, "--checked-main", path] => some (arch, true, path)
    | _ => none)
    | IO.eprintln "expected rv32|rv64 [--checked-main] input.i"; return 2
  let model ← match arch with
    | "rv32" => pure LCC.RISCV.Model.rv32
    | "rv64" => pure LCC.RISCV.Model.rv64
    | _ => IO.eprintln "expected rv32 or rv64"; return 2
  let source ← IO.FS.readFile path
  if checked then
    let some a := LCC.RISCV.CheckedMain.compile model path source
      | IO.eprintln "unsupported or stuck RISC-V main"; return 2
    IO.print a.text
    return 0
  match LCC.RISCV.compileText model path source with
  | .error e => IO.eprintln e; return 2
  | .ok asm => IO.print asm; return 0
