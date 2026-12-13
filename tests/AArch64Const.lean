/- Fixture emitter for tests/aarch64-constants.py. Handles exactly the
   instruction subset accepted by the companion machine-code test. -/
import LCC.AArch64.AsmgenOp

namespace LCC.AArch64.ConstTest
open Asm

private def reg : Isize → String
  | .W => "w0"
  | .X => "x0"

private def render : Instruction → IO String
  | .Pmovz sz .X0 f p => pure s!"movz {reg sz}, #{f.toNat}, lsl #{p}"
  | .Pmovn sz .X0 f p => pure s!"movn {reg sz}, #{f.toNat}, lsl #{p}"
  | .Pmovk sz .X0 f p => pure s!"movk {reg sz}, #{f.toNat}, lsl #{p}"
  | .Porrimm .W .X0 .XZR n => pure s!"orr w0, wzr, #{n}"
  | .Porrimm .X .X0 .XZR n => pure s!"orr x0, xzr, #{n}"
  | .Pret .X30 => pure "ret"
  | _ => throw (IO.userError "unexpected instruction")

def emit (row : String) : IO Unit := do
  let [w, n] := row.splitOn " " | throw (IO.userError "expected width value")
  let some n := n.toNat? | throw (IO.userError "bad value")
  let op ← match w with
    | "32" => pure (Operation.Ointconst (BitVec.ofNat 32 n))
    | "64" => pure (Operation.Olongconst (BitVec.ofNat 64 n))
    | _ => throw (IO.userError "bad width")
  let .ok code := Asmgen.transl_op (fun _ => false) op [] .R0 [.Pret .X30]
    | throw (IO.userError "translation failed")
  IO.println (String.intercalate "\n" (← code.mapM render))

end LCC.AArch64.ConstTest

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let row ← input.getLine
    if row.isEmpty then break
    LCC.AArch64.ConstTest.emit row.trimAscii.toString
