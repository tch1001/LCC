/-
  Print the result of each unit: the typed result, after all static checks
  and the expansion check have accepted the unit. For check-scalars.sh.
-/
import LCC.Driver.Integration.ScalarTyped

namespace LCC.Integration.ScalarNative

def value (path text : String) (budget : Nat) : Option Int32 := do
  let c ← capture {} path text
  let _ ← compileScalars {} path c budget
  Cparser.CSemantics.Scalars.runProgram 1024 c.typed

end LCC.Integration.ScalarNative

open LCC.Integration.ScalarNative in
def main : List String → IO UInt32
  | budget :: paths => do
    for path in paths do
      match value path (← IO.FS.readFile path) (budget.toNat?.getD 0) with
      | some r => IO.println s!"{path} {r.toNat % 256}"
      | none => IO.println s!"{path} rejected"
    return 0
  | [] => return 2
