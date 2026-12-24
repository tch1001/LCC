/-
  Print the result of each unit: the typed result, after all static checks
  and the expansion check have accepted the unit. For check-objects.sh.
-/
import LCC.Driver.Integration.ObjectTyped

namespace LCC.Integration.ObjectNative
open Cparser.CSemantics

/-- The result, or the first step that rejects the unit. -/
def value (path text : String) (steps budget : Nat) : Except String Int32 := do
  let some c := capture {} path text | .error "driver"
  unless objectPasses {} path c do .error "passes"
  unless objectConversion c do .error "conversion"
  let some r := Objects.runProgram steps c.typed | .error "value"
  let some _ := compileObjects {} path c budget | .error "expansion"
  return r

end LCC.Integration.ObjectNative

open LCC.Integration.ObjectNative in
def main : List String → IO UInt32
  | steps :: budget :: paths => do
    for path in paths do
      match value path (← IO.FS.readFile path) (steps.toNat?.getD 0) (budget.toNat?.getD 0) with
      | .ok r => IO.println s!"{path} {r.toNat % 256}"
      | .error e => IO.println s!"{path} rejected {e}"
    return 0
  | _ => return 2
