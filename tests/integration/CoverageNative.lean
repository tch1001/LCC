/-
  For coverage.sh: which theorem of the lane applies to a unit, from the
  static checks alone. Nothing is run here, except the machine for the
  check `compileWideExpanded` when no static check accepts the expansion.
  A typed result is a premise of all these theorems and is not looked for.
-/
import LCC.Driver.Integration.ObjectHeap

namespace LCC.Integration.CoverageNative
open Cparser.CSemantics

/-- The code generation flags of a test file. Others are for the preprocessor. -/
def flagsOf (words : List String) : Clflags := words.foldl (init := Clflags.defaultFlags) fun f w =>
  match w with
  | "-fstruct-passing" => { f with option_fstruct_passing := true }
  | "-fpacked-structs" => { f with option_fpacked_structs := true }
  | "-funstructured-switch" => { f with option_funstructured_switch := true }
  | _ => f

/-- The first step that refuses the unit, or the strongest check of the
    expanded program that accepts it:
    `static`: `compileStaticRaw`, the expansion is proved for all runs, with a bound on the stack;
    `stack`: `compileCodeRaw`, the same without the bound (the result, or out of stack);
    `run`: `compileWideExpanded`, the expansion is validated by a run of the machine;
    `asm`: `compileWide` only, the theorem ends before the expansion.
    The second word says if the checks with `malloc` and `free` accept it too. -/
def classify (opts : Pipeline.Options) (path text : String) (budget : Nat) : String := Id.run do
  let some c := capture opts path text | return "refused driver"
  let temps := !objectPasses opts path c
  unless unitPasses temps opts path c do return "refused passes"
  let some _ := compileWide opts path c temps | return "refused conversion"
  let heap := if (compileStaticHeap opts path c temps).isSome then "heap"
    else if (compileCodeHeap opts path c temps).isSome then "heap-stack" else "no-heap"
  let kind := if (compileStaticRaw opts path c temps).isSome then "static"
    else if (compileCodeRaw opts path c temps).isSome then "stack"
    else if budget != 0 && (compileWideExpanded console opts path c budget temps).isSome then "run"
    else "asm"
  return s!"{kind} {heap}"

end LCC.Integration.CoverageNative

open LCC.Integration.CoverageNative in
/-- Arguments: a bound for the machine runs, and files. A file FILE.flags has the flags for FILE. -/
def main : List String → IO UInt32
  | budget :: paths => do
    for path in paths do
      let mut words : List String := []
      if ← System.FilePath.pathExists (path ++ ".flags") then
        words := ((← IO.FS.readFile (path ++ ".flags")).splitOn " ").map (·.trimAscii.toString)
      let name := (path.splitOn "/").getLast!
      IO.println s!"{name} {classify { flags := flagsOf words } path (← IO.FS.readFile path) (budget.toNat?.getD 0)}"
      (← IO.getStdout).flush
    return 0
  | _ => return 2
