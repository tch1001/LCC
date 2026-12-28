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
    `heap`: `compileStaticHeap` and not the former: the same with `malloc` and `free`;
    `stack`: `compileCodeRaw`, without the bound (the result, or out of stack);
    `heap-stack`: `compileCodeHeap` and not the former;
    `run`: `compileWideExpanded` alone, the expansion is validated by a run of the machine;
    `asm`: `compileWide` only, the theorem ends before the expansion.
    `stack+run`, `heap-stack+run`: `compileWideExpanded` accepts the unit as well. -/
def classify (opts : Pipeline.Options) (path text : String) (budget : Nat) : String := Id.run do
  let some c := capture opts path text | return "refused driver"
  let temps := !objectPasses opts path c
  unless unitPasses temps opts path c do return "refused passes"
  let some _ := compileWide opts path c temps | return "refused conversion"
  if (compileStaticRaw opts path c temps).isSome then return "static"
  if (compileStaticHeap opts path c temps).isSome then return "heap"
  let run := budget != 0 && (compileWideExpanded console opts path c budget temps).isSome
  let also := if run then "+run" else ""
  if (compileCodeRaw opts path c temps).isSome then return "stack" ++ also
  if (compileCodeHeap opts path c temps).isSome then return "heap-stack" ++ also
  if run then return "run"
  return "asm"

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
