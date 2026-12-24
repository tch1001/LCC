/-
  The events and the result that the theorems give to each unit, after all
  static checks of `compileWide`, for check-wide.sh. The text that the unit
  prints goes to NAME.out, its result to the output, with the strongest
  theorem that applies.
-/
import LCC.Driver.Integration.ObjectStatic

namespace LCC.Integration.WideNative
open Cparser.CSemantics

/-- The code generation flags of a test file. Others are for the preprocessor. -/
def flagsOf (words : List String) : Clflags := words.foldl (init := Clflags.defaultFlags) fun f w =>
  match w with
  | "-fstruct-passing" => { f with option_fstruct_passing := true }
  | "-fpacked-structs" => { f with option_fpacked_structs := true }
  | "-funstructured-switch" => { f with option_funstructured_switch := true }
  | _ => f

structure Answer where
  value : Int32
  text : ByteArray
  /-- What is known of the expanded program.
      `static`: the answer is its only behaviour, by static checks.
      `run`: the same, by a run of the machine before and after the expansion.
      `stack`: the answer, or it runs out of stack.
      `asm`: nothing, the theorem ends before the expansion. -/
  kind : String

/-- The answer, or the first step that rejects the unit. -/
def answer (opts : Pipeline.Options) (path text : String) (steps budget : Nat) : Except String Answer := do
  let some c := capture opts path text | .error "driver"
  let temps := !objectPasses opts path c
  unless unitPasses temps opts path c do .error "passes"
  let some _ := compileWide opts path c temps | .error "conversion"
  if steps = 0 then .error "static"
  let some (r, t) := unitRun temps console.model steps c.typed | .error "value"
  let kind := if (compileStaticRaw opts path c temps).isSome then "static"
    else if budget != 0 && (compileWideExpanded console opts path c budget temps).isSome then "run"
    else if (compileCodeRaw opts path c temps).isSome then "stack"
    else "asm"
  return ⟨r, ⟨((Objects.Console.printed t).map Nat.toUInt8).toArray⟩, kind⟩

end LCC.Integration.WideNative

open LCC.Integration.WideNative in
/-- Arguments: bounds for the typed run and the machine runs, a directory,
    and files. A file FILE.flags has the flags for FILE. -/
def main : List String → IO UInt32
  | steps :: budget :: dir :: paths => do
    for path in paths do
      let mut words : List String := []
      if ← System.FilePath.pathExists (path ++ ".flags") then
        words := ((← IO.FS.readFile (path ++ ".flags")).splitOn " ").map (·.trimAscii.toString)
      let name := (path.splitOn "/").getLast!
      match answer { flags := flagsOf words } path (← IO.FS.readFile path) (steps.toNat?.getD 0)
          (budget.toNat?.getD 0) with
      | .ok a =>
        IO.FS.writeBinFile s!"{dir}/{name}.out" a.text
        IO.println s!"{name} {a.value.toNat % 256} {a.kind}"
      | .error e => IO.println s!"{name} rejected {e}"
      (← IO.getStdout).flush
    return 0
  | _ => return 2
