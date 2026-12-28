/-
  Run the typed semantics of objects on a preprocessed C file, and the check
  of the transformation driver. See tests/object-programs.sh.

  usage: object-programs FILE.i OUTPUT

  Prints `CHECK VALUE`. CHECK is `accepted`, `late` (accepted for models that
  are local), `refused` or `rejected` (by the parser, Elab or the driver).
  VALUE is the exit status, or `none` if the program has no value. The printed
  text goes to OUTPUT.
-/
import LCC.Cparser.ObjectTempDriver
import LCC.Cparser.ObjectConsole
import LCC.Cparser.ObjectBuiltin
import LCC.Cparser.ObjectHeap

open LCC LCC.Cparser LCC.Cparser.CSemantics.Objects LCC.Driver.FrontendHook

/-- `printf` and its relatives, exact functions of math.h, builtins, `malloc` and `free`. -/
def model : Model := heap Console.library.math.builtins.model

def main : List String → IO UInt32
  | [file, output] => do
      let source ← IO.FS.readFile file
      let .ok ast := Parse.parse_string "program.c" source | IO.println "rejected none"; return 0
      let (initial, gensym) := initialEnvironment
      let .ok ((p, es), ds) := Diagnostics.Diag.run (StateT.run (Elab.elab_file ast) {initial, gensym})
        | IO.println "rejected none"; return 0
      let flags : Clflags := { option_fstruct_passing := true }
      let check := match traceTransforms flags initial es p ds with
        | .error _ => "rejected"
        | .ok (t, _) =>
            if Temp.validate p t.result.program then "accepted"
            else if Temp.validate p t.result.program {} true then "late"
            else "refused"
      -- The result of the check is known before the run; a run that is stopped leaves it here.
      IO.FS.writeFile (output ++ ".check") check
      let value ← match Temp.runLinked model 1000000000 p with
        | none => pure "none"
        | some (r, t) => do
            IO.FS.writeBinFile output (ByteArray.mk ((Console.printed t).map (·.toUInt8)).toArray)
            pure (toString (r.toNat % 256))
      IO.println s!"{check} {value}"
      return 0
  | _ => do IO.eprintln "usage: object-programs FILE.i OUTPUT"; return 2
