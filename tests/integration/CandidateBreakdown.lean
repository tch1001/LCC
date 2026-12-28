/-
  Report the verified checker's first rejection for each supplied unit.
  Later columns are independent probes of the actual driver transcript.
  No probe repairs a rejection. Input files are data, never executed.
-/
import LCC.Driver.Integration.CandidateAudit
import LCC.Driver.Integration.Emit
import LCC.Cfrontend.C2CLoopProgram
import LCC.X86.Binary.Check

open LCC LCC.Integration LCC.Cparser

private def stage : CandidateAudit.Stop → String
  | .source => "source-directives"
  | .directives => "preprocess"
  | .transcript => "candidate-spelling"
  | .spelling => "spelling-mismatch"
  | .canonical => "render"
  | .parser => "canonical-parse"
  | .frontend => "driver"
  | .main => "source-shape"
  | .typedMain => "typed-shape"
  | .statements => "typed-statements"
  | .candidateTyping => "candidate-typing"
  | .transforms => "transforms"
  | .converter => "conversion"
  | .expansion => "expansion"
  | .frame => "constant-frame"
  | .printer => "assembly-readback"
  | .binary => "binary"

/-- On the empty-header profile the first active include always stops
    preprocessing. Only report it after replaying preceding directives. -/
private def missingHeader (src : String) : Option String := do
  let env : Preprocess.Env := {}
  let lines ← Preprocess.readSource env.file src
  let mut s : Preprocess.State := { defs := Preprocess.initialDefs env }
  let mut fuel := env.fuel
  for line in lines do
    guard (fuel > 0)
    fuel := fuel - 1
    let (next, action) ← Preprocess.step env.fuel s line
    match action with
    | .includeFile name =>
      guard (env.headers.lookup name).isNone
      return name
    | .emit _ => s := next
  none

private def yes (b : Bool) := if b then "yes" else "no"

private def frame (p : Asm.program) : Bool := Id.run do
  let some (.Gfun (.Internal fn)) := PTree.get p.prog_main (prog_defmap p) | return false
  let some n := Binary.mainLiteral fn | return false
  return decide (fn.fn_code = Binary.constantMain n)

private def probes (path txt : String) (obj exe : ByteArray) (fuel : Nat) :
    IO (List String) := do
  let some c := capture {} path txt | throw (IO.userError s!"cannot capture {path}")
  let .ok p := traceResult {} c.tr | throw (IO.userError s!"cannot compile {path}")
  let .ok q := expand {} c.tr p | throw (IO.userError s!"cannot expand {path}")
  let st := c.tr.c2cState
  let cfg := Pipeline.printerConfig (Pipeline.withExpanderAtoms st.atoms) {} st.decl_atom
  let names := Binary.names st.atoms
  let t := c.tr.cAst
  return [
    yes (ElabProof.validate c.parsed c.typed),
    yes (TransformProof.validate c.typed t),
    yes (Cfrontend.C2CProof.validate t c.tr.csyntax).isSome,
    yes (Cfrontend.C2CProof.Direct.Loops.loopProgram t),
    yes (CSemantics.Loops.runProgram fuel t).isSome,
    yes (AsmexpandProof.check fuel p q),
    yes (frame q),
    yes (PrintAsmProof.check cfg q (PrintAsm.renderProgram cfg q)),
    yes (Binary.validate names q obj exe)]

def main (paths : List String) : IO Unit := do
  if paths.isEmpty then throw (IO.userError "expected artifact paths")
  let fuel := 1024
  IO.println (String.intercalate "\t" ["source", "first-stop", "missing-header",
    "typed", "transforms", "c2c", "loop-shape", "loop-run", "expanded",
    "constant-frame", "readback", "elf"])
  for path in paths do
    let stem := (path.dropEnd 2).toString
    let name := (System.FilePath.mk stem).fileName.getD stem
    let raw ← IO.FS.readBinFile ("tests/c/" ++ name)
    let txt ← IO.FS.readBinFile path
    let obj ← IO.FS.readBinFile (stem ++ ".o")
    let exe ← IO.FS.readBinFile (stem ++ ".exe")
    let some source := withSourceBytes raw some | throw (IO.userError s!"invalid source {name}")
    let some candidate := withSourceBytes txt some | throw (IO.userError s!"invalid transcript {name}")
    let outcome := CandidateAudit.inspect {} fuel {} path source candidate obj exe
    let stop := match outcome with
      | .error reason => stage reason
      | .ok _ => "accepted"
    let header := if stop == "preprocess" then (missingHeader source).getD "-" else "-"
    let flags ← probes path candidate obj exe fuel
    IO.println (String.intercalate "\t" ([name, stop, header] ++ flags))
    (← IO.getStdout).flush
