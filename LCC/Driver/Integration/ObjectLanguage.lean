/-
  Units with objects in memory as a language for the driver: globals,
  statics, pointers, arrays, structures, strings, function pointers and
  floating point.
-/
import LCC.Driver.Integration.SourceLanguage
import LCC.Driver.Integration.ObjectResults
import LCC.Cparser.ElabObjectComplete

namespace LCC.Integration.Source

open Cparser

def objects : Language where
  eval := ElabProof.Objects.evalProgram
  mono := ElabProof.Objects.evalProgram_mono
  validate := ElabProof.Objects.validate
  run n p := CSemantics.Objects.runProgram n p
  sound ok := (ElabProof.Objects.validate_sound ok).2

/-- The same with calls of functions that the unit does not define. The
    result is the exit value and the events, if these functions behave like
    `X`. With `temps`, functions of the unit can return structures. -/
def linked (X : CSemantics.Objects.Model) (temps : Bool := false) : Language (Int32 × Trace) where
  eval n src := ElabProof.Objects.behave X n src temps
  mono := ElabProof.Objects.behave_mono
  validate := match temps with
    | true => ElabProof.Objects.validateTemps
    | false => ElabProof.Objects.validate
  run n p := unitRun temps X n p
  sound ok := match temps with
    | true => ElabProof.Objects.validateTemps_behave ok X
    | false => ElabProof.Objects.validate_behave ok X

end LCC.Integration.Source
