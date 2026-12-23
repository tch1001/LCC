/-
  Units with objects in memory as a language for the driver: globals,
  statics, pointers, arrays, structures, strings, function pointers and
  floating point.
-/
import LCC.Driver.Integration.SourceLanguage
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
    `X`. -/
def linked (X : CSemantics.Objects.Model) : Language (Int32 × Trace) where
  eval := ElabProof.Objects.behave X
  mono := ElabProof.Objects.behave_mono
  validate := ElabProof.Objects.validate
  run n p := CSemantics.Objects.runLinked X n p
  sound ok := ElabProof.Objects.validate_behave ok X

end LCC.Integration.Source
