/-
  Units with objects in memory as a language for the driver: globals,
  statics, pointers, arrays, structures, strings and function pointers.
  The atoms of tags are fixed by the program from the elaborator.
-/
import LCC.Driver.Integration.SourceLanguage
import LCC.Cparser.ElabObjectComplete

namespace LCC.Integration.Source

open Cparser

def objects : Language where
  eval := ElabProof.Objects.evalProgram
  mono := ElabProof.Objects.evalProgram_mono
  validate := ElabProof.Objects.validate
  run n p := CSemantics.Objects.runProgram n p (ElabProof.Objects.numbered p)
  sound ok := (ElabProof.Objects.validate_sound ok).2

end LCC.Integration.Source
