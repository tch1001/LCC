import LCC.Cparser.TransformProof
import LCC.Cparser.TransformDriverProof
import LCC.Cparser.SwitchNormProof

namespace LCC.TransformValidationTest
open Cparser Cparser.TransformProof Driver.FrontendHook

private def transform (src : String) (flags : Clflags := {}) :
    Option (C.program × C.program × Bool) := do
  let .ok ast := Parse.parse_string "transform.c" src | none
  let (initial, gensym) := initialEnvironment
  let .ok ((p, es), ds) := Diagnostics.Diag.run
    (StateT.run (Elab.elab_file ast) {initial, gensym}) | none
  let .ok (q, _) := Diagnostics.Diag.run (transformWithDebug flags initial es p) ds | none
  return (p, q.program, checkTransforms flags initial es p ds)

private def check (src : String) (n : Int) (flags : Clflags := {}) : Bool :=
  match transform src flags with
  | some (p, q, stages) => stages && TransformProof.validate p q && CSemantics.evalProgram p == some (I32.repr n)
  | none => false

private def locals := "int main(void){int x=40; {int x=0; x=x+2;} return x+2;}"
private def branches := "int main(void){int x=2; if(x<3) x=7; else x=8; return x*6;}"
private def altered := "int main(void){int x=40; {int x=0; x=x+2;} return x+3;}"
private def discarded := "int main(void){int x=1/0; return 42;}"
private def ret42 := "int main(void){return 42;}"
private def retSum := "int main(void){return 40+2;}"

#guard check ret42 42
#guard check "int main(void){int x=6; x*=7; ++x; x--; return x;}" 42
#guard check "int main(void){int x=1; switch(x){case 1:x+=41; break;} return x;}" 42
#guard check locals 42
#guard check branches 42
#guard check locals 42 {option_fpacked_structs := true}
#guard check locals 42 {option_fstruct_passing := true}
#guard check branches 42 {option_fpacked_structs := true, option_fstruct_passing := true}
#guard check "int main(void){return 0 && (1/0);}" 0

-- Later matching cases have priority over an earlier default. A break
-- returns to the continuation, and the last label can fall through.
#guard check "int main(void){int x=1; switch(x){default:return 5;case 1:x=40;case 2:x=x+2;break;}return x;}" 42
#guard check "int main(void){switch(-1){case 5: return 9;case -1:return 7;}return 2;}" 7
#guard check "int main(void){switch(5){case 1:case 2:return 3;default:return 4;}return 0;}" 4
#guard check "int main(void){switch(5){case 1:return 3;}return 8;}" 8

private def refuses (a b : String) : Bool :=
  match transform a, transform b with
  | some (p, _), some (_, q, _) => !TransformProof.validate p q
  | _, _ => false

#guard refuses locals altered
#guard refuses discarded ret42
-- The two answers coincide, while the symbolic computations differ.
#guard refuses retSum ret42
#guard refuses "int main(void){int x;return x;}" ret42

#guard match transform "int main(void){int x;return x;}" with
  | some (_, _, false) => true
  | _ => false

#print axioms SwitchNorm.groupSwitch_dispatch
#print axioms SwitchNorm.normalizeSwitch_structured
#print axioms TransformProof.reifySwitch_correct
#print axioms TransformProof.reifyStmt_correct
#print axioms TransformProof.reifyProgram_correct
#print axioms TransformProof.validate_eq
#print axioms TransformProof.validate_sound
#print axioms traceTransforms_erase
#print axioms transformWithDebug_validated
end LCC.TransformValidationTest
