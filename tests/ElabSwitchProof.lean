import LCC.Cparser.ElabProof
import LCC.Driver.FrontendHook

namespace LCC.Cparser.ElabProof.SwitchTests

#print axioms TypedArm.linearize
#print axioms ArmCode.select
#print axioms ArmCode.run
#print axioms TypedArm.preserve
#print axioms checkedElab_sound

def observe (body : String) : Option (Bool × Option Int32) := do
  let text := "int main(void) {" ++ body ++ "}"
  let .ok src := Parse.parse_string "switch.c" text | none
  let (initial, gensym) := Driver.FrontendHook.initialEnvironment
  let .ok ((p, _), _) :=
    Diagnostics.Diag.run (StateT.run (Elab.elab_file src) {initial, gensym}) {} | none
  return (validate src p, (checkedElab src {initial, gensym} {}).map Prod.snd)

def check (body : String) (v : Int32) : Bool :=
  observe body == some (true, some v)

#guard check "int x = 1; switch(x) { case 0: case 1: x++; break; case 2: return 4; } return x;" 2
#guard check "int x = 2; switch(x) { default: return 8; case 2: return 3; }" 3
#guard check "int x = 3; switch(x) { case 2: return 1; default: x += 7; } return x;" 10
#guard check "int x = 0; switch(x) { case 0: ++x; case 1: x += 2; default: x *= 3; } return x;" 9
#guard check "int x = 1; switch(x) { case 0: return 5; } return x;" 1
#guard check "int x = -2; switch(x) { case -2: return 12; default: return 0; }" 12
#guard check "switch (2 + 3) { case 2 * 2 + 1: return 4; }" 4
#guard check "switch (3) { case 4: return 1 / 0; }" 0
#guard check "switch (1) { case 1: break; default: return 5; }" 0
#guard check "int x; switch (42) { ; default: { x = 7; break; } } return x;" 7
#guard check "switch (4) {} return 3;" 3
#guard observe "switch (1) { case 1: return 1 / 0; }" == some (true, none)
#guard observe "switch (1) { case 1: return 9; default: return 0u; }" == some (false, none)
#guard observe "switch (1) { case 1: while (0) {} }" == some (false, none)
#guard observe "switch (1) { case 1: return 1; case 1: return 2; }" == some (false, none)

private def here : loc := ⟨"switch.c", 1⟩
private def label : statement := .CASE (.CONSTANT (.CONST_INT "1")) (.BREAK here) here
private def target (n : Int) (ty : C.typ) : C.stmt :=
  let l : C.location := ("switch.c", 1)
  let e := C.exp.mk (.EConst (.CInt 1 .IInt "1")) intTy
  .mk (.Slabeled (.Scase (.mk (.ECast ty e) intTy) n) (.mk .Sbreak l)) l

#guard (checkArm [] label (target 1 intTy)).isSome
#guard !(checkArm [] label (target 2 intTy)).isSome
#guard !(checkArm [] label (target 4294967297 intTy)).isSome
#guard !(checkArm [] label (target 1 (.TInt .IUInt []))).isSome
#guard !uniqueLabels (.BLOCK [label, label] here)
#guard !uniqueLabels (.BLOCK [.DEFAULT label here, .DEFAULT (.BREAK here) here] here)

end LCC.Cparser.ElabProof.SwitchTests
