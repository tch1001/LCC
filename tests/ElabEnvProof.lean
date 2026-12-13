import LCC.Cparser.ElabEnvProof

namespace LCC.Cparser.ElabProof.EnvTests

#print axioms lookup_add
#print axioms find_add
#print axioms LocalScope.push
#print axioms enter_auto_base
#print axioms Bounded.fresh_scope
#print axioms enter_auto_run
#print axioms LocalScope.enter

private def here : loc := ⟨"scope.c", 1⟩

/-- The outer variable has a different type so that finding it by stamp
    also checks the type association after the local is introduced. -/
def shadow (count : Nat) : Bool := Id.run do
  let outer : C.ident := ⟨"x", count⟩
  let env := Env.add_ident Env.empty outer .Storage_auto (.TInt .IUInt [])
  let action : Elab.ElabM Bool := do
    let nested ← Env.new_scope env
    let (i, _, next, _, linked) ← Elab.enter_or_refine_ident true here nested "x" .Storage_auto intTy
    let .ok (resolved, .II_ident .Storage_auto (.TInt .IInt [])) := Env.lookup_ident next "x"
      | return false
    let .ok (.II_ident .Storage_auto (.TInt .IUInt [])) := Env.find_ident next outer
      | return false
    let .ok (restored, _) := Env.lookup_ident (Env.add_types env next) "x" | return false
    return !linked && i == resolved && i.stamp == count + 1 && restored == outer &&
      !Env.in_current_scope next outer && Env.in_current_scope next i &&
      Elab.redef Env.lookup_ident next "x"
  let .ok ((result, st), _) :=
    Diagnostics.Diag.run (StateT.run action {gensym := ⟨count⟩}) {} | return false
  return result && st.gensym.next == count + 1

#guard shadow 1
#guard shadow 120
#guard shadow 18446744073709551616

end LCC.Cparser.ElabProof.EnvTests
