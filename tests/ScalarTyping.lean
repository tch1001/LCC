/-
  Values of the scalar semantics and their types: axiom audits, and
  checks that the premises hold on trees from the real driver.
-/
import LCC.Cparser.ScalarTyping
import LCC.Driver.FrontendHook

namespace LCC.Cparser.CSemantics.Scalars.TypingTests
open Driver.FrontendHook

/-- The premises of `shape_typed` for the unit given to C2C. -/
def premises (src : String) : Bool :=
  match Parse.parse_string "typing.c" src with
  | .ok ast =>
      let (initial, gensym) := initialEnvironment
      match Diagnostics.Diag.run (StateT.run (Elab.elab_file ast) {initial, gensym}) with
      | .ok ((p, es), ds) =>
          match transformWithDebug {} initial es p ds with
          | .ok (q, _) => shape q.program && lowered q.program
          | _ => false
      | _ => false
  | _ => false

#guard premises "int f(int n); unsigned char g(long long x){int t=f(3); {_Bool t=x; x+=t;} return x;} int f(int n){switch(n){case 1: goto l; default: n--;} l: return g(n);} int main(void){return f(2);}"
#guard !premises "int a[2]; int main(void){return a[0];}"
#guard !premises "int f(int *p){return 1;} int main(void){return 0;}"

/-- The unit from Elab still has blocks, so the claim is for the tree after the passes. -/
example : ¬ lowered [⟨.Gfundef
    { fd_storage := .Storage_default, fd_inline := false, fd_name := ⟨"main", 1⟩, fd_attrib := [],
      fd_ret := .TInt .IInt [], fd_params := [], fd_vararg := false, fd_locals := [],
      fd_body := ⟨.Sblock [], ("", 0)⟩ }, ("", 0)⟩] := by decide

#print axioms cast_num
#print axioms binary_sound
#print axioms unary_sound
#print axioms expressions_typed
#print axioms run_typed
#print axioms resume_typed
#print axioms runFun_typed
#print axioms shape_sigs
#print axioms call_typed
#print axioms shape_typed

end LCC.Cparser.CSemantics.Scalars.TypingTests
