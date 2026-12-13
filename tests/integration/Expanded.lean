import LCC.Driver.Integration.Expanded

namespace LCC.Integration

#print axioms compileExpanded_iff
#print axioms compileExpanded_render
#print axioms compileExpanded_correct
#print axioms compileExpanded_returns

/-- Exercise the real frontend, oracle instantiation, expansion and validator. -/
def expandedTest (text : String) (g := false) (fuel := 100) : Bool :=
  let opts : Pipeline.Options := { flags := { option_g := g } }
  match Driver.FrontendHook.run { flags := opts.flags } "expanded.c" text with
  | .ok (tr, _) => (compileExpanded opts tr fuel).isSome
  | .error _ => false

#guard expandedTest "int main(void) { return 42; }"
#guard expandedTest "int main(void) { int x = 6; return x * 7; }"
#guard !expandedTest "int main(void) { return 42; }" false 0
#guard !expandedTest "int main(void) { return 42; }" true
#guard !expandedTest "int main(void) { while(1) {} }"

end LCC.Integration
