import LCC.Driver.Integration.CallTyped

namespace LCC.Integration.CallTypedTests

/-- Exercise the original input files from Elab to the expanded program.
    Re-run the expanded machine as an independent regression check. -/
private def returns (text : String) (steps := 64) (budget := 4096)
    (opts : Pipeline.Options := {}) : Option Int32 := do
  let c ← capture opts "calls.c" text
  let q ← compileUnit opts "calls.c" c budget
  let r ← Cparser.CSemantics.Calls.runProgram steps c.typed
  let s ← AsmexpandProof.start q
  let actual ← AsmexpandProof.targetRun q budget s
  guard (actual == r)
  return r

private def files : List String :=
  [include_str "../c/01_return42.c", include_str "../c/02_arith.c",
   include_str "../c/03_if_while.c", include_str "../c/04_for_break_continue.c",
   include_str "../c/05_switch.c"]

#eval files.map returns
#eval (capture {} "calls.c" files[4]!).map fun c => (callPasses {} "calls.c" c, Cfrontend.C2CProof.Calls.callProgram c.tr.cAst, (compileExpanded {} c.tr 10000).isSome)

end LCC.Integration.CallTypedTests
