import LCC.Driver.Integration.CallTyped

/-! The unchanged 08_recursion.c, with 22,611 activations. The expansion
    check runs both machines, which takes a few minutes here. -/

namespace LCC.Integration.CallRecursionTests

private def result : Option (Int32 × Int32) := do
  let c ← capture {} "08_recursion.c" (include_str "../c/08_recursion.c")
  let q ← compileCallUnit {} "08_recursion.c" c 1000000
  let r ← Cparser.CSemantics.Calls.runProgram 64 c.typed
  let s ← AsmexpandProof.start q
  let actual ← AsmexpandProof.targetRun q 1000000 s
  return (r, actual)

#guard result == some (85, 85)

end LCC.Integration.CallRecursionTests
