# Typed C loops through the x86-64 driver

## 2026-12-14 · Captured frontend and exact machine outcomes

`LCC.Driver.Integration.LoopTyped` instantiates `convertLoop_correct`
with the actual converter input from `Integration.Execution`, including
the replayed debug state, Unblock events, atom table and diagnostics.
Equality of the two calls identifies the exact translated program. The
proof leaves no assumption about successful Csyntax evaluation.

* `Execution.loop_csem` takes an actual execution, entry name main,
  `Cfrontend.C2CProof.Direct.Loops.loopProgram c.tr.cAst` and
  `Cparser.CSemantics.Loops.runProgram n c.tr.cAst = some r`. Every Csem
  behavior is silent termination with r and this behavior exists.
* `Execution.loop_asm` adds successful `traceResult` and proves the same
  characterization of pre-expansion Asm. The allocator and other oracles
  come from the actual driver.
* `Execution.loop_expanded` takes `compileExpanded opts c.tr fuel = some q`
  instead of a trace result and proves the corresponding iff for q.
* `compileLoops opts c n fuel` pairs a successful source run with the
  checked expansion. It never compares the typed result with either Asm
  execution. `compileLoops_sound` requires an actual frontend execution
  for c and proves all three characterizations, the concrete compiler
  and expansion equations, and the composed backward simulation.

The check is optional. Entry must be main, debug expansion is refused,
source execution and both assembly executions must finish within their
respective budgets, and the C2C direct grammar restricts typed programs
to signed integer locals, pure tests, supported updates and structured
control. These results are parametric in the standard ExternalCalls
interface. They start at the post-transformation typed tree. Earlier
source preservation and later assembly text, linking and execution of
bytes require separate proofs.

Ran both commands through the shared lean-job wrapper.

* `lake build LCC.Driver.Integration.LoopTyped LCC` passed (2364 jobs).
* `lake env lean tests/integration/LoopTyped.lean` passed ten guards and
  five axiom reports using only propext, Classical.choice and Quot.sound.
  Four guards read the unchanged corpus files 01 through 04 via include_str.
  They ran the actual frontend, source evaluator, traced backend, expansion
  validator and expanded machine. All passed with 1024 units per budget,
  without extending the grammar. Six rejections cover insufficient source
  or target fuel, debug expansion, non-main entry, an infinite loop and an
  uninitialized local read.

Next establish monotonicity and result uniqueness as both budgets grow,
and relate success to concrete runs at their accepted budget.
