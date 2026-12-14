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

## 2026-12-14 · Stable results and exact machine runs

`C2CLoopFuel` proves `run_increase` for arbitrary transformed typed
statements, including store changes and abrupt control. It also proves
`CSemantics.Loops.Returns`, defined by success for some finite budget,
is single-valued and equivalent to success at every sufficiently high
budget. Any successful result of the earlier loop-free evaluator is a
finite return in this sense.

`LCC.Driver.Integration.LoopRuns` combines the source proof with the
expansion validator's monotonicity. `compileLoops_increase` allows both
budgets to grow independently. `compileLoops_unique` shows any two
successful checks give identical source results and identical programs.
`Execution.loop_behavior` characterizes expanded behaviors in terms of
finite source returns without choosing a source budget.
`LoopResult.runs` and `Execution.loop_runs` recover both machine entry
states and both actual successful executions at the accepted budget, with
the typed C result. The proof first uses the checked expansion to relate
the machine results. It then applies pre-expansion semantic preservation
to identify that result with the typed source.

Built both integration modules, C2CLoopFuel and LCC together (2366 jobs).
`lake env lean tests/integration/LoopRuns.lean` passed six guards and
eleven standard-only axiom reports. Unchanged 03 and 04 passed with
source budgets 64 and 128 respectively and a common machine budget of
1024, including checks with increased bounds. Two additional programs
exercise continue and return, and two checks reject insufficient fuel.
The same upstream and downstream gaps remain. Next derive frontend
success directly from conditions ending before conversion.

## 2026-12-14 · Frontend success from conditions before C2C

Split the direct program proof into `loopProgram_converts` and
`InstalledProgram.exits`, retaining the `convertLoop_correct` API.
Recognition alone now guarantees actual C2C success, preservation of
the compiled body property and existence of a valid Csem initial state.
It requires no source budget, evaluation result or external-call model.
Deriving a return still requires a successful typed source run.

`LCC.Driver.Integration.LoopPrefix` runs the real text checks, parser,
Elab, removal replay, C-to-C transformations, diagnostic checkpoints
and transformed grammar check. `checkLoopPrefix_iff` proves this prefix
succeeds exactly when the real frontend succeeds on the same input, the
entry and grammar checks pass, and the capture projects to the same
parsed and elaborated trees, state, transformed tree and Unblock events.
`checkLoopPrefix_csem` derives the real execution and behavior from
this check and a finite typed return. `observeLoops` requires that return
and never invokes the converter. `observeLoops_compile` connects it to
the actual checked backend on that input. No claim about the source
meaning of earlier passes follows from these equations alone.

Five modules and LCC built (2367 jobs). Rechecked the existing loop
program tests and the round-two tests. The new fifteen guards include
unchanged 01–04, a line marker, non-default transformation flags and
preprocessing, parse and elaboration failures. Unblock under -g inserted
debug calls outside the grammar, so a successful frontend in that mode
was correctly rejected by the syntax check. A divergent body, a read
of an uninitialized local and an exhausted computation all passed the
translation-only check and failed the semantic observation. Ten new
axiom reports use only the standard three. Next give finite execution
a budget-free inductive characterization of the loop rules.

## 2026-12-14 · Inductive finite typed-C semantics and driver theorem

`C2CLoopBigstep` gives relational rules for sequence, branch, break,
continue, while, do-while and for, including all ways an iteration can
finish. The rules use the original partial expression, action and leaf
semantics. They do not refer to evaluation fuel or generated code.
`CSemantics.Loops.Executes` derives the outcome and local store of a
statement. `Derives` requires a unique entry, the correct main signature,
successful local declarations and a finite body return. `executes_iff`
and `derives_iff` prove soundness and completeness with respect to the
typed evaluator. A successful run always has a derivation. Every finite
derivation succeeds at some budget, and therefore every larger budget.
Outcomes are unique.

`LCC.Driver.Integration.LoopDerivation` uses these rules directly.
`LoopResult.behaviors` identifies the exact trace and expansion results
and proves all three behavior sets equivalent to `LoopBehavior`, defined
by the typed derivation alone. `checkLoopPrefix_complete` starts with
the syntax prefix and a derivation. It proves real frontend success,
exact Csem agreement and eventual acceptance by the typed observation.
Any successful checked expansion of the same capture then gives the
whole compiler result. No unbounded compiler success is claimed.

All seven changed modules and LCC built (2369 jobs). The standalone
`lcc` build passed (670 jobs). `tests/integration/LoopDerivation.lean`
proved three general examples and eleven additional standard-only axiom
reports. Across the four new Lean test files the total is 31 guards and
37 axiom probes. The existing loop program tests and the original five
proof boundary queries also passed. No test inputs were edited.

Using the CompCert checkout specified for this worktree, the native
`tests/run.sh 01_return42 02_arith 03_if_while 04_for_break_continue`
reported four byte-identical listings and four matching exit statuses
and outputs. A separate transcript smoke test fed each marker-bearing
`lcc -E` output into `observeLoops`, `capture`, `compileLoops` and
`AsmexpandProof.targetRun` with budgets of 1024. Typed and expanded
results were 42, 30, 83 and 100 respectively, matching the native runs.

The optional checks do not change the production driver. General C,
unbounded or diverging computations, call semantics and debug annotation
effects are outside the proof. This lane begins with the transformed
typed program and ends at the expanded Asm model. The next integration
step uses separate upstream results to derive the typed observation
and downstream results to relate it to checked linked-image execution.
