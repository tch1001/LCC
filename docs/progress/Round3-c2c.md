# Direct calls through C2C, Csem and expanded assembly

## 2026-12-24 · Calls inside expressions under every evaluation order

`LCC.Cfrontend.C2CCallMemory` defines `Grows m m'`: every block valid in m has the same
permissions and contents in m'. Allocation, stores in blocks newer than m and freeing such
blocks preserve it. `Owned e m₀ m` is the invariant of an activation that started in m₀: its
environment holds freeable, pairwise distinct int blocks, all invalid in m₀.
`Owned.release` shows that leaving the function gives back a memory that `Grows` from m₀.

`LCC.Cfrontend.C2CCallExpr` gives Csyntax expressions with calls a value (`Den`), relative to
a relation R for call results. The rules fix no order. `Den.exits` proves that *every* Csem
reduction sequence, with operands interleaved and calls entered at any point a context allows,
silently reaches this value in a grown memory, provided calls satisfy `Returns ge R` for every
continuation. Cstrategy is not used. The proof is by the number of reductions left in this
activation: a step either stays in the activation, or enters a call whose return fills the hole
in a memory where the other operands still have the values they had (`Den.context`, `Den.grow`).

## 2026-12-24 · Whole units of int functions with direct calls

Semantic proofs, all without a converter output, a validator or an evaluator as premise:

- `convertCalls_correct` (`LCC/Cfrontend/C2CCallProgram.lean`). If `callProgram p` holds (a
  syntactic check, `unitCheck [] p`) and the typed semantics gives p the result r
  (`CSemantics.Calls.Returns p r`), then the driver's converter succeeds, installs every function
  under the atom of its name, and
  `∀ beh, ProgramBehaves (Csem.semantics tp) beh ↔ beh = .Terminates E0 r`.
  All evaluation orders are covered, since Csem itself is analysed and no Cstrategy is used.
- `convert_unit` is the part about conversion alone. It needs no typed result.
- `Linkage.returns` (`C2CCallRun.lean`) is the induction on call depth. An activation touches
  only blocks of its own, so the operands of a caller keep their values.
- `Execution.call_result`, `CallResult.behaviors`, `compileCallUnit_result`,
  `compileCallUnit_behaviors` (`LCC/Driver/Integration/CallTyped.lean`). For a driver execution,
  Csem, the compiler's Asm and the expanded Asm all have exactly the behaviours that the typed
  rules give to the unit from Elab.

Names in a body do not need a fixed table: the first recursive call interns the name of the
function itself. `Ready` and `Conv` (`C2CCallNames.lean`) fix the atom in advance and allow
this one addition.

Checked validation: `compileExpanded` executes the pre-expansion and the expanded program
(`AsmexpandProof.check`), as for loops. The step from Asm to expanded Asm therefore needs a
machine budget and takes time in proportion to the run. `callPasses` (lane typed) compares the
stages of `transformWithDebug` statically.

Scope of `callProgram`: int functions with int parameters, default storage, no attributes; a
function is defined before its use or is the function itself; a prototype has simple types and no
definition in the same unit; block-local declarations have been hoisted; switches are normalized;
a called function has none of the names that C2C treats as builtins (`specialNames`) and is not
hidden by a parameter or local; assignments occur only as expression statements or for clauses.

Tests (not proofs): `tests/C2CCalls.lean`, `tests/integration/CallTyped.lean`,
`tests/integration/CallRecursion.lean` (about two minutes) and
`tests/integration/check-calls.sh`. The unchanged files 01-05, 07 and 08 are accepted with the
results 42, 30, 83, 100, 83, 82 and 85. The script compares them with native LCC and GCC runs;
`FULL=1` adds 08. Division by zero, `INT_MIN % -1`, shifts out of range, uninitialized reads, a
missing return value and endless recursion have no typed result and are rejected. The theorems
depend on `propext`, `Classical.choice` and `Quot.sound` only.

## 2026-12-24 · The scalar fragment: all integer types, side effects in operands, goto, prototypes

The fragment is the one of lane typed (`Cparser.CSemantics.Scalars`): `_Bool` to `unsigned long
long`, assignments and `++`/`--` anywhere inside expressions, comma, conditionals, casts, goto,
switch with fallthrough, functions that call each other through prototypes.

Now evaluation order matters: `f(i++, j--)` has several reduction sequences with different
intermediate memories. The argument is a frame rule instead of an ordering:

- `LCC/Cfrontend/C2CScalarExpr.lean` describes the memory by the values of its cells and gives an
  expression a result, the cells it may touch and the cells it writes (`Den`). Two unsequenced
  operands need `Apart` footprints. `Den.context` and `Den.exits` (`C2CScalarOrder.lean`) show
  that then every Csem execution, in any interleaving, reaches the one described result.
- `runs_exp` (`C2CScalarDen.lean`) derives this description from the typed left-to-right
  evaluation. The typed rules give no value where the footprints overlap, so `x = x++` and
  `x++ + x` never get here. **The result is unique exactly under this side condition**: for a
  unit with a typed result, all orders agree; without the condition Csem has several behaviours
  or gets stuck. (The converse is not proved. One case that C defines, `x = (x++, x+1)`, is
  rejected by the typed rules, which ignore the sequence point inside the operand.)
- `C2CScalarStmt.lean`, `C2CScalarJump.lean`: loops, switch arms and goto. `Jumps` says that
  `find_label` and the typed `resume` find the same place, with a continuation that behaves like
  the rest of the statement. `sound` is the theorem for all statements.
- `C2CScalarFunction.lean`: `Linkage.returns` by induction on call depth, for any call graph.
- `C2CScalarTree.lean`, `C2CScalarConvert*.lean`, `C2CScalarFundef.lean`, `C2CScalarUnit.lean`:
  the real converter. `Conv c g` says that the monadic converter c succeeds and that its output
  is `g F` for the final names F, so all statements about the output are about one fixed tree.
- `convertScalars_correct` (`C2CScalarProgram.lean`): if `scalarProgram p` holds (a syntactic
  check) and `CSemantics.Scalars.Returns p r`, then the driver's converter succeeds, installs
  every function, and `ProgramBehaves (Csem.semantics tp) beh ↔ beh = .Terminates E0 r`.
- `compileScalars_levels`, `compileScalars_behaviors`
  (`LCC/Driver/Integration/ScalarTyped.lean`): for a driver execution and a typed result of the
  unit from Elab, the same exact behaviours for Csem, the compiler's Asm and the expanded Asm.
  `Levels` and `levels` are independent of the fragment.

Checked validation: `scalarPasses` (static comparison of the C-to-C stages, lane typed) and the
expansion check, which runs both programs on a machine budget.

Scope of `scalarProgram`: `shape` and `lowered` of lane typed; switch bodies normalized as
SwitchNorm leaves them; prototypes over simple types; no function with a name that C2C treats as
a builtin (`specialNames`). Functions declared `extern` before their definition, and static
functions, are outside (`Scalars.header`).

Tests (not proofs): `tests/integration/ScalarTyped.lean` and `tests/integration/check-scalars.sh`.
The unchanged files 01-08, 16, 17, 32 and 34 give 42, 30, 83, 100, 83, 85, 82, 85, 34, 84, 71 and
72, equal to native LCC and GCC runs, with three more units (mutual recursion, a goto loop on
`unsigned long long`, narrow types with side effects). 08 needs `FULL=1` and about two minutes;
32 needs a larger interpreter stack, which the script sets. Undefined and unsequenced programs
are rejected. Theorems depend on `propext`, `Classical.choice` and `Quot.sound` only.

## 2026-12-24 · Objects in memory: globals, pointers, arrays, structures, floats, function pointers

The typed semantics is `CSemantics.Objects` of lane typed. Everything between Elab and expanded
Asm is covered by `compileObjects_levels` and `compileObjects_behaviors`
(`LCC/Driver/Integration/ObjectTyped.lean`): if the unit from Elab has the typed result r and
`compileObjects` returns q, then the converted unit has exactly the behaviour
`.Terminates E0 r` in Csem, in the Asm of the compiler and in the expanded Asm q.

Semantic proof, for all programs and all evaluation orders of Csem:

- `expr_runs` (`C2CObjectValue.lean`): every Csem reduction sequence of a translated expression
  comes to the typed value and the typed memory, up to block numbers. `Den.runs`
  (`C2CObjectOrder.lean`) does the interleaving. Operands may run in any order, calls may start
  at any point that a context allows, and other operands may have run before, partly or not at
  all.
- `call_moved` (`C2CObjectMove.lean`): the effect of a call does not depend on the moment at which
  it starts, as long as the bytes in its log have not changed.
- `sound` (`C2CObjectJump.lean`): statements, with goto and switch into any place.
- `activation`, `Linked.calls` (`C2CObjectFunction.lean`): whole calls, by induction on the depth.
- `place_sized` (`C2CObjectImage.lean`): each definition and each literal has exactly its bytes and
  rights in the typed start memory.

**When is the result unique?** The typed evaluator keeps a log of the bytes that an operand reads
and writes. Two operands without an order between them, the arguments of a call included, need logs
without a conflict: no byte is written by one and read or written by the other. This is the
condition `apart`. If it holds during the whole typed run, the proof shows that every evaluation
order gives the same result. If it fails, the evaluator returns nothing, and no theorem applies.
So `f() - f()` with `int f(void) { return ++g; }` is rejected. Csem gives it -1 and 1, and C
allows both. The condition is sufficient and not necessary: `f() + f()` has one result and is
rejected as well. Calls that only read common data are accepted.

Checked validation, once for each unit (`objectUnit`, `C2CObjectProgram.lean`):

- The converter's output is compared with the pure translation of each function (`trFun`), and the
  composites with the typed ones.
- `Genv.init_mem` of the converted unit is compared with the typed start memory: size and rights of
  each object, and each byte, with pointers renamed (`fits`). For this the check evaluates the
  initializers. It runs no function.
- Atoms are taken from the converter's final table. Nothing is assumed about the table.
  `Returns.atoms` of lane typed shows that the choice does not matter.

So it is proved that an accepted output is right, and not that C2C always succeeds. The scalar and
int fragments above keep their proofs of conversion without a check. The passes before C2C
(`objectPasses`) and the expansion are checked as before.

`fastCheck` (`LCC/X86/AsmexpandProof/Fast.lean`) equals `check` (`fastCheck_eq`), but keeps the
registers in a table. `compileExpanded` now uses it. The old run got slower with each step: 26 took
more than a minute and now takes 0.4 s.

Tests (not proofs): `tests/integration/ObjectTyped.lean` has 61 checks of accepted and rejected units, among
them the 22 unchanged corpus files, and the axiom checks. `tests/integration/check-objects.sh` compares
01-07, 09, 10, 12, 13, 16-18, 20, 23-26, 29, 31-35 and two more units with native LCC and GCC runs;
`FULL=1` adds 08 and 28, but the run of these two over objects has not been completed yet; 08 is
proved and compared in the scalar fragment. 160 units of the random generator of lane elab passed `objectPasses` and
`objectConversion`. For 60 of them the machine check ran as well: 58 were accepted, with the results
of GCC, and 2 were rejected.

Not covered:

- Those two units copy a structure with padding. The expansion copies eight bytes at a time through
  a register. If one of them is indeterminate, CompCert's loads make the whole word undefined, and
  the machine check fails. The Csem part covers such units.
- Volatile globals, and volatile parameters and members (see below).

## 2026-12-24 · Functions of the environment: events in every evaluation order

Units that call functions without a definition are covered from Elab to the Asm of the compiler:
`compileLinked_behaviors` (`LCC/Driver/Integration/ObjectTyped.lean`). If the elaborated unit has the
typed behaviour (events t, result r) for a model X of the imported functions, and `compileLinked`
returns p, then the converted unit in Csem and p in Asm have exactly the behaviour `.Terminates t r`.

- All theorems about expressions, statements and calls now carry the events: `Runs ge r O s`
  (`C2CTrace.lean`) says that every execution from s, after the events O, ends with the result and
  the whole trace r. Reductions are silent. Only the external call emits something.
- `Agrees X` (`C2CObjectFunction.lean`) is the premise about the environment: `external_call` of
  `EF_external name sg` has exactly the effect of X where X is defined, and X respects renamed blocks
  and unrelated memory (`Natural`, `Local` of lane typed). `Agrees.library` proves it for the
  instance `Library.calls` of any library of decision trees, so nothing is assumed there.
  `Agrees.none` needs no property of the instance and gives the earlier theorem.
- Two unordered calls with events have no typed result, since each order prints another text:
  `putchar('a') + putchar('b')` is rejected. Calls that only read (`strlen`) may stand in one
  expression, also with one call that has events.
- `runFun_quiet` (`C2CObjectQuiet.lean`): a run without external functions has no events.

Tests: `tests/integration/ObjectLinked.lean`. The unchanged files 14, 27 and 30 have the results 0, 106
and 20 and their texts.

Csem casts exactly the declared parameters, as CompCert's rule `cast_arguments` does. A call
`printf("%d", x)` with more arguments than parameters therefore has no behaviour in Csem, and
`linkedConversion` refuses such units.

## 2026-12-24 · Calls with variable arguments: `printf("%d", x)` from Elab to the printed Asm

No language of CompCert gives a meaning to such a call. The theorems do not add one. They use that
each call in a program text has fixed argument types:

- The unit gets one import for each combination of argument types (`Variant`, `variantsOf`,
  `LCC/Cfrontend/C2CObjectImports.lean`). An import has the name of the declared function, such as
  `printf`, and one parameter for each promoted argument. The calls go to these imports (`widened`).
- `wideUnit_behaviors`: if the checked unit has the typed behaviour (t, r), then this program has
  exactly the behaviour `.Terminates t r` in Csem, in every evaluation order. The typed semantics is
  unchanged, and it gives the model all arguments. `widens_run` (`C2CObjectWiden.lean`) shows that
  further imports do not change a typed run.
- `compileWide opts name c = some (p', p)` (`LCC/Driver/Integration/ObjectWide.lean`): `p` is the Asm
  of the compiler for the unit itself and `p'` its Asm for the program with the imports. The check
  `restore .. p' = p` says that they are the same code, apart from the names at calls and the number
  of fixed parameters recorded there. `compileWide_behaviors` gives `p'` the typed behaviour.

What this means for `p`: it is the same text. A call instruction of `p` goes to `printf`, and the
one of `p'` to an import with the same string `printf` and the full signature. So the argument
registers and stack places which the environment reads are described in `p'`. `Asm.semantics p` itself has
no behaviour for such calls, as in CompCert.

The premise on the model is `Plain X`: it does not look at the declared parameter types. The console
functions of lane typed satisfy it (`plain_console_builtins`). A unit whose calls all fit the
prototypes needs no import and has no such premise.

### Expansion with external functions

`openCheck` (`LCC/X86/AsmexpandProof/OpenCheck.lean`) runs the program before the expansion in
`Asm.semantics` and the expanded one in `Open.semantics` of lane machine, where an external call
is one step with the meaning of the library, and compares results and events. `openCheck_behaviors`:
then the expanded program has exactly this behaviour. `compileWideExpanded_behaviors` composes
everything: `q` is what the driver prints, `q'` the same code with the imports, and the only
behaviour of `q'` is the typed one.

Arguments may be in integer and vector registers and on the stack.

### Builtin functions

C2C declares `__builtin_bswap32` and the like as `EF_builtin` (`extern`). `Agrees` speaks about these
too. `Agrees.library` needs `Honest L`: where CompCert has a value for a builtin, the library has the
same. It holds for every library with the builtins of lane elab (`Honest.builtins`) and for the
console functions alone (`honest_console`). `console` is both together.

- C2C makes an operator out of a call of `__builtin_fabs`. The proof takes the meaning that CompCert gives
  to the function (`Agrees.absolute`), so there is no new premise. `__builtin_expect`,
  `__builtin_memcpy_aligned` and `__builtin_sel` are refused.
- The instructions for `clz`, `ctz` and `bswap` have no semantics in CompCert's Asm, so such units are
  covered up to the Asm before the expansion.

## 2026-12-24 · The expansion proved for all programs with a static stack bound

`compileStatic opts name c = some (q', q)` (`LCC/Driver/Integration/ObjectStatic.lean`) does what
`compileWideExpanded` does, **without running the program** and without the library as an input.
`compileStatic_behaviors`: for every library `L` (`Honest L`, `Plain L.model`) under which the typed
unit has events `t` and result `r`, the only behaviour of the expanded program `q'` with the external
functions of `L` is `.Terminates t r`, on one stack block of 8 MiB. `q` is what the driver prints.

This is a semantic proof, no longer a validation by running. The parts:

- `LCC/X86/AsmexpandProof/Static/`: a forward simulation from Mach, with one memory block for each
  frame, to the expanded code, with all frames in one block (`step_run`, `expand_forward`).
  `Asmexpand.expand_program` is the compiler's own function (`expand_covered`), not a copy.
- Mach needed three more facts in its semantics, which CompCert's Mach does not have: the slot of the
  return address is intact when a function returns, an external call does not read these slots, and the
  callee of a call has the signature of the call (`Mach.Origin.strict` in `LCC/Backend/Mach.lean`).
  `Stackingproof` proves them. The default instance does not ask for them, so the statements of the
  existing theorems are the same.
- `staticCheck` (`Bound.lean`) reads the Asm before the expansion: frames as laid out by Stacklayout, no
  builtins inside of functions, `main` has code, the external functions that calls can reach have
  arguments in known places, and a bound on the stack. A call through a pointer counts as a call of
  every function with its signature. `boundedStack_fits` proves the bound for all executions.
- `Static/Typed.lean`: RTL calls external functions with arguments of the declared types (`rtl_typed`).
  The machine needs this, and the later languages do not say it.
- `ExpandedCompiler.backward` (`LCC/Driver/ExpandedCompiler.lean`): the compiler from Csyntax to the
  expanded Asm, as a backward simulation from `Csem`, for all evaluation orders.

Refused: 08 28 60 (recursion has no static bound, see below). `openCheck` still covers these by a run.

The compiler's helper functions such as `__compcert_i64_utod` are calls in the expanded program. Their
meaning is the one that CompCert gives them by name (`Open.assist` in `External.lean`).

### Recursion: correct, or out of stack

`compileCode` is `compileStatic` without the bound on the stack (`codeCheck` instead of `staticCheck`), so it
accepts recursive programs (08, 28, 60). `compileCode_behaviors`: either the only behaviour of the expanded
program is `.Terminates t r`, or `t = t₁ ++ t₂` and `Open.Overflows … q' t₁`: after the events `t₁` the
program starts a function whose frame does not leave 16 bytes of the 8 MiB. Which case holds is not decided
statically. `openCheck` decides it by a run. For programs with any behaviour in `Csem`:
`ExpandedCompiler.backward_or_overflows`. The proof is `star_run` in `Static/Overflow.lean`: the simulation
goes on until a step needs more stack, and only the start of a function does (`usage_step`).

### Structure parameters

Csem copies a structure argument when the function starts, like the typed semantics (`bind_vars` in
`C2CObjectFrame.lean`). The typed log of a call shows the bytes of the argument, so conflicts with other
operands are refused.

### Copies of structures, square roots, byte swaps

`inline` (`Static/Builtin.lean`) lists the builtins whose expansion is proved. They are the ones of
`Asmexpand.expand_builtin_inline`: copies of any size, `__builtin_sqrt`, `__builtin_bswap32`, `__builtin_bswap64`,
and the accesses to volatile objects. The operand of a copy may be on the stack, in a register or a
global. A small copy moves up to eight bytes at a time through a register. If one of them was never
written, CompCert's loads make the whole word undefined, and the ordinary semantics of the expanded code
would lose the other bytes. So the result is stated for `Raw.semantics F H`
(`LCC/X86/AsmexpandProof/Raw.lean`): `H` marks the load and store pairs that belong to copies, and a marked
pair copies the bytes as they are. `compileStaticRaw` and `compileCodeRaw` return the marks. Without
marks this is the ordinary semantics, and `compileStatic` and `compileCode` ask for that.

Not covered by the static proof: `clz`, `ctz`, `bswap16`, copies of 0 bytes, `membar`.

## 2026-12-24 · Volatile objects that are not globals

CompCert makes an access to a volatile object an event if the block belongs to a volatile global
variable. For every other object it is an ordinary load or store. `Realizes.Still` says that the program
has no such global (`quietProgram`, checked once for a unit). Then all theorems hold for volatile local
objects, members reached through volatile types and pointers to them.

C2C keeps the qualifier in the types and the typed semantics has no qualifiers. `calm t` is the type
without it, and `C2CObjectCalm.lean` shows that no operator, conversion or size depends on it. What
remains refused: parameters of a volatile type or pointers to one, as the types of functions are compared
exactly, and structures with volatile members, as the composites are. A volatile global has no unique
behaviour, since the environment chooses the values that are read.

## 2026-12-24 · Bit-fields

A place in the rules of `C2CObjectExpr.lean` now has the bits that it denotes at its address
(`Mode.LV f`). `Fetch` and `Store` describe `load_bitfield` and `store_bitfield`: both read the whole
carrier, and a store writes all of it. So two bit-fields with a common carrier count as the same bytes for
the order of evaluation. `s.a = s.b = 1` and `s.a + s.b++` have no typed value, though C allows them. The
result is unique under this condition, and the condition is not necessary.

A store into a carrier that was never written has no behaviour in CompCert C. So a unit that starts with
`struct s x; x.a = 1;` is accepted, and the theorems say nothing about its run. Bit-fields of static
objects have values.

The type of `x.a` in the tree must be the one that C2C gives to the member (`memberTyped`). It differs
only in the assignments that Elab makes of the initializer of a local object: they have the declared
type, `unsigned` for `unsigned a : 3`. The value of such an assignment is dropped and its effect does not
depend on this type (`value_settled`, `C2CObjectDrop.lean`), so the check puts the type of the values
there.

Tests: `tests/integration/ObjectStatic.lean`.

## 2026-12-24 · `malloc` and `free` in every evaluation order

Units that call `malloc` and `free` are covered from Elab to the expanded Asm, without a run and without a
premise about the two functions. `malloc` and `free` are the functions of CompCert's memory model (`EF_malloc`,
`EF_free`), and the typed semantics gives them the same meaning (`Objects.heap`, lane typed).

- `compileStaticHeap_behaviors` (`LCC/Driver/Integration/ObjectHeap.lean`): with a static stack bound, the
  only behaviour of the expanded program in `Heap.semantics` is the typed one. `compileCodeHeap_behaviors`:
  for recursive programs, this or `Heap.Overflows`. `agrees_heap`: the premise on the external functions
  holds for every honest library with `malloc` and `free` next to it.
- `malloc` takes a fresh block and `free` one that the program owns, so what is special? Two things that
  no earlier function did. The block of `malloc` outlives the activation that made it, so the memory
  after an operand has new live blocks, whose numbers depend on the order. And `free` takes
  permissions away, and an operator elsewhere in the expression may ask for them: `p == q` has a value
  only while both blocks are alive.
- The rules in `C2CObjectExpr.lean` describe memory by cells. A cell has the contents **and the permissions**
  of a byte. The cell before the start of a block (at `-8`, where CompCert keeps the size, `margin`)
  also has the permissions of the whole block. `free` writes this cell, and the typed evaluator puts a read
  of it into the log of each use of a pointer (`look`). So `f(p) + (p == q)`, with `free(p)` in `f`, is a
  conflict like any other.
- `Casts`, `Truth`, `Unary`, `Binary` (`C2CObjectExpr.lean`): an operator has the same value in every memory
  that agrees on the cells it looks at. `call_moved` (`C2CObjectMove.lean`): the effect of a call does not
  depend on the moment at which it starts, also when it makes or frees blocks. `Reach`
  (`C2CObjectReach.lean`) composes the memories of operands that ran interleaved, up to the names of new
  blocks.
- `Agrees X` is `AgreesAs X {}`. `AgreesAs X calm` says in `calm` whether external functions may leave new
  blocks (`next`) and whether they may take permissions (`same`). `AgreesAs.heap` proves it for
  `heap X`, `AgreesAs.allocator` for `malloc` alone.

`malloc` always succeeds here, as in CompCert. Lane machine adds the case of a real `malloc` that returns
null. The static expansion with the two functions is `ExpandedCompiler.heap_backward` and
`heap_terminates_or_overflows` (`LCC/Driver/ExpandedCompiler.lean`): the code before the call of `free` leaves
the size at `-8` alone because only `EF_malloc` and `EF_free` may touch it.

Tests: `tests/integration/ObjectHeap.lean` (lists, trees, structures with pointers, blocks that outlive a
function, use after free, double free, `free` against uses in one expression).

## 2026-12-24 · What the result needs to be unique: sufficient, not necessary

A typed result exists only if operands without an order between them have logs without a conflict. Then
all evaluation orders of Csem have this one result. This is a theorem in one direction. Programs
without a typed result can be of three kinds:

1. Csem has several results, or some order is undefined: `f() - f()` with `++g` in `f`, `i = i++`,
   `use(p) + release(p)`. Refusing is right.
2. Csem has one result, because the effects commute. `f() + f()` with `++g` gives 3 in both orders. In
   `tests/c/37_binarytrees.c` two calls in one expression both do `allocated++`. Nothing here proves such
   programs. A proof would need updates as a third kind of access beside reads and writes, with a law
   that `+= c` commutes with itself, and the values of the calls must not depend on the old contents.
3. C sees no conflict, but the log is coarser: two bit-fields with one carrier.

## 2026-12-24 · Unary plus, functions without a prototype, incomplete structures

- Unary plus (`C2CObjectPlus.lean`): C2C leaves the operator out, so the tree has the narrow type where Elab has
  `int`. No operator tells the two apart as long as an unsigned value is in the range of its type
  (`Promotes`). This is known for objects, casts, assignments, `x++`, commas, conditionals, and
  calls: a function of the unit converts its result (`runFun_promotes`, `C2CObjectResult.lean`), and CompCert asks
  external functions for a value of the type in the signature (`AgreesAs.sound`).
- `int f();` has the type of C2C (`cc_unproto`). A call without arguments has a value if the environment has
  a function of this type. A call `f(1)` has no behaviour in CompCert C, nor has the call of a function
  that the unit defines, since its type differs. Both are refused or have no typed result.
- A pointer to a structure that is only declared (`struct _IO_FILE` has some) gets the atom that C2C
  gives to the tag (`tags`, `C2CObjectProgram.lean`).
- A member of a structure value: `f().x`, `(a = b).x`, `(e, a).x`, `(c ? a : b).x` (typed's `Item.base`). C2C
  puts the value under `Efield`, and `trUnary` takes it as it is. For a place it is `Evalof`, which has no
  effect of its own (`Den.copy`, `C2CObjectDen.lean`): reading `a.x` reads the member and not the structure.

Tests: `tests/integration/ObjectWide.lean`.

## 2026-12-24 · Which programs the checks accept (tests, no part of the proofs)

"Static" means that all checks from Elab to the expanded Asm accept the unit without a run
(`compileStaticRaw`). It says nothing about a typed result, which is a premise of the theorems. After the
last changes of this day only the files that were refused before were tried again.

| Corpus | Files | Static | Other checks | Refused |
|---|---|---|---|---|
| c-testsuite | 220 | 199 | 4 (recursion: `compileCodeRaw`) | 12 by the front end, 2 by the typed passes, 3 by the conversion (144, 189, 200) |
| Csmith, no options | 150 | 150 | | |
| Csmith, `-fstruct-passing` | 49 of 110 tried | 49 | | |
| GCC `c-torture/execute` | 1695 | 718 | 7 recursion, 6 `malloc` | 770 by the front end (builtins of GCC, `long double`, `asm`), 163 by the typed passes, 31 by the conversion |

The 31 are: 26 programs with `main(argc, argv)`, which have no initial state in CompCert C; an argument for a
function without a prototype (`pr34982`), which has no behaviour there; volatile members of unions
(`20001228-1`, `930930-2`, `941014-2`); an index into a wide string literal (`20010325-1`). Only the last four
are gaps of the conversion check. The typed passes refuse volatile globals, `va_arg` and definitions with
variable arguments, and packed structures.

`tests/integration/check-wide.sh` compares the results that the theorems give to `tests/c` with native runs of
LCC and GCC. The script names the programs that are refused and the seven that it leaves out because their
evaluation takes too long.

Open when the first agent of this lane stopped (the section of 2026-12-29 below has the state now), in the
order in which they seemed useful:

1. Two calls in one expression that count in the same global (`tests/c` 37, 60, 69). The result is unique in CompCert C
   because additions commute. The log of the typed semantics would need such updates as a third kind of
   access.
2. Volatile members of unions, indices into wide string literals, `__builtin_memcpy_aligned`,
   `__builtin_sel`: cases of the conversion check.
3. Volatile globals, whose reads and writes are events with values from outside, and definitions with
   variable arguments: they need a typed semantics first.

## 2026-12-29 · Two operands that update the same integer (second agent of the lane; tips 0cedd75, 4bcc9bf, 5015943, fc0bed9, 8b7d556, 71baf50)

**Central limit, as before.** Every theorem of this lane has the premise that the typed program has a
result (`value … = some …` for an expression, a typed run for a unit). A typed result exists only if
operands without an order have logs without a conflict. Nothing here proves anything about a program
without a typed result.

**State in one paragraph.** The order proof (typed value ⇒ every evaluation order of `Csem` reaches this
value) now has *slots*: ranges of bytes that hold an integer and that two operands may both update,
as in `f() + g()` where both functions do `count++;`. The proof is complete on this branch up to two
facts about typed calls, `call_shifts` and `call_bytes` (`LCC/Cfrontend/C2CObjectRerun.lean:372`, `:379`).
On this branch (typed e0ab996) the logs have no update entries,
so the set of slots is empty, both facts hold for that reason (`Upd.never`, `C2CObjectUpdate.lean:36`), and
**the theorems about programs say exactly what they said before**: no statement of `C2CObjectStmt.lean`
and later, and none in `LCC/Driver/Integration`, has changed. `tests/c` 37 is not covered yet. Root
build: 3033 jobs.

**This branch does not build with typed 45fd79e, bc2a7d8 or 9ff3ce9, and I did not merge them.** Reasons
and the way out are under "What is missing" below.

### What is proved (semantic proofs, no validation, no test)

1. `LCC/Cfrontend/C2CObjectCells.lean`, `C2CObjectSlot.lean` (0cedd75). `Slot` is a block, an offset and a length.
   `bump r d σ` moves the integer in the slot by `d` (cells that hold no integer bytes stay as they
   are). `bump_add`: two moves are one, so they commute. `Apart X W R Y V Q T U`: neither side modifies
   a byte that the other touches, *except* in slots that both update as a whole (`Compat`), and not
   both emit events. `Fact`, `Near`, `Carried`, `Joins` say how an evaluation acts on cells that differ
   from the described ones by moves of its slots. `Joins.unseq` (`C2CObjectSlot.lean:575`): two evaluations
   in sequence whose descriptions are apart are also the unordered pair.
2. `C2CObjectExpr.lean`, `C2CObjectContext.lean`, `C2CObjectOrder.lean` (0cedd75). `Den` (what an expression
   denotes on cells) carries the slots it updates. `Den.context` (`C2CObjectContext.lean:160`) and
   `Den.runs` (`C2CObjectOrder.lean:634`): every reduction sequence of `Csem`, in any order, reaches the
   value and the cells of the description. This is the theorem that gives all evaluation orders;
   its premises are a site that is `Local` (calls depend only on what they touch, up to moves of
   slots) and an `Arena` (a described call is executed by the program).
3. `C2CObjectUpdate.lean` (4bcc9bf): the only place that looks into the logs for updates. `Upd Z r` (the
   log updates the slot as a whole), `Sets Z b o` (another write), `Only Z r`, `apart_touch`, `apart_slots`.
   Both definitions are irreducible, so no other file depends on how they are defined.
4. `C2CObjectReach.lean` (4bcc9bf): `Reach.both` (`:279`): two typed evaluations with `apart` logs denote the
   unordered pair, with the slots of both logs. The second operand may not know the blocks that the
   first one creates (`Unseen`); the proof of that is `unseen_of` (`C2CObjectMove.lean:216`), which gives
   the other side of the simulation the integers of the shared slots (`cover`, `C2CObjectPoke.lean`).
5. `C2CObjectValue.lean` (4bcc9bf): the site of a full expression (`site`, `:115`). A call has a typed run
   from a memory; the caller's cells agree with it on what the run reads or writes otherwise, and
   in a slot that the run only updates the caller may have the integer moved by any amount.
   `site_local` (`:129`), `site_serves` (`:183`), `site_arena` (`:278`) and `expr_runs` (`:318`) are proved for
   this site. `Carried.exists` and `Carried.rebase` (`C2CObjectSlot.lean:244`, `:276`) give the cells after
   the call for every such caller.

6. `C2CObjectRerun.lean` (5015943 to 71baf50): the call when the caller has other integers in the slots
   that the call only updates. `shiftAll` (`:36`) is the memory with these integers (`shiftAll_on`, `:60`).
   `Reruns` (`:150`) is the one fact about the typed run that is needed: from that memory the call
   gives the same value and log, and its memory differs from the old result by the same amounts in
   these slots and nowhere else, at the bytes that exist after the run. `call_rerun` (`:238`) derives
   from `Reruns` all that `site_arena` uses: it builds the world of the caller with the integers on
   both sides (`cover` for the other side, the injection by `Renaming.inject`) and compares the cells
   after the call. `RerunsBytes` (`:169`) is the same fact in the form in which typed states such
   things, by the bytes of the integers in a set of slots before and after both runs;
   `Reruns.of_bytes` (`:187`) derives `Reruns` from it, given that a slot which the log only updates
   has the bytes of an integer before the run. `Shifts.of_bytes` (`:123`) does the same for the other
   fact (a call moves the integers in the slots that it only updates): it asks, for a slot that
   the log updates and touches in no other way, for an offset that is not negative, unchanged
   permissions, and the bytes of an integer before and after. `On.of_bytes`, `On.of_ints` (`:90`, `:110`)
   turn bytes into moved slots. On this branch `call_shifts` (`:372`) and `call_bytes` (`:379`) give the
   two arguments for the reason that there are no updates (`call_bytes` from the locality of the
   typed semantics, so `RerunsBytes` is not an empty condition); `call_reruns` (`:419`) is
   `Reruns.of_bytes` with it, and `call_bumped` (`:429`) is `call_rerun` with that.

Premises of `expr_runs`, in words: the context of the typed run is related to the program's
(`Active`), the unit's functions fulfil `Calls` (induction hypothesis for the calls), the converted
expression is the result of C2C on the typed one, and **the typed evaluation of the expression has
a value**. Conclusion: every execution of the converted expression in `Csem` reaches a state with
the related value and a related memory, after the events of the typed log.

### What is missing for typed's updates, exactly

Typed 45fd79e adds `.update` entries to the logs, and `apart` lets two operands update the same
range. Typed bc2a7d8 (pushed 2026-12-29 00:55) adds what the order proof needs from the semantics:
`After.updated` (a range that a log only updates is an integer before and a stored integer after)
and `After.near` (a run from a memory where such integers are moved gives the same value and log,
and leaves them moved alike). Three steps remain in this lane:

1. `C2CObjectUpdate.lean`, the definitions (rehearsed in `tests/C2CObjectUpdateSwitch.lean` against a copy of
   typed's `Touch`, `Access.clash`, `apart`, `settle`, `Reads`, `Writes` at ebdb9c4; the proofs there are the
   ones to move, with typed's own definitions): `Upd Z r := 0 < r.n ∧ .bytes .update r.b r.lo (r.lo + r.n) ∈ Z`; `Sets Z b o :=` an entry of kind
   `write` or `pending` of block `b` whose range has `o`. Then `writes_cases` (the slot of an update entry
   `lo … hi` is `⟨b, lo, (hi - lo).toNat⟩`), `Upd.writes`, `Sets.span`, the `append`/`settle` lemmas, `Upd.list` (a
   `filterMap` over the log), `apart_touch` (two entries with a common byte clash unless both are reads
   or both are the update of the same range) and `apart_slots` (two updates with a common byte do not
   clash only if the ranges are equal). `Upd.never` goes; `Only` and its lemmas stay as they are.
2. `call_shifts`: the last argument of `Shifts.of_bytes`, from `After.updated`. Typed's `Counted` has the
   three parts in this form (`0 ≤ lo`, the same permissions on the range, and with `Counted.before` and
   `Counted.adds` the bytes before and after).
3. `call_bytes`, that is `RerunsBytes` for a call: typed proved the form I asked for on the board during
   this session, `After.reruns` (`LCC/Cparser/ObjectUpdate.lean:215` at typed ebdb9c4; I read its statement
   on typed's board, not the proof, and did not build against it). Instantiate its `P b lo hi d` with
   the slots of `RerunsBytes` (`b = r.b`, `lo = r.lo`, `hi = r.lo + r.n`, for `0 < r.n`) and translate `getN`
   to `bytes` with `getN_bytes`. And in `call_reruns` the second argument of `Reruns.of_bytes`: a slot that
   the log only updates has the bytes of an integer before the run (typed's `After.updated` with
   `Counted.before`). The rest of the old step 3 (the memory with the caller's integers, the world
   for the run, the cells after it) is proved in `call_rerun` and `Reruns.of_bytes` and does not change.

**Open point for steps 2 and 3, found by reading typed 9ff3ce9 (not built): entries with an empty range.**
The order proof describes what an operand touches by bytes (`Reads`, `Writes` at an offset) and derives
"the log touches this slot only by the update" from that (`Ups.only`, `C2CObjectReach.lean:270`, used in
`C2CObjectValue.lean` and in `call_rerun`). Typed's `After.updated` and `After.near` ask for `Free Z b lo hi`,
which is stated with `Access.clash`, and `clash` compares only `lo < hi'` and `lo' < hi`. An entry
`.bytes k b l l` with `lo < l < hi` (from `span` with size 0, if an object of size 0 can be accessed)
clashes with the update of `lo … hi` and touches no byte (checked for the copy of `clash`: the example
at the end of `tests/C2CObjectUpdateSwitch.lean`; `Free.only` there is the direction that holds). So the
bytewise condition does not give `Free` unless such entries cannot occur or do not clash. Asked on the board (entry of 01:53): typed makes
`clash` false for an empty range, or proves that logs of runs have none. Otherwise this lane has to
carry `Free` through the descriptions (`Clean`, `Near`, the site), which is a larger change.

**Blocker found by typed, confirmed here; removed by typed at 9ff3ce9 (01:23), not merged here.** Facts 2
and 3 are false for bc2a7d8 as stated: a `long` whose eight bytes are fragments of one `Vlong` can be loaded, so `g++;` runs and logs an update, but
`bump` sees no integer bytes there. Restricting the facts to ranges that hold bytes is not enough:
of two calls that update such a range, the first would see an ordinary write and the second a
slot, and `Apart` fails although the value is the same in both orders. Typed's remedy (c) (no
update entry when the bytes before are not integer bytes; this only removes values) makes both
facts true. Typed did this in 9ff3ce9 during this session (an update entry only where the bytes
before are those of an integer; `Counted.before` gives these bytes). I read its board entry, not
its proofs, and did not build against it.

I did **not** turn the two facts into premises of the theorems. With bc2a7d8 a premise about all
memories would be false, and the theorems would hold for no reason.

So the answer to "does c2c build with typed's tip": **no**. c2c builds with typed e0ab996. The merge
of typed (ebdb9c4 is its tip at 01:56) needs steps 1 to 3 (estimated 2 hours) and a rebuild of the whole typed tower
(`ObjectSemantics.lean` changed); typed's board also says that lane elab has to mirror the new test
in `discard` on its side, and c2c's driver files import elab's. I did not start a merge that could
not be finished and pushed before 02:50.

### Counterexamples that stay (no typed value, rightly or by the method)

- `tests/c/69`: `(mark(0) && mark(9)) + (mark(4) || mark(8))` has two behaviours in CompCert C (typed
  ran `ccomp -interp -all`). No value in any design.
- `f() - f()` with `return ++g;`: each operand has another value in the other order. No value.
- `tests/c/60`: `memo_fib(n - 1) + memo_fib(n - 2)`: the second call reads what the first one writes.
  All orders agree, but no kind of access shows it. Stays without a typed value.
- Only `tests/c/37` of the three is reached by updates.

### Commands and results (2026-12-29)

| Command | Result |
|---|---|
| `lean-job lake build LCC` | Build completed successfully (3033 jobs) |
| `lean-job lake env lean tests/C2CObjectSlot.lean` | no error; 33 `#print axioms`, all within `propext`, `Classical.choice`, `Quot.sound` |
| `LEAN_JOB=lean-job tests/integration/check-wide.sh` (at 4bcc9bf, 01:09, and again at 71baf50, 01:59, same output) | exit 0: 55 programs with a typed result, each agrees with the native run of LCC (and of GCC where GCC compiles the flags); the 22 refused ones are exactly the list in the script; 7 not run (slow) |
| `RESULTS=<output of check-wide> LEAN_JOB=lean-job tests/integration/coverage.sh` | exit 0; the table at the end |
| `lean-job lake env lean tests/C2CObjectUpdateSwitch.lean` | exit 0; 4 `#print axioms`, `propext` and `Quot.sound` only. A rehearsal on copied definitions: no theorem of the lane depends on it |

### What failed or was not done

- Goal 1 (37 in every order) is not reached: see the blocker.
- Goal 2: nothing proved. One finding: the index into a wide string literal (`20010325-1`) is not a
  gap of the conversion check alone. The typed semantics has no object for a wide literal (`literals`
  and `bytes` in `LCC/Cparser/ObjectProgram.lean` know `CStr` only), so such a program has no typed result
  either. On this side one line is missing (`tableOf.literal` in `C2CObjectProgram.lean` for `CWStr`, from
  `st.wstringTable`); the proofs take the table as given. Volatile members of unions,
  `__builtin_memcpy_aligned` and `__builtin_sel` were not started.
- Goal 3 (volatile globals, definitions with variable arguments; typed expects these to end as "no
  single value in CompCert C") was not started.
- Goal 4: the record per program is the table at the end. No program of `tests/c` is accepted by a run
  alone any more: the two that `compileWideExpanded` accepts and the static check refuses (08, 28,
  recursion) also pass `compileCodeRaw`, which needs no run and gives "the result, or out of stack".
  The static route itself was not extended: 08, 28, 60 and 37 recurse, so they have no static bound
  on the stack; 67 uses `clz`, `ctz` and `bswap`, which have no semantics in CompCert's Asm.

### Next steps

1. Settle the open point about empty ranges with typed. Merge typed (ebdb9c4 or later) with steps 1 to
   3 above, then tests in `tests/` that 37 has its one result in
   every order and that `f() - f()` and 69 have none.
2. The conversion gaps of goal 2.
3. A bound on the stack for programs that recurse (08, 28, 60, 37): it needs a bound on the depth, which
   no static check here can give; a proof per program or a premise are the options.

## Upstream findings

None by the second agent of this lane. (The case of typed's entry of 2026-12-29, a `long` read
from fragments of a `Vlong`, is CompCert's `decode_val` as designed, not a defect.)

## Coverage of the 84 programs of `tests/c` (from `tests/integration/coverage.sh`)

The script classifies each program by the strongest check of this lane that accepts it, without a
typed run. The last column is from `tests/integration/check-wide.sh`, which makes the typed run.
**A typed result is a premise of every theorem counted here**: where the column says "none" or "run not
made", the theorem applies to the program only under a premise that is not known to hold.

| Class | Theorem | Programs | Typed result found by a run | none | run not made (slow) |
|---|---|---|---|---|---|
| `static` | `compileStaticRaw_behaviors` (`ObjectStatic.lean:225`): the expanded Asm program has exactly the typed behaviour, premise a bound on the stack that the check computes | 65 | 51 | 7 (19, 50, 54, 57, 62, 69, 72) | 7 (38, 39, 41, 44, 45, 46, 47) |
| `heap` | `compileStaticHeap_behaviors` (`ObjectHeap.lean:87`): the same with `malloc` and `free` | 1 (49) | 1 | | |
| `stack+run` | `compileCodeRaw_behaviors` (`ObjectStatic.lean:239`): the typed behaviour, or the program runs out of stack; `compileWideExpanded_behaviors` (`ObjectWide.lean:243`) also accepts them, with a run of the machine | 2 (08, 28) | 2 | | |
| `stack` | `compileCodeRaw_behaviors` only | 1 (60) | | 1 | |
| `heap-stack` | `compileCodeHeap_behaviors` (`ObjectHeap.lean:98`) only | 1 (37) | | 1 | |
| `run` | `compileWideExpanded_behaviors` alone | 0 | | | |
| `asm` | `compileWide_behaviors` (`ObjectWide.lean:143`): CompCert's Asm before the expansion | 1 (67) | 1 | | |
| refused by the typed passes | none | 10 (22, 51, 58, 61, 63, 65, 66, 75, 76, 80) | | | |
| refused by the conversion check | none | 3 (64, 68, 82) | | | |
| | | 84 | 55 | 9 | 7 |

The 51 programs in `static` with a typed result: 01 to 07, 09 to 18, 20, 21, 23 to 27, 29 to 36, 40, 42, 43, 48,
52, 53, 55, 56, 59, 70, 71, 73, 74, 77 to 79, 81, 83, 84. The script prints one line per program.

In the words of the brief:

- **The strongest end-to-end theorem** (typed program to expanded Asm, for all runs, with the stack
  bound; `static` and `heap`) covers 66 programs. For 52 of them a typed result is known from a run
  (and agrees with the native runs of LCC and GCC), for 7 the typed semantics has no result, for 7
  the typed run was not made.
- **Accepted only with a run of the machine**: 0. Accepted without the stack bound ("the result, or
  out of stack"): 4 (08, 28, 60, 37; two of them have a typed result). Up to the Asm before the
  expansion only: 1 (67).
- **Refused**: 13. By the typed passes 10: definitions with variable arguments (22, 51, 65, 75, 76),
  volatile globals (61, 63, 80), a switch without structure (58), packed structures (66). By the
  conversion check 3: arguments for a function without a prototype (64, no behaviour in CompCert C),
  `__builtin_memcpy_aligned` and `__builtin_sel` (68, 82).
- **No typed result** (9, the premise fails): the first store to a bit-field of a new object (19, 54), a
  function of the library that calls back (50), a float too large for `int` (57), `%p` (62), an
  address as a number (72), two calls in one expression that update the same global (37, 60, 69).
  The reasons are those listed in `check-wide.sh`.
