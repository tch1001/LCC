# Round 3: AArch64 from C to assembly

Branch `round3/aarch64-front`. The verified AArch64 compiler starts at CompCert
C and has every pass of `driver/Compiler.v`. With the front end proofs of the
lanes typed, elab and c2c the theorems start at the raw C text, and with the
machine code of lane aarch64-back they end at a Linux process that runs an
ELF file. Everything is in `LCC/AArch64`; the x86-64 compiler and its theorems
are unchanged.

## What is proved

For the Linux (AAPCS64) and Apple ABIs, with the theorem names of CompCert:

| theorem | statement |
|---|---|
| `Compiler.transf_c_program_correct` (`LCC/AArch64/Compiler.lean`) | if `transf_c_program syms p = .ok tp`, every behavior of the assembly program `tp` is one that the C semantics `Csem.semantics p` allows (backward simulation) |
| `Compiler.separate_transf_c_program_correct` | units compiled one by one link, and the result is correct for the linked C program |
| `ExpandedCompiler.transf_c_program_correct` (`ExpandedCompiler.lean`) | the same down to expanded assembly in a stack of `N` bytes, when the static checks of lane aarch64-back succeed |
| `ExpandedCompiler.compile_correct` | the same for programs without a static stack bound, with the premise `FitsStack` |
| `ExpandedCompiler.transf_c_units_correct`, `separate_compile_correct` (`ExpandedLink.lean`) | separate compilation to expanded assembly; the stack bound is checked, or assumed, for the linked program |
| `Complements.*` (`Complements.lean`) | `driver/Complements.v` for both assembly languages: preservation and refinement of behaviors, specifications, initial traces, and preservation in both directions for the evaluation order of the compiler |

The passes compose from the back. Each language on the way is an entry point
with the same theorems, so they can be used alone:

| module | from | passes in front of the next module |
|---|---|---|
| `Compiler` | CompCert C | SimplExpr, SimplLocals, Cshmgen, Cminorgen |
| `CminorBackend` | Cminor | Selection |
| `SelBackend` | CminorSel | RTLgen |
| `OptBackend` | RTL | Tailcall, Inlining, Renumber, Constprop, Renumber, CSE, Deadcode, Unusedglob, with upstream's options and order |
| `RtlBackend` | RTL | Allocation |
| `LtlBackend` | LTL | Tunneling, Linearize, CleanupLabels, Debugvar |
| `LinearBackend` | Linear | Stacking, Asmgen (round 2) |

Each has `lower` (to Linear) with `lower_sound`, `compile` (to Asm) with
`compile_forward` and `compile_backward`, and `separate_correct`. Until
Allocation a pass commutes with linking, so `separate_correct` gives the
compilation of the linked program. Inlining and Unusedglob look at the whole
unit; from there on it says that the compiled units link and that the result
simulates the linked source.

Semantic proofs: all passes above, for every input on which they succeed.
Translation validation with a proved validator: Allocation (any answer of the
allocator), Linearize (any block order), and the stack bound of
`ExpandedCompiler`. The heuristics (inlining, if-conversion, branch
prediction, fresh names, register allocation) are parameters of the theorems.

Premises that remain:

* `ExternalCalls`: a semantics for external functions and inline assembly that
  satisfies CompCert's `extcall_properties`, as in `Events.v`;
* `Asm.Relocation`: how the linker splits a symbol address in high and low part,
  as in `Asm.v`;
* `syms`, the symbol placement (`SelectOp.symbol_is_relocatable` and alignment);
* `Cstrategy.StrategyDecisions` in `Compiler` and `ExpandedCompiler`: excluded
  middle for two predicates of Cstrategy.v, as for x86-64. `Complements` takes
  it from Lean's library instead;
* all units use the same ABI.

The theorems use the axioms `propext`, `Classical.choice` and `Quot.sound`.

## The claim, checked against CompCert's sources

Done on 2026-12-24 by the second agent of the lane, by reading the Coq and OCaml
files of CompCert 3.17 next to the Lean files, not from memory. "Same" means
the same cases with the same guards in the same order of priority.

| LCC | CompCert | how | result |
|---|---|---|---|
| `Compiler.transf_c_program` with `CminorBackend`, `SelBackend`, `OptBackend`, `RtlBackend`, `LtlBackend`, `LinearBackend` | `driver/Compiler.v` | read | same passes in the same order: SimplExpr, SimplLocals, Cshmgen, Cminorgen, Selection, RTLgen, Tailcall if `optim_tailcalls`, Inlining, Renumber, Constprop and Renumber if `optim_constprop`, CSE if `optim_CSE`, Deadcode if `optim_redundancy`, Unusedglob, Allocation, Tunneling, Linearize, CleanupLabels, Debugvar if `debug`, Stacking, Asmgen. The 13 `print_*` steps of upstream are the identity; `CompilerTrace.transf_c_program` has them at the same places and `transf_c_program_outcome` proves that its result is `Compiler.transf_c_program` |
| the program after each of these 13 places: Clight, Cminor, RTL after RTLgen and after each of the eight RTL passes, LTL, Mach | the files of `ccomp -dclight -dcminor -drtl -dltl -dmach` of the reference build | `tests/aarch64-dumps.sh`, 301 C files, Linux and macOS | RTL, LTL and Mach: every file of the 297 accepted programs is the same byte for byte on both systems. Clight and Cminor: the same up to line breaks, and up to three known differences of the printers (see The compiler) |
| `Driver/Compopts.lean`, `Clflags.compilerOptions` | `driver/Compopts.v`, `extraction/extraction.v` | read | the same ten queries from the same flags; `va_strict` is false |
| `Op.lean`, `Eval.lean` | `aarch64/Op.v` | read; `type_of_condition` and `type_of_operation` compared by a script, 151 cases each | same constructors in the same order, same `eval_condition`, `eval_operation`, `eval_addressing`, shifts and extensions, types, `negate_condition`, `shift_stack_*`, `offset_addressing`, `is_trivial_op`, `op_depends_on_memory`, `globals_*`, `builtin_arg_ok` |
| `Archi.lean`, `Floats.lean`, `Target/Float.lean` | `aarch64/Archi.v` | read | 64-bit pointers, little endian, alignments 8, no `splitlong`; default NaN positive with the top payload bit; `choose_nan`: the first signaling NaN, else the first NaN, else the default; `fma` operand order and `fma_invalid_mul_is_nan`; the two ABI kinds |
| `SelectOp.lean`, `SelectLong.lean` | `aarch64/SelectOp.vp`, `SelectLong.vp` | read | every `Nondetfunction` has the same cases in the same order; no platform builtin on either side |
| `SelectDiv.lean` | `backend/SelectDiv.vp` | read | same; as upstream it recognises 64-bit constants only as two halves, see Upstream findings |
| `ConstpropOp.lean` | `aarch64/ConstpropOp.vp` | read | same, with the `symbol_is_relocatable` guard of `addr_strength_reduction` |
| `CombineOp.lean`, `ValueAOp.lean`, `NeedOp.lean` | `aarch64/CombineOp.v`, `ValueAOp.v`, `NeedOp.v` | read | same |
| `Machregs.lean` | `aarch64/Machregs.v` | read | same registers, names, `destroyed_*`, `two_address_op`, `builtin_constraints` |
| `Conventions1.lean` | `aarch64/Conventions1.v` | read | same callee-save sets, `loc_result`, normalization of small arguments and results; `loc_arguments` is written with a cursor instead of three counters and gives the same locations, with Apple's stack slots for variadic calls |
| `Stacklayout.lean` | `aarch64/Stacklayout.v` | read | same `make_env` |
| `Builtins.lean`, `Events.lean` | `aarch64/Builtins1.v`, `common/Builtins0.v` | read | same; of the standard builtins only `fsqrt` depends on the NaN rules, and has the AArch64 ones |
| `Cparser/Machine.lean` | `cparser/Machine.ml`, `aarch64/CBuiltins.ml`, `aarch64/Machregsaux.ml`, `driver/Frontend.ml` | read | same sizes, `char` unsigned on Linux and signed on macOS, `wchar_t`, `va_list`, builtin functions. **Difference:** the dummy types `__int128_t` and `__uint128_t` that upstream declares on macOS for the system's headers are missing, since the shared pre-parser knows one builtin type name. A header that uses them is a syntax error here. Not fixed: the pre-parser and its proofs belong to the x86-64 compiler |
| `Asm.lean`, `AsmAux.lean`, `AsmMove.lean`, `AsmSemantics.lean`, `AsmStep.lean` (round 2) | `aarch64/Asm.v` | read | same instructions, `exec_instr` case by case, `eval_testcond`, addressing, comparisons, the frame pseudo-instructions, the three step rules, initial and final states. Written differently: `movz`, `movn` and `movk` carry a 16-bit literal and a natural position instead of two integers, with the same value for what Asmgen emits; `symbol_low`, `symbol_high` and their axiom are the structure `Asm.Relocation`; the ABI is an argument |
| `Pipeline.symbols` | `aarch64/extractionMachdep.v` | read | `symbol_is_relocatable` is `C2C.atom_is_external` on macOS and `atom_needs_GOT_access` on Linux; `symbol_is_aligned` is `C2C.atom_is_aligned` |
| generated modules | `backend/*.v`, `cfrontend/*.v` | `tools/specialise.py aarch64 --check`, and every edit of `tools/specialise_aarch64.py` read | the copies are the x86-64 files with the listed edits. Nothing in `LCC/AArch64` is `partial`, `unsafe`, `implemented_by` or `extern`; the three `csimp` rules have proofs |

No other difference was found, and nothing had to be fixed in the
definitions. Asmgen was not read again: what it means is fixed by its proof
against the assembly semantics above, and what it emits is compared with
upstream on 301 C files below. The shared libraries (values, memory, events,
global environments, small-step semantics) are those of the x86-64 compiler
and were not read here either.

What the theorems take as parameters, and what is validated:

| parameter | role | vacuous? |
|---|---|---|
| `Allocation.RegallocOracle` | the allocator. `Allocation.transf_function` accepts its answer only if `check_function` succeeds, as in `Allocation.v` | no: the driver passes `Regalloc.regalloc_with_config` (IRC), and its code is the one of upstream on the corpus |
| `Linearize.EnumerationOracle` | order of the blocks. `Linearize.enumerate` checks that it has no duplicates and all reachable nodes | no: `Linearizeaux` |
| `compile_switch` | not a parameter: `Switchaux.compile_switch`, and Selection still runs `validate_switch` on its result | |
| `Inlining.InliningOracle`, `Selection.IfConversionHeuristic`, `RTLgen.BranchPredictionOracle`, `SimplExpr.FreshIdentOracle` | heuristics and the first free name; the proofs hold for every choice | no: `Inliningaux`, `Selectionaux`, `RTLgenaux`, the atom table |
| `SelectOp.SymbolRelocationOracle`, `Asmgen.Symbols` | which symbols need the GOT, which are aligned: booleans, any value is correct | no |
| `CompilerOptions` | ten booleans | no |
| `Asm.Relocation` | the two parts of a symbol address, with the equation `high + low = address` as a field | no: `Relocation.ofLow` builds one from any `low` |
| `ExternalCalls` | semantics of external functions and inline assembly with `extcall_properties`: CompCert's two axioms as a class | no: `SystemCalls.externalCalls` and `Library.calls` (the functions of a C library given in Lean) are instances |
| `Cstrategy.StrategyDecisions` | decidability of two predicates | no: `Complements.strategyDecisions` builds it from `Classical.choice` |

`lcc-aarch64` calls `Compiler.transf_c_program` with these instances
(`Pipeline.withOracles`), and `PipelineProof.compile_refines` is the theorem
for exactly this call.

## From the raw C text

The front end of `lcc-aarch64` is not proved for all inputs. It is checked for
each unit: the output of the external preprocessor against the text, the
program that Elab produces against the Cabs tree, each C-to-C pass, and C2C's
output. If the checks succeed, the unit's meaning is that of the text
(`Returns (linked X temps) env name source (r, t)`: the semantics on Cabs trees
gives the exit value `r` and the events `t`). The rest is the compiler of the
previous section, with the options and heuristics of the driver
(`PipelineProof.lean`).

| theorem in `LCC/AArch64/Integration` | what the checks give |
|---|---|
| `SourceText.lean`, `compile_correct`, `compileWith_correct`, `compileCalls_correct` | the text returns `r` with events `t`, and the expanded assembly has this one behavior, for a stack of `N` bytes with a static bound; closed units, units with external functions, and units with calls like `printf("%d", x)` |
| `compileRun_correct` | the same for programs without a static bound; a run of the Mach program with a verified evaluator (`StackRun.lean`) shows that `N` bytes are enough |
| `compileAsm_correct`, `compileCallsAsm_correct` | up to assembly before expansion, for builtin functions without an expansion proof |
| `translate_correct` | without running the text: whenever it returns `r` with events `t`, the expanded assembly has only this behavior |
| `SourceExecutable.lean`, `compileExecutable_correct` | the text writes `bytes` and exits with `status`, and so does each process that Linux starts from the ELF file (`Runs`) |
| `translateExecutable_correct` | the same file without running the text; whatever the text writes and returns, the process does the same |
| `SourceOverflow.lean`, `translateAny_correct` | without a bound for the stack: the process does the same as the text, or it does the beginning of it and faults where it needs more stack than it has (`RunsAny`) |
| `SourceHeap.lean`, `translateHeap_correct`, `compileHeapRun_correct` | `translate` and `compileRun` for texts that declare `malloc` and `free` without a definition |
| `SourceHeapExecutable.lean`, `translateHeapExecutable_correct`, `compileHeapExecutable_correct` | the ELF file has code for `malloc` and `free` and an arena of one gigabyte; the process does the same as the text, or the beginning of it up to a call of `malloc` that finds no room (`RunsHeap`) |
| `SourceHeapOverflow.lean`, `translateHeapAny_correct` | the same without a bound for the stack (`RunsHeapAny`) |
| `AnyStack.lean` (lane aarch64-back), `translateAny_every`, `translateAny_linux`, `translateHeapAny_linux` | the two rows without a bound for every size of the stack at once, and with the rights to memory that Linux gives page by page |
| `Signal.lean`, `translateAny_signal`, `translateHeapAny_signal` | the same with the way in which the process stops early: at an instruction that accesses memory without the right (`¬ Allowed`), for which Linux sends a signal; never at a system call with a buffer that the process may not use, where the kernel would return an error that the model does not describe. By `Rights.overflows_access` and `Rights.exhausted_access` of lane aarch64-back. `LinuxSignal.linux`: it implies the row above |
| `LinuxText.lean`, `translateAny_process`, `translateHeapAny_process` | the strongest form (`OnLinux`): the process has the rights `Elf.linux`, that is the pages of the file, the stack, and whatever else the kernel maps (the vDSO and its data) as long as it is not at address 0 and not in the margin just below the stack (`Aside`, of lane aarch64-back). The premise `Elf.startable`, a check of the file, is gone: Linux can start each file that `translateAny` writes with any stack of at most `2 ^ 46` bytes (`translateAny_startable`, from the writer's `checkPages` and `checkRoom`). Left as premises: the text returns `r` with events `t`, the page size is 4, 16 or 64 KiB, `N` is a multiple of 16, and `N + G + P ≤ 2 ^ 46` |
| `LinuxText.lean`, `translateExecutable_process`, `translateHeapExecutable_process` | the same step for texts with a static bound for the stack (`RunsOnLinux`, `RunsHeapOnLinux`): each process that Linux starts from the file, with the rights `Elf.linux` for any other memory at all, has exactly one behavior, to write the bytes of the text and to exit with its status; with `malloc`, or the beginning of it up to a call that finds no room, where a store at address 0 ends the process (then nothing else may be writable at address 0). Premises: the text returns `r` with events `t`, the page size, and `N + P ≤ 2 ^ 46`. From `translateExecutable_correct`, `pages_rights` and the writer's two checks |

So each accepted text has a theorem from its characters to the process. In the
semantics of the text `malloc` always succeeds, as in CompCert. That it does
not in the process is the second case of the conclusion, not a premise, and
so is a stack that is too small.

Premises: `compileWith`, `compileCalls`, `compileRun`, `translate` and
`translateHeap` speak about any `ExternalCalls` and any model `X` of the
external functions with `Agrees X` (and `Plain X` for calls with additional
arguments); `compileConsole_correct` has the functions of `Console.library`,
builtins included, and no premise left. The executable files use `putchar`,
`exit`, `malloc`, `free` and builtin functions. They need no premise, unless
`Enough.assumed` is chosen, which the drivers do not need any more. For the
process, trusted are the model of the instructions (`Machine.exec`), of the
kernel (`Machine.Kernel`, here one that writes each byte), of the state in
which Linux starts a file (`Elf.Started`; `translateAny_startable` and
`Elf.started_exists` show that such a state exists for each written file) and
of its rights to memory: at least those of the file, and none just below the
stack or at address 0 (`Executable.Rights`; for `OnLinux` the pages of the
file and the stack as `Elf.pages` gives them, and `Aside` for the rest). They
are of lane aarch64-back, which compares them with real kernels in QEMU
(`tests/aarch64-linux.py`). Trusted as well are the preprocessor semantics and the
grammar of lane elab. All external functions are in one unit's program;
several texts are not linked here. `getchar` has no meaning in the semantics
of texts, whose functions depend on their arguments and the memory only.

The option `temps` allows functions that take or return structures, compound
literals and the other constructs for which the C-to-C passes make new
variables. Refused are texts outside of the fragments of the lanes typed, elab
and c2c: definitions of variadic functions, volatile variables, packed
structures, inline assembly, compound literals in static initializers,
`_Generic` in some forms, and GNU extensions. The preprocessor refuses what C
leaves undefined, characters beyond ASCII outside of comments, macro names
left open at the end of a text, and unevaluated divisions by zero in
conditions. A text must end in a newline.

For Apple, arguments beyond the parameters go on the stack. An import for such
a call records in its type how many parameters the function declares, so that
its code is the code of the call itself.

`memcpy` and volatile accesses are specified in expanded assembly, not
executed: a mark in front of the instruction sequence has the effect of the
external call, and the machine code proof replaces it by the sequence
(`memcpy`; volatile accesses stop at expanded assembly).

## Specialised copies

CompCert has one copy of `backend/*.v` and `cfrontend/*.v` and compiles it
against the `Archi`, `Op`, `Machregs`, `Conventions1` and `Builtins1` of the
configured architecture. LCC/Backend and LCC/Cfrontend are that copy, fixed to
x86-64. There were two ways to get the AArch64 one.

* **Parameterise the shared passes** over an architecture class. This changes
  the definitions behind `LCC.Compiler.transf_c_program_correct`, 100,000 lines
  of proofs that rely on case analysis over the concrete `Operation`, `Mreg`
  and `Addressing` types, and the compiled code of the production driver. The
  rule that the production compiler and its theorem stay as they are excludes it.
* **Specialised copies**, as CompCert's configure step makes them. This is
  what is done here, by a script instead of by hand.

`tools/specialise.py aarch64` writes `LCC/AArch64/<Module>.lean` from the
x86-64 source: namespace, imports, the ABI argument of `loc_arguments`, and the
edits listed with their reasons in `tools/specialise_aarch64.py`. Each edit
must match an exact number of times. `--check` fails if a committed file
differs from the output, so the copies cannot drift from the source unnoticed.
The script is not trusted: the results are ordinary Lean files and the kernel
checks every proof again.

Written by hand, from `aarch64/*.v` and `*.vp`: `SelectOp`, `SelectLong`,
`SelectDiv`, `ValueAOp`, `NeedOp`, `ConstpropOp`, `CombineOp` with their
proofs, `Conventions` and `OpCompat`, the builtins, `Cparser/Machine.lean`
and, from `aarch64/PrintOp.ml`, `PrintOp`.

What a third target reuses:

* the script, with a `tools/specialise_<target>.py`. The generated modules ask
  for the hand-written ones above, under the same names;
* `LCC/Target/VerifiedPass.lean`: a `VerifiedPass` is a relation between
  programs with a proof that it commutes with linking and gives a forward
  simulation, a `SoundTranslation` a function whose result simulates the
  source also after linking. `bind`, `optional` and `ofPass` compose them;
  backward simulation, behavior preservation and separate compilation follow
  once for all compositions;
* `StackRun.lean`, whose idea does not depend on the target: follow the only
  execution of the program before the stack is made of one block, without
  checking its steps, and record the largest stack;
* `LCC/Target/Evaluator.lean`: a bounded evaluator for the silent programs of
  any small-step semantics, whose result is proved to be the only behavior.

A 32-bit target cannot use the shared `Values` and `Events`, which fix 64-bit
pointers; see the note of the arm lane.

A name that is missing in `LCC.AArch64` may silently resolve to the x86-64 one.
`tests/AArch64Boundary.lean` therefore follows every definition that the
statements depend on, and every definition that the executable compiler runs,
and fails if one belongs to x86-64, apart from the data model (equal by `rfl`)
and the default NaNs of `Float.neg` and `Float.abs` (proved unused). It found
two such leaks: the builtin table of x86-64 in the first generated RTL
modules, and x86-64 NaNs in constant initializers (`double x = 0.0/0.0;`).

## The compiler

`lake build lcc-aarch64` builds a driver with the command line of `ccomp`
(`AArch64Main.lean`, `Pipeline.lean`): `-c`, `-S`, `-E`, linking, warnings,
code generation options, `-interp`, and a `compcert.ini` with `arch=aarch64`,
for Linux or macOS. It does not run the checks of the C front end, which is a
copy for the target's data model, builtins and structure passing. Not
verified: the printer and the external tools. Not available: `-g` and
`-dalloctrace`. The interpreter executes `Cexec.do_step`,
which is proved sound and complete for `Csem` as in Cexec.v (copied with its
proof); its external functions and output are not verified.

The options `-dparse`, `-dc`, `-dclight`, `-dcminor`, `-drtl`, `-dltl` and
`-dmach` write the files of CompCert's driver with the same names (since
2026-12-24). `CompilerTrace.lean` runs the passes of `Compiler.lean` and
records the program at the 13 places where `Compiler.v` calls a printer;
`CompilerTrace.transf_c_program_outcome` proves that its result is that of
`Compiler.transf_c_program`, and `Dumps.trace_outcome` that the run of the
driver ends as `Pipeline.compile`. The assembly file is still made by
`Pipeline.assembly`; with a dump option the unit is compiled a second time for
the files. The printers are not verified: `PrintOp.lean` is written after
`aarch64/PrintOp.ml`, those of Clight, RTL, LTL and Mach are generated copies,
those of the C syntax and of Cminor are the shared ones. Compared with
upstream by `tests/aarch64-dumps.sh`:

* RTL (nine files), LTL and Mach agree byte for byte.
* `.parsed.c`, `.compcert.c`, `.light.c` and `.cm` agree after all white space
  is removed: upstream breaks lines with OCaml's `Format`, the shared printers
  of LCC do not, on x86-64 as here.
* Two defects of the shared front end show in these four files, on x86-64 as
  here (reported on the board, not changed here): a structure or union
  without a name is `_N` with an `N` that is 2 less than upstream's, and
  `PrintCminor` writes the cases of a `switch` as unsigned numbers
  (`case 18446744073709551609LL` for -7) where upstream writes them signed.
* One defect is upstream's: see Upstream findings, single-precision
  initializers.
* If the front end fails, upstream has already written `.parsed.c`; LCC writes
  the files of the front end only when it succeeds, as the x86-64 driver does.

Four defects of the shared code were found on the way. The AArch64 copies
have the fixes, as listed edits; the x86-64 sources still have the defects:

* `Elab.lean`: a call of an undeclared function is replaced by the function's
  name. As a statement it disappears without an error.
* `ExtendedAsm.lean`: `%[name]` in an asm statement is not replaced.
* `Interp.lean`, `InterpRuntime.lean`: `printf` in the interpreter counts and
  prints the bytes from 128 on as two bytes each, in UTF-8.
* `StructPassing.lean` (found by lane elab): the pass numbers its new
  variables from 1. With `-fstruct-passing` a new `_res` can be taken for a
  global variable `_res`, which gives wrong code.

The comparison on GCC's torture programs (2026-12-29) showed five more
differences. All are in the shared front end and the same in `lcc` for
x86-64 against `ccomp` for x86-64. None changes the code: the assembly is
identical for all 839 programs that both accept. They are on the board for the
integration lane, and not changed here.

* A source file with a byte that is not UTF-8 is refused (`Tried to read from
  handle containing non UTF-8 data`). Upstream warns (`-Winvalid-utf8`) and
  compiles. `char t[] = "\377";` with the byte itself in place of the escape.
  This is the one program that upstream accepts and LCC does not.
* A variable or a type name declared with an unknown attribute gives the
  warning `unknown attribute ... ignored` again at each use. Upstream warns at
  the declaration only. `int b __attribute__((foo)); int main(void) { return
  b; }` has one warning there and two here. In 13 of the 16 accepted programs
  with other messages.
* A function type without a prototype is not taken as compatible with one
  that has a prototype: `void g(void); void (*f)() = g;` gives `incompatible
  conversion` here and no warning upstream, and `f == g` gives `comparison of
  distinct pointer types`. In the other 3 of the 16.
* After `illegal use of reserved keyword` LCC prints `Fatal error; compilation
  aborted.`, upstream does not; and upstream goes on after `size of array is
  too large` and reports `sizeof(...) overflows` for each use, where LCC stops
  with the one error. Programs that both refuse.
* The texts for syntax errors are those of the pre-parser's automaton
  (`unexpected LBRACE, expected SEMICOLON`), not the explanations that
  CompCert writes by hand for Menhir (`Up to this point, a list of
  declarators has been recognized ...`). The first line, with the position,
  is the same. 195 of the 225 refused programs with other messages.

One difference is in what is accepted (found with `-fall` on the same
programs, GCC's `pr70602.c`): with `-fpacked-structs`, a bit field in a
packed structure is refused by CompCert (`bit fields in packed structs are
not supported`, `cparser/PackedStructs.ml`) and compiled by LCC without a
message, as an ordinary bit field. The Lean port of the pass returns the
field unchanged where the OCaml code reports its three errors. Shared code
again, the same in `lcc` for x86-64; on the board for the integration lane.

`Val.sign_ext` and `zero_ext` with a width of 0 or less give 0 in LCC. So they
do in CompCert 3.17: `Zsign_ext` in `lib/Zbits.v` ends in
`if Z.odd x && zlt 0 n then -1 else 0`. An earlier version of this note said
that CompCert behaves as for width 1 there; that was the definition of older
releases.

## Limits, by the programs of tests/c that each one blocks

Counted by `tests/aarch64-front-coverage.sh`; the construct behind a refusal was read
in the program, and for four programs checked on a copy without it.

| limit | where it is | programs of tests/c |
|---|---|---|
| `-g` and `-dalloctrace` in `lcc-aarch64` | driver, expansion and printer; unverified code. The other dump options are there since 2026-12-24 | 0: no program asks for them, and all 84 compile |
| Debugvar | the pass is in `LtlBackend` with its proof and runs if `debug ()`; the driver never sets it without `-g` | 0 |
| builtins without a semantics | `ExpandedCompiler`, from CompCert C to expanded assembly | 4, all `va_start`: 22, 51, 75, 76. They have `Compiler.transf_c_program_correct` with the premise `ExternalCalls`, as in CompCert, but no instance of this premise describes `va_start`, which reads the frame of its caller |
| no static bound for the stack (recursion, calls through pointers) | the same | 10 have the theorem with the premise `FitsStack`; from the raw text the conclusion allows a fault below the stack instead |
| definitions of variadic functions | raw text: source semantics of the lanes typed, elab and c2c | 5: the four above and 65, whose function never reads its additional arguments |
| volatile objects | the same, and the machine code of lane aarch64-back | 3: 61, 63 and 80 are accepted without the qualifier. Until 2026-12-24 program 63 was also refused for an `inline` definition with a later `extern` declaration; lane elab's source semantics accepts that now (19af9d4, here by the merge), which `tests/aarch64-source.txt` records since 2026-12-29 |
| packed structures | raw text | 1: 66 is accepted without the attribute |
| a `switch` that jumps into a loop | raw text, C-to-C passes | 1 (58) |
| call of a function declared without a prototype and defined in the old style | raw text, check of C2C | 1 (64) |
| `__builtin_memcpy_aligned`, `__builtin_clz` and other builtins in the source semantics | raw text | 2 (68, 82) |

So below the raw text only `va_start` blocks programs of tests/c, and there
is no way around it inside CompCert's model of external calls. Each of the
13 refusals from the raw text is in the fragment of the lanes typed, elab and
c2c; this lane takes their extensions by a merge and `tools/specialise.py
aarch64`.

## Upstream findings

Recorded, not pursued and not reported. LCC does the same as CompCert, apart
from the prologue, which lane aarch64-back changed on purpose.

* **64-bit division by a constant is not strength-reduced on AArch64.**
  Smallest program: `long f(long x) { return x / 10; }`. CompCert 3.17 for
  AArch64 emits `movz x1, #10; sdiv x0, x0, x1`, where `int g(int x) { return
  x / 10; }` gets the multiplication by a magic number, and where CompCert
  for x86-64 multiplies for `long` too. The same for `%` and for the unsigned
  operators. Reason, read off the sources: `backend/SelectDiv.vp` asks
  `is_longconst`, which `aarch64/SelectLong.vp` does not define, so the name
  is `SplitLong.is_longconst`, and that one only knows a constant made of two
  32-bit halves (`Omakelong`), which the AArch64 port never builds. Right
  would be an `is_longconst` in `aarch64/SelectLong.vp` that recognises
  `Olongconst`, as the files of x86, RISC-V and PowerPC have. The code is
  correct, only slower. Reproduced with the reference build; `lcc-aarch64`
  emits the same.
* **The prologue of a large frame stores through a misaligned SP** (found by
  lane aarch64-back, which changed the prologue on purpose; its note has the
  details). Smallest program:

      int g(int, int, int, int, int, int, int, int, int);
      int f(void) { char a[600]; a[0] = 1; return g(1, 2, 3, 4, 5, 6, 7, 8, 9) + a[0]; }

  CompCert 3.17 emits `mov x15, sp; sub sp, sp, #616; stp x15, x30, [sp, #0];
  sub sp, sp, #8`. At the `stp`, SP is 8 modulo 16 and is the base of a store.
  The AAPCS64 wants SP at a multiple of 16 whenever it is used to access
  memory, and Linux and macOS let the processor check it, so this should be a
  fault there. Reason, read off `aarch64/Asmexpand.ml`, case `Pallocframe`:
  with `sz1 = sz - linkofs` larger than 512, SP goes down by `sz1` first, and
  `linkofs` is 8 modulo 16 when a call passes an odd number of 8-byte words
  on the stack. Right is one `sub` by `sz` and `stp x15, x30, [sp, #linkofs]`,
  which is what LCC emits. The smaller frames are fine: their `stp` writes SP
  back without using the misaligned value. Reproduced as text with the
  reference build; not run on a processor that checks SP (Unicorn does not).
  In the comparison below it is the "corrected prologue": 1 of 301 files for
  Linux, 3 for macOS, among them `tests/c/66_layout_bounds.c` for macOS.
* **The dumps print a single-precision initializer as a wrong number.**
  Smallest program: `float x = 7.25f;` with `-dc`, `-dclight` or `-dcminor`.
  CompCert 3.17 writes `float x = 7.51194799047765e-317;` (in `.cm`:
  `float32 7.51194799047765e-317`), on every target. Right is `7.25`, which
  is what LCC writes. Reason, read off the sources:
  `cfrontend/PrintCsyntax.ml` line 473 and `backend/PrintCminor.ml` line 359
  convert the `Init_float32` value with `camlfloat_of_coqfloat`, the
  conversion for doubles, instead of `camlfloat_of_coqfloat32`; the 24-bit
  mantissa is then read as a subnormal double. Only the dump files are
  affected, not the code. Reproduced with the reference build on
  `test/regression/initializers.c`, `initializers2.c` and
  `builtins-common.c`.
* `cparser/Machine.ml` marks the structure passing of the AArch64
  configuration with `(* Wrong *)` itself (`SP_ref_callee`, `SR_ref`): known
  upstream, CompCert's structures do not follow the AAPCS64. LCC has the same
  values.

## Tests

All of them compile C or RTL programs and run or compare the results.

* `tests/aarch64-c-compare.sh linux|macos`: assembly text and messages of
  `lcc-aarch64` against upstream `ccomp` built for AArch64, byte for byte, with
  the same command line from the C file, on tests/c, tests/aarch64-upstream/c
  and CompCert's own test directory (c, compression, raytracer, regression,
  spass), or on the files given. A program that both accept is compared in
  its assembly also when the warnings differ (class `WARNINGS`, since
  2026-12-29); `MESSAGES` are programs that both refuse with other texts.
* `tests/aarch64-callconv.py DIR FIRST LAST` writes C files for the calling
  conventions: functions with up to 14 parameters of random scalar types and
  small structures, their calls, calls of external functions and of variadic
  functions with the same arguments. They go through the comparison above.
* `tests/aarch64-select.py DIR FIRST LAST` writes C files for instruction
  selection, constant propagation and the addressing modes: 40 functions a
  file over random expressions with the constants, shifts, masks, casts,
  comparisons, array accesses and builtin functions for which `SelectOp.vp`,
  `SelectLong.vp`, `SelectDiv.vp`, `ConstpropOp.vp`, `CombineOp.v` and
  `Builtins0.v` have special cases; a fifth of them call an inline function
  with constant arguments. They go through the two comparisons, of the
  assembly and of the intermediate programs.
* `tests/aarch64-corpus.sh FILE.c ...`: the measures of the coverage table
  at the end for any set of files: the comparison above for both systems,
  the theorem of `ExpandedCompiler` that covers each program, and the raw
  text with the library `more.h` in front through
  `tests/aarch64-executable.sh`, whose files run in the emulator against a
  native build by gcc with wrapping signed arithmetic.
* `tests/aarch64-dumps.sh linux|macos`: the intermediate programs against
  upstream on the same files: the 15 files that `-dparse -dc -dclight
  -dcminor -drtl -dltl -dmach` write for a program.
* `tests/aarch64-c.sh`: tests/c, compiled and executed in the semantics of
  `Asm.v` for both ABIs (`tests/AArch64C.lean`), against native binaries.
* `tests/aarch64-csmith.sh linux|macos`: the same for programs that Csmith
  makes.
* `tests/aarch64-source.sh`: the unedited files of tests/c from the text to
  expanded assembly, for both ABIs. `tests/aarch64-source.txt` records which
  theorem covers each file or why it is refused. Output and status that the
  theorem gives are compared with a native build.
* `tests/aarch64-executable.sh`: C files to ELF files, which run in the emulator
  Unicorn. Output and status are compared with those of the theorem and with
  a native build. The programs in `long` are compiled without a run of the text.
  With `LIBRARY=1` the texts have the C library of `tests/aarch64-elf/include` in
  front, and with `MALLOC=1` its memory comes from the verified `malloc`.
  Programs without a static bound for the stack run with 4 and 64 KB too, and
  must do the beginning of their output and fault where the theorem says.
* `tests/aarch64-csmith-source.sh FIRST LAST`: the same for the raw text of
  programs that Csmith makes, with Csmith's headers.
* `SOURCE=1 tests/aarch64-elf-upstream.sh`: the same for CompCert's own test
  programs, or others.
* `tests/aarch64-interp.sh linux|macos`: `-interp` against upstream, output,
  messages and status.
* `tests/aarch64-run.py` (lane aarch64-back): the assembly text, assembled,
  linked and executed in an AArch64 CPU emulator.
* `tests/AArch64Rtl.lean`, `tests/AArch64Ltl.lean`: programs written in RTL and
  LTL, executed before and after each part of the pipeline by the verified
  evaluators, and compared with an independent interpreter for the generated
  assembly. The allocation validator must refuse seven kinds of changed
  allocations.
* `tests/AArch64Boundary.lean`: dependencies and axioms, see above.

Results of 2026-12-24. Run again by the second agent of the lane the same
day, on the tip 1ab34b9 with the reference compilers that lane aarch64-back
built: the first row (same numbers), the emulator on tests/c (84 of 84 for
both systems, with a limit of 600 seconds; `41_nbody` needs more than the 60
of the default on a busy machine), tests/c from the raw text (same numbers),
`tests/AArch64Boundary.lean`, `tools/specialise.py aarch64 --check`, and the
builds (`lake build LCC`, 3051 jobs; with the four AArch64 executables, 3179),
and the execution in `Asm.v` (144 pass, 16 skipped for the two ABIs together,
none fails). The row of the intermediate programs is new.
The other rows are the first agent's:

| test | Linux | macOS |
|---|---|---|
| comparison with upstream, 301 C files | 296 identical, 1 corrected prologue, 4 rejected by both | 294 identical, 3 corrected prologues, 4 rejected by both |
| the same with `-O0`, `-Os` and 6 other sets of options | no other difference | no other difference |
| calling conventions, 300 generated files (2400 functions, 7200 calls) | all identical | all identical |
| instruction selection, 300 generated files (12000 functions, 3500 calls of the 25 builtin functions with a semantics) | assembly identical, also with `-O0`, `-Os`, `-Obranchless` and 4 other sets of options; all 15 files of the intermediate programs identical | assembly and intermediate programs identical |
| intermediate programs, the same 301 files | RTL, LTL, Mach: all files of the 297 accepted programs identical. Front end: 209 programs agree up to line breaks, 85 also differ by the two known defects of the shared printers (81 names of structures, 7 cases of a `switch`), 3 by upstream's single-precision initializers, none otherwise | the same numbers |
| GCC's `gcc.c-torture/execute`, 1679 files (GCC at 9bf2a58, January 2026), run on 2026-12-29 | 839 accepted by both: assembly identical for all. 839 rejected by both, 225 of them with other messages. 1 accepted by upstream only (a byte that is not UTF-8) | 838 accepted by both: 837 identical, 1 corrected prologue. 840 rejected by both, 225 with other messages. The same 1 |
| the same files, intermediate programs | RTL, LTL, Mach identical for all 839; the front-end files agree up to line breaks for 754, 83 also differ by the two known defects of the shared printers, 2 by upstream's single-precision initializers | the same for the 838 (753, 83, 2) |
| the same files with `-fall`, and with `-fall -O0` and `-fall -Os` | 960 accepted by both each time: assembly identical for all. 1 more accepted by LCC only (a bit field in a packed structure) | 959 accepted by both each time: 958 identical, 1 corrected prologue. The same 1 more |
| Csmith, 440 programs for Linux, 400 for macOS | all identical | 93 identical, 307 with the corrected prologue |
| Csmith, intermediate programs, seeds 1 to 200 (`DUMPS=1`) | all 15 files of each program identical | the same |
| emulator, 91 programs | all agree with a reference | all agree with a reference |
| `-interp`, 200 programs | 145 agree, 42 undefined for both, 13 left out | the same |
| execution in `Asm.v`, 80 programs | 72 pass, 8 skipped | the same |

The corrected prologue is lane aarch64-back's deliberate deviation. Left out:
13 programs for which upstream's interpreter takes more than 5 seconds
(`37_binarytrees` to `47_spectralnorm`, `60_recursion` and `frames`; the row
is the second agent's run, the first counted 146, 41 and 12 on 199 files); 4 with
more than 150 million instructions in the semantics of `Asm.v`, which run in
the emulator. Skipped there: 4 programs that use `va_start`, which has no
semantics before expansion, and 4 whose behavior is undefined according to
`ccomp -interp`.

`aarch64-run linux -coverage FILE.i` tells whether `ExpandedCompiler` accepts a
program. Counted again on 2026-12-24, after lane aarch64-back's last builtins:

| programs | covered, static stack bound | covered, premise `FitsStack` | not covered |
|---|---|---|---|
| tests/c, 84 | 70 | 10 | 4, `__builtin_va_start` |
| CompCert's test/c, compression, raytracer, spass, 101 | 24 | 77 | 0 |
| CompCert's test/regression and tests/aarch64-upstream/c, 116 | 77 | 28 | 4, `__builtin_va_start`; 7 need options that the test program does not take |
| GCC's `gcc.c-torture/execute`, the 839 of 1679 files that compile (2026-12-29) | 786 | 18 | 35, `__builtin_va_start` |

A unit without `main` has no bound, which is most of SPASS. No builtin without
a semantics is left in these programs but `va_start`; the earlier version of
this note counted 3 more.

From the raw text to a process, with Linux's ABI. Accepted means that all checks
succeed, so that one of the theorems above speaks about the ELF file. The files
ran in the emulator, with the C library of the tests and the proved `malloc`:

| programs | accepted | result of the accepted ones |
|---|---|---|
| tests/aarch64-executable | 10 of 10 | all agree with gcc |
| tests/c | 71 of 84 | 67 agree with gcc, 2 with CompCert for x86-64 where gcc does not compile them, 2 not compared (conversions that C leaves undefined) |
| CompCert's test/c and test/regression | 69 of 105 | 68 agree with CompCert for x86-64; `NaNs` prints the sign of default NaNs, in which the processors differ |
| c-testsuite, 220 programs | 187 | all agree with gcc |
| GCC's `gcc.c-torture/execute`, 1702 files | 736 | 727 agree with gcc, 1 with CompCert; 7 are undefined in C and do what CompCert for x86-64 does; `980709-1` needs a better `pow` than that of the test library |
| the same on 2026-12-29 with `tests/aarch64-corpus.sh`: 1679 files (GCC at 9bf2a58), 1671 with a `main`, after lane elab's extensions of 24 December | 754: 739 with a static stack bound, 15 for any stack | 751 agree with gcc, built with wrapping signed arithmetic as CompCert defines it (six programs test this), 1 with CompCert; `pr34099-2` reads variables without a value; `980709-1` as above |
| the texts of that run again on 3e2c1cd, with lane elab at 73e1145 and lane c2c at 8c1f4e4 merged | 756: 741 with a static stack bound, 15 for any stack. The 2 more are `fprintf-1` and `printf-1`: lane elab's preprocessor takes a macro whose variable arguments have a name (918c01b) | 753 agree with gcc, 1 with CompCert; the same two do not |
| Csmith, seeds 200-259 and 300-499 without 37 that do not end within a second or two | 223 of 223 | all agree with gcc |

The 914 refusals of the torture programs in the last run: 526 that the
compiler's front end does not accept either (GCC's builtins and extensions),
210 by the grammar of the source semantics, 136 by the check of Elab, 26 by
the preprocessor's, 6 by C2C's, 4 by the C-to-C passes', and 6 that call a
function for which the test library has no code. One file has a byte that is
not UTF-8. In the run before the merge the preprocessor refused 30 and Elab
134: of the four programs with such a macro two are accepted now, and Elab
refuses the other two (`fprintf-chk-1`, `printf-chk-1`).

With stacks of 4 and 64 KB no program without a static bound differs from the
theorem: it gives the same result, or the beginning of the output and a fault.
`tests/aarch64-source.sh` (tests/c to expanded assembly, both ABIs, with a run
of the text): 110 of 152 accepted, and the results agree with a native build.
Run again on 2026-12-29 after the merges (2 minutes): the same 110, and the
42 refusals as recorded but for program 63, whose reason changed (see the
table of limits).

Commands (Lean ones through `lean-job`):

    python3 tools/specialise.py aarch64 --check
    lake build LCC.AArch64 lcc-aarch64 aarch64-run
    lake env lean tests/AArch64Boundary.lean        # also Rtl, Ltl, Stacking
    lake build aarch64-source && tests/aarch64-source.sh && tests/aarch64-executable.sh
    MALLOC=1 LIBRARY=1 tests/aarch64-executable.sh [FILE.c ...]
    SOURCE=1 MALLOC=1 COMPCERT_ROOT=<compcert> tests/aarch64-elf-upstream.sh
    tests/aarch64-csmith-source.sh 200 259
    UPSTREAM=<dir> COMPCERT_ROOT=<compcert> tests/aarch64-c-compare.sh linux
    CCOMP=<x86-64 ccomp> RUNTIME=<its runtime> tests/aarch64-c.sh
    UPSTREAM=<dir> COMPCERT_ROOT=<compcert> tests/aarch64-front-coverage.sh

## Coverage of tests/c

Output of `tests/aarch64-front-coverage.sh` (4 to 8 minutes). Run on
2026-12-24 on the tips 1ab34b9 and 6ac496a, and on 2026-12-29 on 4a8a4d8 and
on 3e2c1cd, the last one after the merges of lanes elab 73e1145 (which holds
lane machine), c2c 8c1f4e4 and aarch64-back 0587a8e: the same numbers each
time. The emulator is Unicorn as a Python module, with
clang and lld as assembler and linker; nothing was installed for it.

| 84 programs | Linux | macOS |
|---|---|---|
| compiled by `lcc-aarch64`: `Compiler.transf_c_program_correct` from CompCert C to assembly | 84 | 84 |
| assembly text identical to upstream `ccomp` | 84, 0 with the corrected prologue, 0 other | 83, 1 with the corrected prologue, 0 other |
| same output and status in the emulator as a reference build | 84, 0 not | 84, 0 not |
| `ExpandedCompiler.transf_c_program_correct`: CompCert C to expanded assembly, static stack bound | 70 | |
| `ExpandedCompiler.compile_correct`: the same with the premise `FitsStack` | 10 | |
| not covered there: `__builtin_va_start` | 4 | |
| **raw text to the Linux process, strongest theorem**: the process does what the text does | 61 | |
| the same, or it stops at a `malloc` without room | 0 | |
| no static stack bound: the same, or the beginning and a fault below the stack | 8 | |
| no static stack bound, with `malloc` | 2 | |
| accepted only with a run of the text | 0 | |
| refused by the check of: C2C | 1 | |
| refused by the check of: C-to-C passes | 1 | |
| refused by the check of: Elab | 11 | |

In the three classes of the brief: 71 programs have the strongest end-to-end
theorem, from the characters of the text to the process, without a run of the
text (61 with the exact conclusion, 10 with the two weaker ones); none is
accepted only with a run; 13 are refused, by the constructs in the table of
limits above. Of the 71 files, 67 do in the emulator what gcc's build does, 2
what CompCert's does where gcc refuses the program, and 2 convert numbers out
of range, which C leaves undefined, and are not compared. The theorems of
the 71, in their form for the process that Linux makes
(`Integration/LinuxText.lean`): `translateExecutable_process` for the 61,
`translateAny_process` for the 8, `translateHeapAny_process` for the 2. The
script decides acceptance by running the compilers of these theorems
(`translateExecutable`, `translateAny`, `translateHeapAny`). The rows for macOS
that are empty have no counterpart: the process theorems are for Linux, and
`tests/aarch64-source.sh` covers Apple's ABI up to expanded assembly.
