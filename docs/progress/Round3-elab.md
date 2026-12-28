# Cabs semantics and validation of the elaborator

Three fragments are finished. Each has a semantics on the Cabs tree, a checker for the output of
the real `Elab`, and proofs that accepted pairs have the same observations. The first two sections
describe the largest one and its connection from raw text to machine code.

| Fragment | Unchanged corpus programs | Typed side |
| --- | --- | --- |
| Units with objects (`ElabObject*`) | 73 of 84, see its tests | `CSemantics.Objects` |
| Integer units (`ElabScalar*`) | 01-08, 16, 17, 32, 34 | `CSemantics.Scalars` |
| Int functions with calls (`ElabFun*`) | 01-05, 07, 08 | `CSemantics.Calls` |

# State of the lane on 29 December

Branch `round3/elab`. This section has what was added after the lane was taken over on 24 December; the
sections after it describe the earlier work and were brought up to date where a number changed.
`round3/machine` 6f2f63a is merged (root build 3035 jobs).

## The strongest theorem: from the raw text to a loaded file

`LCC/Driver/Integration/TextStarts.lean`, namespace `LCC.Integration.Source` (semantic proofs; the checks are a
checked translation validation of one compiler run and one linked file).

| Theorem | Line | Route |
| --- | --- | --- |
| **`translateImageRaw_starts`** | 41 | No run. Units with a static bound on the stack that call `printf`, `putchar`, `puts`, … (`Console.library`) |
| `translateImageWith_starts` | 59 | After one run of the expanded Asm inside the check, for accesses through pointers that cannot be bounded without it. The conclusion has a second case: the expanded Asm runs out of the stack of CompCert's Asm after a part of the events (`Raw.Overflows`) |
| `translateHeapImageStatic_starts` | 74 | No run. With `malloc`, for units that do not import `free` |
| `translateHeapImageWith_starts` | 92 | After one run. `malloc` and `free`, any depth of the stack that the run needs; a second check excludes the case of the overflow |
| **`translateWriterImage_starts`** | 117 | After one run. Functions that write memory (`memcpy`, `strcpy`, `sprintf`, …: the 24 of `Strings.console`), `malloc`, `free` |
| `translateImageRaw_bootable`, `translateWriterImage_bootable` | 145, 156 | The states of the conclusion exist |
| `translateImageRaw_launches`, `translateImageWith_launches`, `translateHeapImageStatic_launches`, `translateHeapImageWith_launches`, **`translateWriterImage_launches`** | 176, 190, 205, 222, 245 | The five above with machine's `Launches` (`Loader.lean` 645) in place of `Starts`: the free region is described without a table of the checker, see below |

Statement of the first one, in words. Premises:

1. `translateImageRaw opts env name source candidate exe temps = some i`: the checks of the lane accepted the raw
   text `source` with the headers in `env`, the output `candidate` of the real preprocessor, the captured run
   of the compiler and the bytes `exe` of the linked file (preprocessor model, parser, validator of `Elab`, check
   of the transformations, c2c's checks of the conversion and of the compiler's passes, machine's
   `checkImageRaw`). Nothing runs.
2. `shareable i.imports = true`: the imports of the file can be served by one family of functions, each
   under one signature (a decidable check on the file).
3. `Returns (linked Console.library.model temps) env name source (r, t)`: the text, as the preprocessor model
   translates it, returns `r` with the events `t` under the Cabs source semantics with the model of the
   library. Nothing is claimed for a text without a value or one that does not end.

Conclusion: `i.exe = exe`, and machine's `Starts` (`LCC/X86/Binary/Calls/Loader.lean` 440) for the depth
`stackDepth` = 8,388,600 bytes: for every load bias and every state `s` that is `Booted` (the segments of the file are
mapped as its headers and relocations say, RIP is at the symbol `main`, there are `depth` bytes below RSP that
meet no segment; all registers but RIP and RSP, the flags and all other memory are arbitrary), with RSP
congruent to 8 modulo 16, and for every arena of free memory, and all values of undefined flags, **there are
external functions that obey the contract of the library**, and with them the bytes run along one list of
addresses to the return address of the caller of `main`, make exactly the events `t`, leave `r` in EAX, RSP
and the callee-saved registers as the ABI says, and change no byte outside the stack below RSP, the variables
of the image and the arena; or the run stops at a call of `malloc` for which the arena is too small (`Starved`).

A correction, from lane machine's board entry of 29 December 01:45: the `Loaded` inside `Booted` of
`round3/machine` 3073c60, on which commits d6b3459 to e1a3b2a of this branch were built, asked for every byte of
every segment to be as in the file. No real process meets that (glibc rewrites entries of `.dynamic` and two
words at DT_PLTGOT), so the theorems were true and said nothing about a real process. Since the merge of
6f2f63a, `Loaded` speaks of the bytes of segments that are not writable and of the object symbols that the
program names, with the relocations R_X86_64_RELATIVE applied; machine's `tests/binary-loaded.sh` compares
exactly these bytes with real processes under gdb (168 images of `tests/c`, a test of lane machine, not run
here). The statements and proofs in `TextStarts.lean` did not change with it.

What is not in the statement any more: a table of the checker (`Caller`), and a premise that the C library
obeys a contract. What is still assumed and not proved: the machine model itself (decoder and instruction
semantics of machine's `step`), that the kernel loads a file as `Booted` says, and that the real C library
behaves like the functions whose existence is proved (the theorem shows that *some* functions do what the
model says; glibc is not verified). The theorems with `Answers` (for *all* functions that obey the
contract) remain, see the next table.

`translateWriterImage_starts` has `composable i.imports` in place of `shareable`, the text returns under
`heap Strings.console.model` (typed's `malloc` and `free`), the check contains one run of the expanded Asm with a
budget `fuel` (it refuses when the budget is used up), and `depth` is the stack that this run needed.

Existence (`…_bootable`): for an accepted image, any bias up to 2^45 (0 for a file of type ET_EXEC), any stack
pointer `sp` with `2^46 + depth ≤ sp` above the segments and any arena of at least 16 bytes above it, there is
a state that is `Booted` and has this arena. So the conclusion of `Starts` is about at least these states.

`Launches` (the `…_launches` theorems, same premises, same proofs up to the last step, which is machine's
`checkImageRaw_launches`, `checkImageRawWith_launches` or `checkImageWrites_launches`): the words "for every arena
of free memory" above are replaced by elementary ones. For every region `[A, A + N)` with `0 < A`, `16 ≤ N`,
`A + N < 2^64`, whose first word holds `A + 16`, which lies below the stack region (`A + N ≤ RSP - depth`) or
above the return address (`RSP + 8 ≤ A`) and is apart from every segment of the file at this bias. The
conclusion is the same, and the bytes that may change are named directly: those owned by the image and those of
the region. No definition of the checker occurs in the statement except through the image `i` itself.

## New theorems (semantic proofs, composed from the theorems of lanes c2c and machine)

All are in namespace `LCC.Integration.Source` unless said otherwise, and all have the same form: a check of
the lane accepted the raw text together with the output of the real compiler (a checked translation
validation), and the text returns under the source semantics. Nothing is said about a text without a value.

| Theorem | File and line | What it adds |
| --- | --- | --- |
| `translateRaw_behaviors`, `translateHeap_behaviors`, `translateHeap_writer_behaviors` | `LCC/Driver/Integration/TextBehaviors.lean` 40, 50, 62 | The expanded Asm has exactly the behaviors of the text (an equivalence for every `ProgramBehavior`), for units with small copies, with `malloc`/`free`, and with functions that write. |
| `translateImageRaw_performs`, `translateHeapImageStatic_performs`, `translateHeapImageWith_performs` | `LCC/Driver/Integration/TextPerforms.lean` 34, 43, 54 | From the text to the bytes of the image with machine's `Performs`: there are functions that obey the contract, so the statement about all of them is not empty. |
| `translateWriterImage_performs` | `LCC/Driver/Integration/WriterImage.lean` 82 | The same for units whose external functions write memory (`Strings.console`, 24 functions), with `malloc` and `free`. |
| `Answers.until` (namespace `LCC.Binary.Calls`) | `LCC/Driver/Integration/TextExit.lean` 177 | What the bytes do when one imported function does not return. |
| `translateImageRaw_exits`, `translateWriterImage_exits` | `LCC/Driver/Integration/TextExit.lean` 221, 232 | From the text to the bytes for texts that call `exit` or `abort`. |

Premises, in words:

- `translateRaw_behaviors` and the two next to it: the check accepted (`translateRaw … = some …`); the library is
  `Honest` (it gives no result to a name that CompCert gives a meaning) and `Plain` (it does not look at the
  declared parameter types); the text has some behavior. Conclusion: a behavior of the expanded Asm is a
  behavior of the text and conversely.
- The `_performs` theorems: the check accepted the image; `shareable i.imports = true` (for writers
  `composable`): the imports can all be served by one family of functions, each under one signature; the text
  returns `r` with the events `t` under the model `Console.library` (with typed's `heap` where `malloc` is used).
  Conclusion: machine's `Answers` (for every caller with an aligned stack of the stated depth, every load address
  and all functions that obey the contract, the bytes make the events `t` and return `r`) and `Performs` (such
  functions exist for every arena of free memory; the run may stop at a `malloc` that returns 0).
  `translateHeapImageWith_performs` and `translateWriterImage_performs` need one run of the expanded Asm inside
  the check, with a budget `fuel`; the check refuses when the budget is used up.
- `Answers.until h name caller fits obeys`: `h` is machine's `Answers`; `obeys` says that the functions of the
  environment obey the contract at every call except possibly at the entry of the import `name`, about which
  nothing is assumed. Conclusion: the bytes return as in `Answers`, or the run is starved by `malloc`, or it
  reaches the entry of `name` (`Reaches`) along a prefix of the addresses of `Answers`.
  **Not proved:** which events were made before that entry, and that the argument register holds the status.
  This needs the invariant inside machine's proof and is asked for on the board.
- `translateImageRaw_exits` (no run, library `Exit.reads`) and `translateWriterImage_exits` (one run, writer
  `Exit.console`): the text returns under a model in which **`exit` and `abort` return** after an event
  `exit(n)` or `abort()`. This is not the C function. With `Answers.until` for `exit` and for `abort` the two
  together say: with a C library whose `exit` does not return, the bytes reach the call of `exit` or return as
  the model says. `Exit.ended` (`LCC/Cparser/ObjectExit.lean` 67) cuts the events at the first mark and gives
  the status; `ended_prefix` (75) is the only fact proved about it.

`#print axioms` of all of them is `[propext, Classical.choice, Quot.sound]` (`tests/integration/TextCorpus.lean`, 39 lines with those of `TextStarts.lean`, checked at the tip after the merge of `round3/machine` 6f2f63a).

## The source semantics reads more (definitions; `validate_behave` and `validate_iff` hold as before)

- `inline` functions with external linkage. C99 gives such a definition no code of its own, and neither do
  CompCert and the semantics: the unit is accepted if the function is only called where the definition is seen.
- Arrays of size zero (`int tail[0]`, a GNU extension that CompCert accepts), also as a member.
- The hints `noinline`, `noclone`, `unused`, … after `*` in a declarator and on parameters.
- `aligned` after the closing brace of a structure: `struct x { … } __attribute__((aligned(8))) v;` aligns the
  type, as in CompCert (`get_definition_attrs`, `cparser/Elab.ml`) and gcc. `gather` in `ElabObjectTypes.lean`
  moves such attributes to the structure. Before the keyword `struct`, or apart from the brace, gcc aligns the
  object and CompCert the type; these units are refused (`aligned-before.c`, `aligned-apart.c` in the tests).
  Not for members.
- `LCC/Cparser/ObjectExit.lean`: `Exit.writer W` and `Exit.library L` add `exit` and `abort` to a model, as
  functions that make an event and return.

## Counting statements (local branch `round3/elab-count`, not pushed)

Lane typed changed its semantics (`round3/typed` 45fd79e): in a statement `x++;`, `x--;`, `++x;`, `--x;` on a
variable of type `int` or `long` the read and the write are one *update*, and two updates of one variable in
unsequenced calls do not clash. So `f() + g()` has a value when both only count in a global. Of `tests/c`
this reaches 37; 60 and 69 stay without a value for other reasons (typed's board entry of 24 December, 16:30).
The Cabs side is done on the local branch `round3/elab-count` (tip 9280778, which
has `round3/typed` ebdb9c4 merged): `designates`, `counts`, `discard` in `ElabObjectSemantics.lean`,
`TypedExpr.counts` in `ElabObjectExprProof.lean` (the elaborated expression counts exactly when the source
expression does), and `validate_behave`, `validate_iff` build unchanged. Seven tests in
`tests/ElabObjectProof.lean` there (`count-twice.c` 23, …, four without a value).
On 29 December typed changed `discard` once more (9ff3ce9): the read and the write become one update only if
the variable had the bytes of an integer before the statement (`solid`). Commit 9280778 of the count branch has
the same test in the Cabs-side `discard` and in `Mode.discard` (`ObjectMode.lean`); no proof needed a change.
Checked there: `lake build LCC.Cparser.ElabObjectComplete` (106 jobs, status 0) and
`tests/ElabObjectProof.lean` (status 0, the seven count tests as before). The root was not built on that branch
this time.
It is **not** on `round3/elab`: with 45fd79e and later the module `LCC/Cfrontend/C2CObjectReach.lean` of lane c2c does
not build (its order proof must allow two updates of one cell), and with it nothing from the text to the Asm.
On the count branch at 20686eb the root build failed in that module only; the modules that import it were not built. When lane c2c has taken
typed's updates: `git merge round3/c2c round3/elab-count` here, build the root, run the tests.

## Refusals by class

`tests/text-refusals.py STAGES OUT FILE.c|DIR…` runs the compiled `tests/integration/TextStages.lean` on raw
texts and classifies each refusal by the stage and by what the text contains. `ccomp` decides whether a file is
CompCert C at all. Counts of 29 December at d6b3459, all files run again (4 minutes with 4 jobs); these are runs
of the checks, not theorems.

| Suite | Files | Accepted up to the expanded Asm | Not compiled by `ccomp` | Refused by a check |
| --- | --- | --- | --- | --- |
| `tests/c` | 84 | 70 | 0 | 14 |
| c-testsuite `single-exec` | 220 | 197 | 11 | 12 |
| GCC `gcc.c-torture/execute` | 1702 | 766 | 787 | 149 |

Lane c2c's numbers at the start (770 of 1695 and 12 of 220 refused) counted the files that `ccomp` does not
compile among the refusals. Of the 915 torture programs that are CompCert C, 766 are accepted (before: 690 of 842
with the script of that time).

Refused of `tests/c`:

| Class | Files | Which | Inside CompCert C? |
| --- | --- | --- | --- |
| Definition of a function with variable arguments | 5 | 22 51 65 75 76 | No behaviour: a call with more arguments than parameters is stuck in `Csem` |
| Volatile object with static storage | 3 | 61 63 80 | Every read is an event with a value chosen by the environment: not one value |
| `__builtin_memcpy_aligned` | 2 | 68 82 | Yes. Needs a typed semantics of block copies (lane typed: not this round) |
| Builtin instructions (`clz`, `bswap`, …) in the code | 1 | 67 | No semantics in CompCert's Asm |
| Call of a function without a prototype | 1 | 64 | No behaviour in CompCert C |
| Packed structure | 1 | 66 | Yes, with `-fpacked-structs`. The source semantics has no packed layout |
| Unstructured `switch` (refused at the transformations) | 1 | 58 | Yes. Needs a typed semantics of a `case` inside a nested statement (lane typed: not this round) |

Refused of the GCC programs (149), largest classes: 45 definitions of functions with variable arguments, 27
volatile objects with static storage, 26 `main` with parameters (`Csem` has no initial state for it), 7 packed
structures without the option, 7 where the comparison with `Elab` fails (3 of them implicit declarations of
functions), 6 at the conversion, 6 at the preprocessor (20131127-1, pushpop_macro, va-arg-21, wchar_t-1,
widechar-1, and 20000227-1, whose string literal has a byte outside of UTF-8), 4 attribute `mode`, 4 other
attributes (`weak`, `externally_visible`, `aligned` without an argument, and a vector), 4 vectors, 3 at the
transformations. The first three classes
are 98 of the 149 and have no behaviour, or not one, in CompCert C. Of c-testsuite (12): 5 at the preprocessor
(a condition with an operand that is not evaluated, `#line` with a macro, `#pragma push_macro`, `wchar.h`, and
00201), 2 at the conversion, 2 at the transformations, `main` with parameters, one comparison, one variadic
definition.

Classes removed since the takeover (all in the source semantics): `inline` with external linkage, arrays of size
zero, hints after `*` and on parameters, `aligned` after a closing brace, and in the preprocessor variable
arguments of a macro with a name (printf-1 and fprintf-1; the two other files with such macros now stop at a
volatile object). Accepted torture programs before: 690.

## Values of the accepted texts next to native runs (a test)

`tests/integration/text-values.sh FILE.c …` evaluates each text with the source semantics (budget 1,000,000,
60 s), compiles it with gcc and compares the printed text and the exit status.

| Suite | Accepted texts | Value, equal to gcc's run | Up to `exit` or `abort`, equal | Value, but gcc does not compile the file | No value | No result in 60 s | Different |
| --- | --- | --- | --- | --- | --- | --- | --- |
| GCC torture | 764 | 350 | 343 | 5 | 62 | 4 | 0 |
| c-testsuite | 197 | 187 | 0 | 0 | 10 | 0 | 0 |

The table is of 24 December, for the 764 texts accepted then; of the two accepted since, printf-1 has the value
of gcc's run and fprintf-1 has none. Before `Exit.console`, 377 of the 764 torture texts had no value, 346 of them because they end with `exit(0)`:
the theorems had no case for them. The 62 without a value: undefined behaviour in CompCert C that gcc tolerates,
a function `int f() {}` whose missing result is not used but is a statement of its own in the caller, functions
that the model of the library does not have (`isprint`, …). They were not examined one by one.

## Upstream findings

1. **A declaration with `extern` after an `inline` definition is ignored.** Smallest program:

   ```c
   inline int twice(int x) { return 2 * x; }
   extern int twice(int x);
   int (*f)(int) = twice;
   int main(void) { return f(21); }
   ```

   C11 6.7.4p7: if a file-scope declaration of the function has `extern` or lacks `inline`, the definition is an
   external definition. gcc and clang return 42. CompCert 3.17 warns that the `extern` declaration is ignored,
   prints no code for `twice`, and the link fails with an undefined reference to `twice`. Reproduced with
   `ccomp` 3.17; `lcc` does the same, so it is left as it is. The source semantics refuses such a unit.
2. **`aligned` in the specifiers of a declaration that defines a structure goes to the type.** Smallest program:

   ```c
   __attribute__((aligned(32))) struct x { int a; int b; } v;
   int main(void) { return sizeof(struct x) + sizeof v; }
   ```

   gcc returns 16 (the attribute is for `v`; the type keeps size 8), `ccomp` 3.17 returns 64 (`get_definition_attrs`
   gives every attribute of the specifier list to the structure). The same for
   `struct x { int a; int b; } const __attribute__((aligned(32))) v;`. This is a difference from gcc on a GNU
   extension, not against the C standard. Reproduced with `ccomp` 3.17 and gcc 11.4; `lcc` agrees with `ccomp` (64).

3. **`aligned` without an argument is ignored without a warning.** Smallest program:

   ```c
   struct c { int a; } __attribute__((aligned));
   int main(void) { return sizeof(struct c); }
   ```

   gcc returns 16 (the largest alignment of the target), `ccomp` 3.17 returns 4: `Cutil.alignas_attribute` reads
   only `aligned` with one integer argument. Again a GNU extension. Reproduced with `ccomp` 3.17 and gcc 11.4;
   `lcc` returns 4 as well. The source semantics refuses a bare `aligned` (torture program 990326-1).

Not defects, but worth knowing: under `ccomp`'s preprocessing glibc's `cdefs.h` erases `__attribute__` in the
system headers, so the declarations that reach the compiler differ from those gcc sees.

## What was tried and did not work, and what is open

- The exit status at the level of the machine: `Answers.until` stops at the entry of `exit`; the events before it
  and the register are not in the statement (see above).
- Relative completeness (goal 4): the note of the first agent lists no fragment without one. Each of the three
  fragments has its `validate_iff` (acceptance is equivalent to the typing relation), the one with objects also
  `validateTemps_iff`, and the preprocessor `translates_iff`. What was added to the source semantics since is
  under the same statements, since the relation is stated over the same definitions. There is no completeness
  statement for the checks after the validator (transformations, conversion, image): they are tested, not proved
  complete.
- The preprocessor reads `#define f(a, rest...)` since 918c01b (`named`, `LCC/Cparser/Preprocess/Directives.lean` 23):
  it is `#define f(a, ...)` with `__VA_ARGS__` for `rest`. `tests/preprocess/named.c` is validated against `gcc -E`
  in `tests/preprocess-checked.sh`. A call that leaves the variable arguments out (`f(1)`, which GNU C allows) is
  still refused. Still refused: `#pragma`, `#line` with macros, and conditions with an operand that gcc does not
  evaluate (`#if 0 && (0/0)`).
- The integration lane fixed the defect of `-fstruct-passing` on its branch (261788d). The compiler on this
  branch is unchanged, so `tests/ElabObjectResults.lean` here still records the wrong value 11 of `clash`;
  after the merge the expectation is that of the integration lane.
- `LCC/Driver/PreprocessEnv.lean`: `collect` was a `partial def`; it has a bound now (4411d50), as the
  integration lane asked.
- `tests/integration/TextStages.lean` stopped with an exception when the output of gcc was not UTF-8 (one torture
  file); it reports that now. `TextCorpus.lean` still stops there, which the scripts count as no result.
- `tests/preprocess-named.py` (new): 300 random macros with named variable arguments. gcc gives the same text
  for the named form and for `__VA_ARGS__` in all of them; the preprocessor accepts 88, all equal to gcc, and
  refuses 212 (85 of them are errors for gcc too).

## Checks run on 29 December

At the tip after the merge of `round3/machine` 6f2f63a (d53649b):

- `lake build LCC`: 3035 jobs, status 0. `tools/check-proof-boundary.sh --scan-only` passes (157 local modules).
- `lake env lean tests/integration/TextCorpus.lean`: status 0; 39 lines of `#print axioms`, each
  `[propext, Classical.choice, Quot.sound]`.
- `tests/integration/check-text.sh` with the tool compiled at this commit: 24 images (12 texts, PIE and no-PIE)
  are accepted and agree with their native runs; the image of another text is refused. Status 0.

Before that merge, which changed `Loader.lean` only (at 25ba38a or the commits just before it):

- `tests/ElabObjectProof.lean`, `tests/ElabObjectResults.lean`, `tests/integration/ObjectInput.lean`,
  `tests/integration/ObjectString.lean`, `tests/Preprocess.lean`, `tests/PreprocessMacros.lean`,
  `tests/PreprocessGcc.lean`: status 0. `tests/preprocess-checked.sh`: status 0.
- `tests/elab-objects.sh 100 11`: 73 of the 84 programs inside the fragment, 100 random units agree with gcc in
  each of the two modes.
- `tests/elab-csmith.sh 900 919` (Csmith with `--no-bitfields`): 19 equal to gcc, 1 does not end, status 0.
- `tests/preprocess-named.py 300 1`: 88 texts equal to gcc, 212 refused (85 of them by gcc too), none wrong.

Nothing is failing on `round3/elab`. Not run today: the long coverage of GCC torture with values (the numbers
under "Values of the accepted texts" are of 24 December), and machine's own tests.

## Next step

Merge `round3/c2c` once it builds with typed's updates, then `round3/elab-count` (9280778, which already has
typed ebdb9c4), and count the values again
(37 should get one where two calls count in one variable). For the exit status at the level of the machine, ask
lane machine for an `Exited` case in `Starts` (see `Answers.until`).

# From raw text to machine code, for every library

`LCC/Driver/Integration/ObjectText.lean`, namespace `LCC.Integration.Source`. Nothing in these checks
runs a program, and the behaviour of external functions is not an input.

- `translateText opts env name source candidate temps = some (c, q', q)`: all checks of the front end on
  the captured compiler run, then c2c's `compileStatic`. `candidate` is the output of the real
  preprocessor, which is validated against `source`. `q` is the expanded Asm that the compiler prints, and
  `q'` the same code with one import for each kind of call of a function with variable arguments.
- **`translateText_correct`**: let `L` be any library that is `Honest` (no claim about names that CompCert
  gives a meaning) and `Plain` (it does not look at declared parameter types). If the text returns `r` with
  the events `t` (`Returns (linked L.model temps) env name source (r, t)`), then `.Terminates t r` is the
  only behavior of `q'`.
- **`translateImage_correct`**: with machine's `checkImage` on the bytes of a linked file, the machine code
  makes the events `t` and returns `r` (`Answers`), for every caller with 8 MiB of stack, every load
  address, and all functions of other units that behave like `L`.
- `translateCode_correct`, `translateCodeImage_correct`: the same without a static bound on the stack, for
  example with recursion. The conclusion has a second case, that the code runs out of stack after a part
  of `t`.
- Premises: the source text returns (nothing is said about texts without a value or that run forever),
  the library is `Honest` and `Plain`, and for images the environment of machine's `Answers`. The definitions
  that must be read to trust the statement are `Preprocess`'s translation relation, the parser
  (`Parse.parse_string`), the source semantics below, and the machine model.
- **`translateRaw_correct`**, `translateCodeRaw_correct`: the same for units with copies of small structures, which
  the first four refuse. CompCert copies with loads and stores through a register. Its semantics has no value
  for the register if some bytes are undefined or not aligned. c2c's `Raw.semantics` takes the marked pairs of
  load and store, which `Static.marks` computes from the code, as one copy of bytes.
- **`translateImageRaw_correct`**, `translateCodeImageRaw_correct`: the same for images, with machine's `checkImageRaw`.
- **`translateImageWith_correct`**: machine's check cannot see without a run that an access such as `a[i]` stays in
  the frame. `translateImageWith L … fuel` runs the Asm once with the library `L`, and the theorem is about this `L`.
- `ObjectPipeline.lean` (`compileText_correct`) and `ObjectImage.lean` (`compileImage_correct`) are the
  earlier route, which runs source and target once for a given library. It also accepts images whose code
  needs a run (`checkImageWith`).

**With `malloc` and `free`** (`HeapText.lean`, `HeapImage.lean`, on top of c2c's `compileStaticHeap` and machine's `Answers`):

- `translateHeap_correct`, `translateHeapCode_correct`: from the text to the expanded Asm with and without a static bound
  on the stack. The source uses typed's `heap L.model`, in which `malloc` always gives a new block and `free` ends it. The Asm
  runs in c2c's `Heap.semantics`, where they are the functions of CompCert.
- `translateHeapImageStatic_correct`: to the image, for units that do not import `free`. Nothing runs. In the machine
  `malloc` is a function of the environment that may return a null pointer. From there on nothing is claimed.
- `translateHeapImage_correct`: also with `free`. CompCert's `free` accepts some addresses inside a block, a real one does not, and
  the correctness of the compiler does not exclude such a call in the Asm. So the conclusion has the case that the
  Asm reaches one (`AsmexpandProof.Heap.Misused`, `terminates_raw`).
- **`translateHeapImageWith_correct`**: one run for a library excludes this case, and the one that the stack is used up.

**With external functions that write memory** (`ObjectWriter.lean`):

- `LCC/Cparser/ObjectWriter.lean`: a `Writer` gives a function a result (a number, or a pointer at a distance from an argument),
  a list of pieces to store (given bytes, or a copy from an argument) and a line of output, after reading bytes through its pointer
  arguments. `Writer.natural`, `Writer.local` and `Writer.properties` are the laws that typed's semantics and CompCert ask for.
  `LCC/Cparser/ObjectString.lean` has 24 functions of `string.h`, `stdio.h` and `stdlib.h` in this form (`Strings.console`).
- `LCC/X86/AsmexpandProof/Write.lean`, `Writer.lean`, `Static/Writer.lean`: `Write.semantics (Open.change W)` is `Heap.semantics` with these
  functions. Such a call must have a result, and its writes must be possible, without permissions for the free part of the
  stack. `Open.change_sem`: the call is that of CompCert's semantics under `W.calls`. c2c's proof of the expansion covers it as a third machine.
- **`translateHeap_writer`**, `translateHeapCode_writer`: from the text to the expanded Asm for every `Writer` that leaves the builtin
  functions alone (`HonestModel`) and does not look at declared types (`Plain`). The check is the one for `malloc`.
- `translateAsm_correct`: to CompCert's Asm before the expansion, for any instance of `ExternalCalls` that agrees with a `Model`.
- **`translateWriterImage_correct`** (`WriterImage.lean`): from the text to the bytes of a linked file, for units that call such functions,
  `malloc` and `free`. On the machine they are code of the environment with a contract about argument words and bytes (machine's
  `Obeys (.writes W)`). One run of the Asm with `W` shows that pointers and the writes stay in the data of the program, that
  `free` gets the start of a block, and that the stack suffices. The conclusion has no other case. `translateWriterImage_strings` is the
  theorem for `Strings.console`, without premises about the functions.

**Headers.** The preprocessor model reads files, macros and conditions itself. `LCC/Driver/PreprocessEnv.lean` collects the
headers and predefined macros that the installed `gcc -E` uses, and the text must then translate to the candidate under
`Preprocess.validate`. So the headers of the system are an input of the theorem, not a stub.

**The preprocessor.** Tokens know their file and line (`Place`), so `__LINE__` and `__FILE__` have the values of gcc, also in arguments and
calls over several lines, and `#line` changes them. A file that is not UTF-8 is read as Latin-1, and characters outside of ASCII are
refused except in comments. `tests/preprocess-random.py` compares random macros, now with `__LINE__` and `#line`, with gcc (3000 sources, none wrong). Refused are also `args...` in the parameters of a macro, `#pragma`, and `#line` with macros. The theorems
(`translates_iff`: the relation holds exactly if the function gives the text for some budget, and `Translates.unique`) cover all of this.

Results with `tests/integration/TextStages.lean` (stage that refuses a file) and `TextCorpus.lean` (images, values), compiled with
`tests/lean-native.sh`, with the headers of the system. These are tests of the checks, not theorems:

| Raw texts | To the expanded Asm | Refused |
| --- | --- | --- |
| `tests/c` | 70 of 84 | see below |
| Csmith (preprocessed, without its header) | 259 of 259 | one more takes too long |
| c-testsuite | 197 of 220 | 11 are not CompCert C; 5 preprocessor, 2 typing, 2 transformations, 3 conversion |
| CompCert `test/c`, `main(void)` for `main(argc, argv)` | 24 of 24 | |
| CompCert `test/raytracer`, `test/compression` | 22 of 26 | `main` with parameters |
| SPASS (51 files, 69,000 lines), `main` added where there is none | 47 of 51 | `main` with parameters, a character outside of ASCII in a string, two scanners of flex (transformations) |
| GCC `c-torture/execute`, the 915 of 1702 files that `ccomp` compiles | 766 of 915 | see "Refusals by class" above |

- `tests/c`: 08 28 37 60 without a bound on the stack, 37 and 49 with `malloc`. The 14 refusals and those of GCC's programs are in
  "Refusals by class" above.
- Images of `lcc`, PIE and no-PIE: the table at the end of this note.
  *An earlier version of this note counted runs that got stuck at an unknown function (such as `cos`) as accepted. The theorem then holds,
  but has no case. The test now looks for a value of the text first.*
- Of the 24 programs of `test/c`: fib integr lists nbody nsievebits perlin qsort vmach without a run, binarytrees nsieve spectral up to `Misused`.
- With functions that write: `tests/elab/strings.c`, `tests/binary/strings.c` and `tests/binary/heap.c` (`memcpy`, `strcpy`, `sprintf`, `malloc`, `free`, …),
  from the raw text to PIE and no-PIE images, after one run. `tests/binary/declared.c` mentions `stderr`, whose address the image takes from the C library.
- `tests/integration/check-text.sh [FILE.c ...]` does this for 12 files: 24 images are accepted, and the value of the text is that of the native run.
- c-testsuite: all 183 that have a value under the model of the library have the output of gcc.
- The values of accepted texts were compared with gcc (evaluation of the source): no value differs. 57 has none (undefined: a
  floating value outside the range of `int`). 60 and 69 have none, because two
  calls in one expression change the same object. C leaves the order open, and the source semantics gives a value only
  if the order does not matter. 62 uses `%p`, which the model of printf does not have. 39 44-46 are too slow for the evaluator.
- `tests/integration/ObjectString.lean`: `tests/elab/strings.c` uses these functions. Its raw text is accepted, and the source semantics,
  a run of the expanded code in `Write.semantics` and gcc give the same text and result.

**A defect of the compiler, found by a refusal.** `FrontendHook.transformWithDebug` runs the pass for
`-fstruct-passing` with a new counter for identifiers, so that its fresh variables get the stamps 1, 2, …
again. OCaml's counter goes on. A fresh `_res` can then have the name and the stamp of a global variable
`_res`, and the program returns a wrong value: `tests/ElabObjectResults.lean` (`clash`) has a unit that
returns 1 with gcc and ccomp, and 11 with lcc. If only the stamps are equal, the code is right, but the
check of the transformations refuses it (78 with the small headers of the tests). The compiler is not
changed here. The integration lane repaired it on its branch (261788d: one counter handed from `Unblock` to the
later passes); the test stays.

# Units with objects in memory

Namespace `LCC.Cparser.ElabProof.Objects`. Modules `LCC/Cparser/ElabObject*.lean`.

## Scope

A unit is a list of declarations and function definitions, as they come out of the preprocessor with
the system headers. Types: integers, `float`, `double`, enumerations, pointers, arrays, structures and
unions (nested, anonymous members, bit-fields, declared before their definition), function pointers, `void`, `const`,
`restrict`. Storage: global, static, `extern`, `register`, `auto`, `static inline`. An object can be declared several times
(`int x; int x = 3;`), and tentative definitions are joined. Arrays without a size (also as last member of a structure) and functions without a
prototype can be declared. Objects, members, types and structures can have alignments (`_Alignas`, `aligned`). `may_alias` and the usual
hints for functions (`noinline`, `pure`, `unused`, …) are read. `__func__` is there. Local objects can be `volatile`. Objects can have initializers with nested braces, designators, brace elision, strings,
addresses and missing elements. Blocks can declare types, tags, functions and static objects. Constant
expressions have casts, `sizeof`, `_Alignof`, `offsetof`, `?:`, floating constants and character constants of all
prefixes and up to four characters. `_Generic` is read if the types of CompCert C decide it. Old-style definitions are read
as prototypes that take the promoted arguments. Static assertions are checked. All operators on these
types are covered, also calls through pointers. Statements are those of the integer fragment.

Calls of external functions, also with variable arguments, have the value and the events that a `Model`
gives them (`behave X n src temps`). The builtin functions with a meaning in CompCert's tables are known.
With the option `temps` functions can return structures, whose members can be selected (`f().x`), and there are compound literals.

Since 24 December also: `inline` functions with external linkage, arrays of size zero, hints after `*` and on
parameters, and `aligned` after the closing brace of a structure (see the first section).

Not covered: volatile objects with static storage, `long double`, packed structures, wide strings,
block copies as builtin functions, and static compound literals. Definitions of functions with
variable arguments, calls without a prototype and `main` with parameters have no behaviour in CompCert C. A
local structure with bit-fields has none either before its bytes are written as a whole: CompCert C reads the
carrier before it stores into a field. A declaration in a header with such a type is read, but
its name cannot be used.

`Elab` drops static functions, static objects and structures that nothing uses, and so does
`Table.prune`. It keeps a structure that only the expression of an enumeration constant mentions. Such
a unit is rejected.

## Semantics (a definition, and proofs about it)

- `ElabObjectTypes`: meaning of specifiers and declarators, scopes, constant expressions and the type
  of every expression, written from the standard and not from `Elab`.
- `ElabObjectPlan`: initializers as assignments to the parts of an object.
- `ElabObjectSemantics`, `ElabObjectRun`: names are resolved to objects by the place of their
  declaration. The memory is CompCert's `Mem`. Rules for operators on evaluated operands and the log
  of accesses are typed's `CSemantics.Objects`, which use `Cop`. Null pointer constants, initializers,
  lifetimes and activations are defined on Cabs. An indeterminate byte, an access outside an object or
  after its lifetime, a write to a constant object and two unsequenced conflicting accesses have no value.
- With `temps`, a call with a structure result and a compound literal make a new object (`Temp.mark`). It
  lives until the end of the loop iteration, the controlling expression or the part of the function
  between two jumps. For a literal in a controlling expression and one used after a jump, that is
  earlier than in C, so such a use has no value.
- `ElabObjectUnit.behave X n src temps`: static objects and string literals are placed in the order of
  the text, their initial bytes are computed, then `main` runs. The result is the exit value with the events.
- `ElabObjectMonotone`, `ElabObjectProof`: a value stays with a larger budget, and `Behaves.unique`.

The value of an operator is thus shared by both sides, and a mistake there would not show in the
comparison. The shared part is CompCert's definitions plus about 150 lines in `ObjectSemantics.lean`.

## Validation (a checked translation validation, with a proof about the checker)

- `ElabObjectCheck.validate src p` and `validateTemps src p` compare the unit with the typed program of the
  real `Elab`: tags, layout of all structures, names, types of all expressions and conversions,
  initializers, static objects, literals and functions. `numbered src p` pairs the atoms of tags.
- `ElabObjectProof.validate_behave`: if `validate` accepts, then `behave X n src = runLinked X n p` for
  every model `X` and budget `n`. The memories, logs and undefined cases correspond too.
  `validateTemps_behave`, `validateTemps_behaves_iff`: the same with `temps` and typed's `Temp.runLinked`.
  `ObjectMode.lean` has the two typed semantics as one, so that there is one proof.
- `ElabObjectComplete.validate_iff`, `validateTemps_iff`: acceptance is equivalent to the typing relation.

As for the other fragments, nothing is claimed when the checker rejects or `Elab` fails.

`LCC/Driver/Integration/ObjectLanguage.lean` makes them instances of `Language` (see the section on the
driver below): `linked X temps`, and `objects` for the exit value alone.

## Tests

- `tests/ElabObjectProof.lean`: 25 unchanged corpus files and 23 files of `tests/elab` with their gcc
  results at six budgets and a relocated copy, six more files that are checked without a value, 28 small
  programs (values compared with gcc), 20 programs without a value (3 of them because of bit-fields),
  44 invalid or unsupported units, 62 altered programs in both directions, 10 changes made in the typed tree. 28 was
  run once on both sides: 92, as with gcc, in about ten minutes each, so it is not part of the test.
- `tests/ElabObjectResults.lean`: 37 units with structures as results or compound literals, with their
  gcc values and texts at six budgets, 7 undefined ones, 10 altered ones, and the defect above.
- `tests/elab-objects.sh`: every program of `tests/c`, preprocessed with the system headers and the flags of
  the compiler. `validateTemps` accepts 73 and refuses 22 51 61 63 65 66 68 75 76 80 82. The script then makes
  random units with `tests/elab-random.py` (types, initializers, assignments through members and pointers,
  and with `temps` structures as values) and compares the values of both semantics with gcc. More than
  4500 plain units and 3400 with `temps` were run. They found one mistake in the source semantics, a
  designator that selects a character of a string.
- `tests/elab-csmith.sh FIRST LAST`: programs of Csmith, whose printed text must be that of gcc's code. 340 seeds,
  no unit refused and no text different. Without bit-fields, 2 of about 230 programs that end have no value: they
  assign the result of an assignment of structures, `*p = (x = x)`.
  With them 25 of 80 have none, because of the rule for fresh structures.
- Suites that are not in this repository: `validateTemps` accepts 98 of the 132 files of CompCert (`test/c`, all of it,
  and `test/regression`) and 202 of the 220 programs of c-testsuite. 187 of these have the expected output, none
  another one, and the rest no value (functions that the model of the library does not have, or undefined
  behaviour).
- `tests/integration/ObjectInput.lean`: 12 files as marked transcripts through `read`, two rejections.
- `tests/integration/ObjectWide.lean`, `ObjectImage.lean` with `check-image.sh`: the earlier route.

# Integer units

Namespace `LCC.Cparser.ElabProof.Scalars`. Modules `LCC/Cparser/ElabScalar*.lean`.

## Scope

A unit is a list of function definitions and prototypes over all integer types (`_Bool`, `char` to
`long long`, signed and unsigned). Functions can call each other, also before their definition if a
prototype is in scope. One definition is `int main(void)`, at any place in the unit.

Expressions: integer and simple character constants with suffixes, variables, all unary and binary
operators except `&`, `*` and `sizeof`, casts, `&&`, `||`, `?:`, comma, assignments, compound
assignments, `++` and `--` inside expressions, and calls. Statements: all of C, with declarations of
integer variables in blocks and `for`, `goto` in every direction, and `switch` with labels at any
depth. Not covered: globals, storage classes (except `extern` on prototypes, whose definitions the
typed side then rejects), qualifiers, `void` functions, enums, typedefs, pointers, arrays, structures
and floating point.

## Semantics (a definition, and proofs about it)

- `ElabScalarTypes`: types of constants and operators, conversions and promotions, written from the
  standard and not from `Elab`. Operators on values are CompCert's `Cop`.
- `ElabScalarSemantics`: names and objects are separate. Each declaration in the text of a function
  has its own object, numbered by its place. A block makes its objects indeterminate at entry and at
  exit, but a jump to a label of the same block keeps them. `resume` runs a statement from a label
  inside it. The budget bounds loop tests, jumps and the depth of calls.
- Order of evaluation: an expression has a value only if no two unsequenced operands conflict
  (`apart`). The test is on the syntax, so a conflict in an operand that would be skipped also
  counts. For accepted expressions the order does not matter, which lane c2c proves for `Csem`.
- `ElabScalarMonotone`: a value stays with a larger budget (`evalProgram_mono`), so
  `Returns src v := ∃ n, evalProgram n src = some v` gives at most one value (`Returns.unique`).
- `sourceUnit` also checks rules of C that the evaluator does not need: distinct names and labels,
  existing goto targets, places of `break`, `continue`, `case`, equal types of repeated declarations.
  It does not detect two equal `case` constants in one switch. The first one is taken.

## Validation (a checked translation validation, with a proof about the checker)

- `ElabScalarCheck.validate src p` compares the Cabs unit with the typed program of the real `Elab`.
  All types and conversions are recomputed. Unreferenced prototypes, which `Elab` drops, may be missing.
- `ElabScalarProof.validate_sound`: if it accepts, then `TypedProgram src p` holds and
  `evalProgram n src = Scalars.runProgram n p` for every `n`, so undefined behaviour and exhaustion
  correspond as well. `validate_returns_iff` is the same for `Returns`.
- `ElabScalarComplete.validate_iff`: acceptance is equivalent to the typing relation.

As for the first fragment, nothing is claimed when `validate` rejects or `Elab` fails.

## Driver side

`LCC/Driver/Integration/SourceLanguage.lean` and `SourceInput.lean`, namespace `LCC.Integration.Source`.
They are generic in a `Language` (two evaluators and a sound checker), of which `scalars` is an instance.
`Returns L env name source r` is the meaning of raw source text, computed by `observe` (`observe_iff`,
`Returns.unique`). `read` checks the canonical tree and the tree of the captured compiler run against the
same typed program. `Input.typed` and `Input.typed_iff` give the premises of the later stages.

## Tests

- `tests/ElabScalarProof.lean`: the 12 unchanged files and 10 small programs through the real elaborator,
  with typed's `shape`, agreement at eight budgets, and a relocated copy. All values are those of gcc.
  13 undefined programs without a value, 16 invalid units, 20 altered programs checked in both
  directions, 10 changes made in the typed tree.
- `tests/ElabScalarMonotone.lean`: axiom reports and exact budgets of small programs.
- `tests/integration/SourceInput.lean`: the 12 files as marked transcripts through `read` with the real
  compiler front end, six rejections.

Every axiom report shows `propext`, `Classical.choice` and `Quot.sound` only.

# Int functions with calls

Namespace `LCC.Cparser.ElabProof.Functions`. Modules `LCC/Cparser/ElabFun*.lean`.
Nothing in the round 2 checkers or theorems changes.

## Scope of the fragment

A unit is a list of definitions `int f(int x, ...) { ... }` or `int f(void) { ... }` followed by
`int main(void)` as the last definition. There are no storage classes, `inline`, attributes,
prototypes, old-style parameters, variable arguments or globals. Function names are distinct,
none is `main`, and parameter names are distinct (`sourceUnit`).

Statements are those of round 2 plus `switch` anywhere: blocks, `if`, the three loops, `break`,
`continue`, `return e`, expression statements and `int` declarations. The body of a `switch` has
the round 2 form: labels, blocks, expression statements, `break` and `return`, with no loops,
`if`, declarations or `continue` inside it. Expressions are the round 2 int expressions plus
direct calls of an earlier function or the enclosing one. Assignments are statements only.

## Semantics (a definition, and proofs about it)

- `ElabFunExec`: inductive rules on the original Cabs tree (`Eval`, `Invoke`, `Exec`, ...,
  `Terminates`), without a budget. A callee starts from its parameters only, runs in the scope of
  its own definition, and must return a value. A local variable hides a function of its name.
- `ElabFunSemantics`: the evaluator `evalProgram`. The budget has the same discipline as `typed`'s
  `CSemantics.Calls.runProgram`: calls are fixed within an activation, and each call lowers it by one.
- `ElabFunMonotone`, `ElabFunGroups`, `ElabFunAdequacy`: `evalProgram_mono`,
  `terminates_iff : Terminates src v ↔ ∃ n, evalProgram n src = some v`, `exec_iff`, `invoke_iff`,
  `Terminates.unique`.
- `ElabFunConservative`: for a unit with main alone, a value here is the round 2 value at the same
  budget (`evalProgram_main`). The converse is not claimed. The round 2 evaluator ignores an
  assignment to an undeclared name, and here it has no value. Both checkers reject such programs.

Order of evaluation: the rules fix none. The evaluator goes from left to right, which is no
restriction because no expression changes a variable. The proof for the nondeterministic `Csem`
belongs to lane c2c.

## Validation (a checked translation validation, with a proof about the checker)

- `ElabFunCheck.validate src p` compares Cabs with the typed program of the real `Elab`:
  names against stamps, literals, operators, conversions, scopes, parameters, callee, arity, all
  functions and all branches, called or not.
- `ElabFunProof.validate_sound`: if it accepts, `TypedProgram src p` holds and
  `evalProgram n src = Calls.runProgram n p` for every `n`, exhaustion and undefinedness included.
  `validate_terminates_iff` and `validate_eventually_iff` give both directions for `Terminates`.
  `validate_transport` relates two source trees that differ in locations.
- `ElabFunComplete.validate_iff`: acceptance is equivalent to the typing relation.
  `checkedElab_iff` and `checkedElab_terminates_iff` characterize the wrapper that runs the real
  elaborator and its diagnostics.

The theorems hold for checked results. There is no theorem that `Elab` succeeds on every
well-formed unit, and none about programs that `validate` rejects.

## Driver side

`LCC/Driver/Integration/UnitLanguage.lean` and `UnitInput.lean`, namespace `LCC.Integration.UnitSource`:

- `Returns env name source r` is the meaning of raw source text: a preprocessing derivation, a
  derivation of the full grammar and `Terminates` on the resulting tree. `observe` computes it,
  with `observe_iff` and `Returns.unique`. `Returns.compatible`: it agrees with the round 2
  `LoopSource.Returns` where both hold.
- `read` checks the canonical tree and the tree of the captured compiler run against the same
  typed program. `Input.typed` gives `Calls.runProgram fuel c.typed = some r`, and `Input.typed_iff`
  relates every value of the typed program to `Returns`. Later stages add their own checks.

## Undefined behaviour

Division by zero, `INT_MIN / -1`, bad shift counts, reads without a value, a body that ends without
a return, wrong argument counts and endless recursion have no value on either side. A discarded
call of a function that ends without a return is defined in C. It also has no value here, so the
fragment rejects it. Signed overflow wraps, as in CompCert.

## Tests

`COMPCERT_ROOT` and the other variables are not needed for these. Each runs with
`lean-job lake env lean tests/<file>`.

- `tests/ElabFunSemantics.lean`: unchanged 01-05, 07, 08 give 42, 30, 83, 100, 83, 82, 85, which are
  the results of native runs.
- `tests/ElabFunAdequacy.lean`, `tests/ElabFunConservative.lean`: axiom reports.
- `tests/ElabFunProof.lean`: the same seven files through the real elaborator with agreement at ten
  budgets, and a relocated copy of each; six more programs (shadowing, activations, nested calls,
  switch) whose values were compared with gcc; ten undefined programs without a value; sixteen
  invalid units; thirteen altered programs (callee, swapped arguments, dead branch, uncalled
  function, missing return, ...), checked in both directions; ten changes made in the typed tree.
- `tests/integration/UnitInput.lean`: seven marked transcripts accepted through `read` with the
  real compiler front end, six rejected (altered transcripts and sources).

Every axiom report shows `propext`, `Classical.choice` and `Quot.sound` only.

# Coverage of the 84 programs of `tests/c`

Counted by `tests/integration/text-coverage.sh` on 29 December, with the two test tools compiled from d6b3459
(`round3/machine` 3073c60 merged), 900 seconds and a budget of 1,000,000 for each file. The later merge of
`round3/machine` 6f2f63a changed one module of `LCC/`, `LCC/X86/Binary/Calls/Loader.lean` (statements, no
checker), so the counts are those of the tip. The six files whose
evaluation takes longer were run a second time with the present script, which does the checks without a run
first, and the fifteen that need a run with the tool of 25ba38a and later, which tries the check with a second
run first. The script runs the
checks that are the premises of the theorems, on the raw text with the headers of the system and on the PIE
and the no-PIE image that `lcc` links. It is a count of accepted premises, not a proof, and it says nothing
about files it does not list in a row.

| Reach | Case | Files | Which |
| --- | --- | --- | --- |
| To the bytes of both images | every run | 36 | 01 02 03 04 05 06 07 11 13 14 15 16 17 18 20 21 23 24 25 26 29 32 33 34 35 40 42 43 48 52 56 59 73 74 83 84 |
| To the bytes of both images | after one run | 15 | 09 10 12 27 30 31 36 53 55 70 71 77 78 79 81 |
| To the bytes of both images | every run (the value of the text was not seen within the time) | 4 | 38 39 41 47 |
| To the bytes of both images | every run, or the stack overflows | 2 | 08 28 |
| To the expanded Asm only | the evaluation of the text takes too long | 3 | 44 45 46 |
| To the expanded Asm only | the image is refused | 1 | 49 |
| The checks pass, but no theorem has a case | the text has no value under the model of the library | 9 | 19 37 50 54 57 60 62 69 72 |
| Refused | typing [check main] | 2 | 68 82 |
| Refused | typing [source fun sum tests/c/22_varargs.c:2] | 1 | 22 |
| Refused | typing [source fun vformat tests/c/51_miniprintf.c:36] | 1 | 51 |
| Refused | transformations | 1 | 58 |
| Refused | typing [source decl ticks tests/c/61_storage.c:17] | 1 | 61 |
| Refused | typing [source decl vcounter tests/c/63_bool_inline.c:26] | 1 | 63 |
| Refused | conversion | 1 | 64 |
| Refused | typing [source fun count_args_impl tests/c/65_macros.c:70] | 1 | 65 |
| Refused | driver | 1 | 66 |
| Refused | code of main | 1 | 67 |
| Refused | typing [source fun check_promotions tests/c/75_varargs_promotions.c:7] | 1 | 75 |
| Refused | typing [source fun sum_pairs tests/c/76_varargs_register_spill.c:5] | 1 | 76 |
| Refused | typing [source decl trace tests/c/80_volatile_accesses.c:10] | 1 | 80 |

84 files.

How the rows relate to the theorems:

- **every run**: the premises of `translateImageRaw_starts` hold for both images: nothing runs in the check, the
  imports can be served, and the text has a value under the model of the library. This is the strongest
  theorem. (None of these units calls `malloc`; for one that does it would be `translateHeapImageStatic_starts`.)
- **every run, or the stack overflows**: units without a static bound on the stack (recursion). The theorem is
  `translateCodeImageRaw_correct`, whose conclusion has the case that the expanded Asm needs more than
  `stackDepth`. It speaks about a `Caller` and all libraries that obey the contract, not about `Starts`.
- **after one run**: the premises of `translateHeapImageWith_starts` hold for all fifteen: the check ran the
  expanded Asm with the model of the library, because an access through a pointer could not be bounded without
  it, and a second time to see that it never runs out of stack. None of them calls `malloc` or a function that
  writes. A file that only `translateImageWith` accepts would be listed as "after one run, or the stack
  overflows" (`translateImageWith_starts`); there is none.
- **(the value of the text was not seen within the time)**: the image is accepted as in the row, but the
  evaluator of the source semantics did not finish in 900 seconds, so it is not known from this run that the
  theorem has a case. In the run of 24 December, with 2400 seconds, 38 had a value after 35 minutes.
- **To the expanded Asm only**: the text is accepted up to the expanded Asm (`translateRaw_correct` and the
  theorems next to it). 44 45 46 need a run for the image, and the evaluation of the text, which the tool does
  before that run, did not finish. For 49 the check of machine refuses the image also after a run (accesses to
  blocks of `malloc`).
- **The checks pass, but no theorem has a case**: the text has no value under the source semantics with the
  model of the library, so every theorem holds without saying anything. 19: bit-fields of a local structure
  that was not written as a whole (see Scope). 37: two calls in one expression count in one variable; lane
  typed's updates give this a value, see "Counting statements". 50: `qsort` calls back. 54: stores into
  bit-fields of storage that is not initialized. 57: a floating value outside the range of `int`. 60 and 69:
  two calls in one expression write the same object (69 has two behaviours in CompCert C). 62: `%p`. 72:
  arithmetic on an address converted to an integer. Lane machine read the same off `ccomp -interp` for 19, 54,
  57 and 72 (undefined behaviour in CompCert C; its board entry of 29 December 01:55, not a theorem), and 62
  runs in the interpreter.
- **Refused**: see "Refusals by class" in the first section; the text in brackets is the declaration at which
  the source semantics stops.

