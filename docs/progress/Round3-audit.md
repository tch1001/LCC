# Round 3: audit of the headline statements

Lane `integration`, written on 2026-12-29 for the tree at the second merge
(`round3/integration` 83c84de: all lanes of 24 December, without lane typed's 45fd79e).

Each entry says in plain words what a theorem states, lists every hypothesis and typeclass
parameter with the instance that exists for it, shows one unchanged C file going through,
and says what the conclusion is worth if one reads the definitions it mentions. The
statements were read from the Lean sources and checked by elaboration; the lanes' notes
were treated as claims to test.

A verdict is one of: **holds as summarised**, **holds with caveats** (listed), **overstated**.

## How it was checked

| What | Where | Result |
| --- | --- | --- |
| Axioms of 29 theorems; closed forms of the x86-64 and AArch64 theorems; a proof that the ARM start state exists | `tests/Round3Audit.lean` (`lake env lean tests/Round3Audit.lean`) | elaborates; every theorem depends on `propext`, `Classical.choice`, `Quot.sound` only |
| One unchanged C file end to end for each target, and the cases in which an accepted program does something else | `tests/round3-audit.sh`, programs in `tests/audit/` | output quoted in the entries |
| Changed copies of accepted x86-64 images | `tests/audit-mutants.sh`, `tests/audit-mutants.py` | table in entry 2 |

"Closed form" means: the theorem again, with every premise discharged that the library can
discharge. What is left is what a user must still provide. If a closed form stops
elaborating, this audit is out of date.

## Verdicts

| # | Theorems | Verdict |
| --- | --- | --- |
| 1 | x86-64, raw text to expanded Asm: `Source.translateText_correct`, `translateRaw_correct`, `translateHeap_correct` | holds with caveats |
| 2 | x86-64, raw text to the bytes of a linked image: `Source.translateImage_correct`, `translateImageRaw_correct`, the `_performs` forms | see entry 2 |
| 3 | AArch64, CompCert C to Asm and expanded Asm: `AArch64.Compiler.transf_c_program_correct`, `AArch64.ExpandedCompiler.*` | see entry 3 |
| 4 | AArch64, raw text to a Linux process: `process_exact`, `process_linux`, `Source.compileExecutable_correct`, `translateExecutable_correct`, `translateAny_linux`, `translateHeapAny_linux` | see entry 4 |
| 5 | ARM, CompCert C to a Linux process: `ARM.ExpandedC.build_backward`, `ARM.Pipeline.executable_correct`, `hosted_correct` | see entry 5 |

## 1. x86-64: from the raw text to expanded Asm

`LCC.Integration.Source.translateText_correct` (`LCC/Driver/Integration/ObjectText.lean:37`),
`translateRaw_correct` (same file, line 113), `translateHeap_correct`
(`LCC/Driver/Integration/HeapText.lean:60`). The three differ in the units they take: the
second also takes units that copy small structures, the third units that call `malloc` and
`free`. Their shape is the same.

**Statement.** Let `source` be the text of a C file, `env` the headers and predefined macros,
and `candidate` what `gcc -E` printed for it. If

1. the function `translateText opts env name source candidate temps` returns `some (c, q', q)`,
2. the library `L` is `Honest` and `L.model` is `Plain`,
3. the text returns: `Returns (linked L.model temps) env name source (r, t)`,

then the expanded Asm program `q'` has exactly one behaviour, termination with the events `t`
and the result `r`, and `q` is the Asm that the production pipeline makes for the file: `q'`
is `q` with its imported functions declared.

There are no typeclass parameters.

**The hypotheses.**

| Hypothesis | What it is | Can it be met |
| --- | --- | --- |
| `translate… = some …` | a computation: the checked preprocessor accepts `candidate` as the translation of `source`, the parser parses it, LCC's second elaboration of the tree agrees with the production elaborator (`validate`), and the back end's checkers accept | yes, by running it: `tests/integration/TextCorpus.lean` |
| `Honest L` | `L` gives the builtin functions CompCert's meaning and gives none to `malloc` and `free` | proved for the library of the tests: `honest_console` (`ObjectWide.lean:215`), and `Honest.builtins` for any library extended by the builtins |
| `Plain L.model` | the meaning of a library function does not depend on the declared types of its parameters | proved: `plain_console` (`ObjectWide.lean:205`), `plain_console_builtins` (line 210) |
| `Returns …` | there are a preprocessed text, a parse tree and a budget `n` with which LCC's evaluator of parse trees gives `(r, t)` | yes, by running the evaluator: `observe` computes it, `observe_sound` (`SourceLanguage.lean:84`) |

`tests/Round3Audit.lean` has the closed form `LCC.Audit.X86.text`: with the library `console`
(`write`, `strlen`, `puts`, `putchar`, `printf` and the builtins) the premises left are two
computations, `translateRaw … = some …` and `observe … = some (r, t)`.

**A real program.** `tests/round3-audit.sh x86` runs the compiled `TextCorpus` on
`tests/c/13_globals_init.c`, `15_printf.c`, `05_switch.c` and `18_float.c` as they are in the
repository, under the headers of the installed system. All four are accepted without a run
of the text or of the code (the line `NAME accepted`), and the evaluator gives each a value.

**What the definitions are.**

- The source semantics is LCC's own. `Returns` (`SourceLanguage.lean:36`) is: the relation
  `Preprocess.Translates`, the grammar (`Parse.Accepts`, not the parser function), and
  `ElabProof.Objects.behave`, an evaluator that works on the parse tree and does not call the
  production elaborator. It is not CompCert's `Csem`, and nothing relates it to the C standard
  except tests. So the theorem says: the compiler agrees with this second, independent reading
  of the text. An error that both readings share is not excluded.
- Only texts that end are covered. `Returns` has a value only if `main` returns within some
  budget. For a text that loops, goes wrong, or uses a construct outside of the evaluator, the
  theorem has no case; the `_behaviors` forms (`TextBehaviors.lean`) say so in their header.
- The target semantics is CompCert's Asm after expansion (`AsmexpandProof.Open.semantics`,
  `Raw.semantics`, `Heap.semantics`), with memory in blocks. It is not machine code; entry 2
  is about bytes.
- `Honest` and `Plain` do not hide work: they are properties of the library that is passed
  in, and both are proved for the library that the tests use. They do exclude a library whose
  `printf` would look at the declared type of an argument.
- The conclusion is not empty if a definition were trivial: an evaluator that never returns
  would make premise 3 false, not the conclusion true, and the conclusion is an equivalence
  about all behaviours of `q'`, which has `Terminates t r` among them.

**Tried to break it.** At this level the function gets only the text and the transcript of
`gcc -E`; the Asm is computed, not given. A wrong transcript was not tried here. The
experiments with changed texts and changed images are in entry 2.

**Verdict: holds with caveats.**

1. "The C text" means LCC's evaluator of parse trees with LCC's preprocessor relation.
2. Only terminating texts; nothing about texts that loop or go wrong.
3. External functions are those of the library given (`console`), with the meaning that LCC's
   model gives them, not with that of an existing C library (entry 2 shows where they differ).
4. The end is expanded Asm, a semantics with abstract memory.
