# Round 2 integration

## 2026-12-14 · Combined result

On the default x86-64 Linux profile, the checked command now accepts
**4 of 74** source, transcript, object and executable sets. The only
changes from the [original stage report](Round2-candidates.tsv) are
`03_if_while.c` and `04_for_break_continue.c`. No corpus input changed.

| First outcome | Original | Current |
| --- | ---: | ---: |
| Preprocessing needs an unavailable header | 43 | 43 |
| Unsupported top-level source shape | 22 | 22 |
| Unsupported typed statements | 7 | 5 |
| Source through loaded return | 2 | 4 |

The five remaining statement rejections include goto in 06, wider or
unsigned types in 16, 17 and 32, and expression effects in 34. These
are first stops. Clearing one does not imply later validation will
succeed. The header profile is empty. With explicit test headers,
the separate token and frontend regressions pass all 84 cases. The
production compiler's unrestricted theorem remains Csem through
pre-expansion x86-64 Asm. No optimizer changes were made.

### What an accepted loop establishes

* `LCC.Integration.LoopSource.Returns` uses a preprocessing derivation,
  full grammar tree and inductive execution of the original Cabs
  declaration groups. The checker validates both canonical and actual
  candidate syntax against the same typed program and lifetime model.
  Reentered block locals start fresh. All five real post-hoist trees
  preserve the derived result.
* `prepare_sound` covers direct C2C conversion, the actual compiler
  outcome, checked expansion, and readback of the rendered assembly.
  `Verified.behaviors` equates the finite source observation, transformed
  typed derivation, Csem, pre-expansion Asm, expanded Asm and projected
  byte behavior. The compiler's external-call interface remains explicit.
* `check_returns` proves a unique relative instruction-offset sequence
  and low 32-bit return value for every compatible caller. It supplies
  an aligned entry for every 64-bit return address. `Verified.completed`
  permits a different choice of each undefined flag at each body step.
  `Binary.LoopRefinement.visits` identifies corresponding instructions
  on repeated visits to the same offset.
* The command theorem relates an accepted transcript to the successful
  compile session's emission action. The checker validates supplied
  object and mapped ELF bytes independently of how they were produced.
  It never runs these files.

The entry model covers silent signed-int leaves, a checked 16-byte frame,
a register-only body, mapped code, a disjoint stack scratch area and an
incoming caller slot through RET. The default budget is 1,024. Rejection
on exhaustion supplies no evidence of divergence. General C, external
effects, arbitrary memory and calls, preprocessing against arbitrary
system headers, a general assembler and linker proof, process startup,
the loader, the OS and hardware remain open. This is an optional validator.

### Contributor checkpoints

All six branch tips are ancestors of `e4bbb26`. The final scoped
composition is `d9518f3`. `de469ca` adds CLI regressions and documentation.

| Work | Tip | Reached |
| --- | --- | --- |
| [Elaboration](Round2-elab.md) | `6f902ba` | Inductive Cabs loops and checked typed semantics with scope restoration |
| [Transformations](Round2-transforms.md) | `268210e` | Validation and equivalence of five actual post-hoist stages |
| [C2C](Round2-c2c.md) | `4080c32` | Direct successful conversion and behavior equivalence through expanded Asm |
| [Loaded code](Round2-binary.md) | `ba77fe3` | Projected execution, uniqueness and concrete flag choices |
| [Trace correspondence](Round2-expand.md) | `0c2e98e` | Dynamic visit and return agreement |
| [AArch64](Round2-aarch64.md) | `3353338` | Linear through unexpanded Asm for Linux and Apple, including semantic separate compilation |

AArch64 uses a common ABI and symbol policy for linking, with compatible
relocations and the external-call interface. Earlier passes, expansion,
assembly text, machine-code linking, execution and deployment in the
production driver remain open. The AArch64 result is independent of
the AMD64 source checker.

### Combined checks

The full `tools/check-post-parity.sh` run passed. It began at `c1c1a0d`. The five
additional scoped modules and the two integration changes landed
after its first proof batch. The production compiler and all test
fixtures were unchanged. The artifact and CLI phases used the
updated checker. We repeated the entire proof gate on `d9518f3`,
which has the final Lean sources. The scoped CLI was also run
separately. The earlier receipts below record the intermediate steps.

* The final `--proofs` run explicitly built 562 changed library modules,
  both entry points and executables in 2,784 jobs. It passed the original
  proof boundary, scanner self-test, 573 additional source scans, and all
  160 test and tool files. The changed-module and parser audit covered
  59,140 declarations, with 55 and 39 more in the executable groups.
  The all-module audit is [recorded below](#scoped-execution-and-whole-library-audit).
* All 84 assembly files, return statuses and stdout matched CompCert.
  The debug comparison passed all 84 cases. Pinned upstream and
  interpreter regressions passed 94 and 45 selected cases, respectively.
  The exporter passed 168 files and 12 Coq checks. The longer expansion
  test also accepted `08_recursion`. These tests measure regression
  coverage separately from formal source acceptance. Strict assembly
  readback passed 66 of 84 cases. Extra low-word layout metadata covered
  83 of 84. The omitted ISO inline function is still outside the checker.
* The structural checker accepted 19 of 74 artifacts. Its earlier machine
  checker projected five returns. The new loop-byte suite checked ten
  binaries and rejected 336 mutations. Both PIE and ET_EXEC independently
  matched complete Asm traces on 01–04. The driver tests passed 16
  instrumentation combinations, three forced failures and a GNU response
  link. The runtime checked 16 leaves, rejected 20 corruptions and
  passed 32 execution cases.
* Additional local probes assembled the five defined bodies in
  `tests/integration/LoopScoped.lean` as PIE and fixed-address binaries.
  All ten checked results agreed with native GCC. Altering the transcript
  from `return expr` to `return 0 + expr` was rejected each time. These
  are supplementary tests outside the 74-case series.
* IA32 and Win64 each passed five native functions on 4,096 vectors.
  ARM passed nine calls on each of 32 linked targets. Linux and Apple
  agreed on all 7,670 AArch64 constant encodings.
  The RISC-V tests passed 29,440 differential calls, four checked mains
  and eight rejections. PowerPC passed 768 QEMU runs and 714 Unicorn
  runs. Another 27 raw-source emulations covered nine configurations.
  QEMU used a temporary local extraction of Ubuntu's `qemu-user`
  package version `1:6.2+dfsg-2ubuntu6.32`. Its package index matched the
  signed release and the archive matched the recorded SHA-256. No global
  installation was needed.

### Reproduction

Run from the repository root. Configure `COMPCERT_ROOT`, `CCOMP`,
`RUNTIME` and `COMPCERT_CONFIG` to point at the reference checkout,
compiler, runtime directory and configuration. Put PCRE2-enabled ripgrep,
`qemu-ppc` and `qemu-ppc64` on PATH. Prefix each Lake or Lean invocation,
including scripts invoking them, with `../lean-job` on the shared host.
See the [prior reproduction notes](PostParity-integration.md#reproducing-the-combined-checks)
for the environment and the all-module inventory.

```sh
bash tools/check-post-parity.sh
bash tools/check-lcc-axioms.sh
bash tests/binary-corpus.sh --breakdown > .lake/original.tsv
cmp .lake/original.tsv docs/progress/Round2-candidates.tsv
bash tests/debug-corpus.sh
bash tests/upstream-regression.sh
bash tests/interpreter-regression.sh
bash tests/export-corpus.sh
bash tests/export-smoke.sh
lake env lean --run tests/AsmexpandPrograms.lean --recursion
```

The early entries below are chronological checkpoints. The scoped
composition above supersedes the earlier restriction on repeated locals.

## 2026-12-14 · Diagnosing the original source checker

The starting point is `48f3103`. The normal profile checks an untrusted
preprocessor transcript, object and linked image against a raw source file
with no supplied headers. The original `CandidateCorpus` run reproduced
31 matching transcripts and two accepted source-to-linked-image checks
on the 74 default-option inputs. The ten tests with explicit flags are
outside this count.

`LCC.Driver.Integration.CandidateAudit.inspect` replays the original checks
in order with a distinct rejection reason. `inspect_erase` proves that
discarding its diagnostic yields exactly `checkCandidate`, on arbitrary
inputs, options and budgets. `accepted_iff`, `rejected_iff` and
`inspect_sound` give acceptance, rejection and full semantic evidence
respectively. The original acceptance rule is unchanged. The explicit
module and root build completed 2,364 jobs. All nine guards in
`tests/integration/CandidateAudit.lean` passed and all four axiom reports
used only the standard three axioms.

Both structured-loop examples stop at typed statement validation. Later
checks independently pass on their driver translations for the typed
loop shape and run, expansion, strict assembly readback and ELF validation.
They fail the original constant-frame test. These separate successes do
not compose to a source execution theorem yet. Next complete the per-file
breakdown and connect the new loop proofs.

### Original candidate coverage

Run `bash tests/binary-corpus.sh --breakdown > candidates.tsv` after
building the compiler and proof modules, with `RUNTIME` set as for
`--source`. The script builds a fresh GCC transcript, LCC object and PIE
for each default-option test. The [saved table](Round2-candidates.tsv)
has one row per source, in shell glob order. The diagnostic and expansion
checks have budget 1,024. The extra host stack accommodates long register
lookup chains when probing programs rejected by the source checker.

| First outcome | Inputs |
| --- | ---: |
| Unavailable header during preprocessing | 43 |
| Unsupported top-level source shape | 22 |
| Unsupported typed statements | 7 |
| Accepted | 2 |

On the empty-header profile, replay of active directives found 39 first
missing `stdio.h`, three `stdarg.h` and one `stddef.h`. Each column after
`missing-header` is an independent test of the actual transcript. The old
typed, transformation and C2C validators each accept two. Both transformed
loop tests accept four. Expansion accepts 23, the original frame pattern
matches five, strict assembly readback accepts 58 and ELF validation
accepts 19. None of these counts includes the ten explicit-flag tests.

## 2026-12-14 · Source semantics

`LCC.Integration.LoopSource.Returns` relates raw source directly to
an integer using a preprocessing derivation, tokenization, a complete LR
grammar tree and a finite Cabs evaluation. It contains no fixed observation
budget. `Returns.unique`, `Returns.complete` and `observe_iff` show that a
successful return is unique and equivalent to executable observation with
sufficient preprocessing and evaluation budgets. Completeness here concerns
the source observer alone. The upper-level checks on transformed output,
expanded assembly and linked files have their own requirements.

The explicit module plus root and driver proofs built in 2,398 jobs. All
14 guards and six standard-only axiom queries in
`tests/integration/LoopLanguage.lean` passed. The tests include the four
unchanged programs as well as small budgets, malformed input, missing
headers, uninitialized reads, division by zero and a nonterminating loop.

## 2026-12-14 · Canonical source through expanded assembly

`LoopSource.read` checks the candidate's spellings against the source
preprocessing derivation and uses the actual driver on the unchanged
candidate. `Input.sharedTyping` covers both Cabs trees against one
typed program. `Input.typed` and `Input.parsed` transfer the canonical
observation through this shared typing. Input and result uniqueness
survive changed line markers. Only the result needs to agree across
different accepted transcripts and compiler options.

`LoopSource.prepare_sound` recovers each of the five real transformation
outputs and transfers termination to each. The bounded result is read
from the original Cabs tree. The transformed program need not terminate
within the same budget. An existential derived bound suffices for direct
C2C conversion, the actual traced compiler, checked expansion and strict
assembly readback. `Prepared.returns` characterizes every expanded
behavior by the raw source judgment. The file driver proof now factors
through `compileCFile_expanded` so the same rendering result applies to
both compiler routes.

The three loop integration modules and FileIO built explicitly. Root and
driver proofs completed 2,407 jobs. All 33 guards and 18 standard-only
axiom reports passed across LoopLanguage, LoopInput and LoopValidation.
The four original programs and a separate do/while loop all passed
through expansion. A hand-written test initially omitted the required
final newline. The positive and negative snippets now include it so
evaluation checks are reached. The next step connects the checked
listings to actual loaded byte traces and the optional command interface.

## 2026-12-14 · Source through loaded AMD64 returns

`LoopSource.check` adds independent execution of the loaded function
bytes to the existing object, ELF, expansion and printer checks. It
requires equality of every executed relative byte offset and the
integer observed in each run. The supplied files carry no expected
result. `LoopSource.check_returns` relates every projected machine return
to the unique source value and exact checked trace. It also constructs
a compatible aligned entry for each 64-bit caller address.
`Verified.completed` allows a fresh choice of undefined flags on every
body instruction. `Verified.behaviors` equates behavior sets across
source evaluation, transformed typed C, Csem, Asm, expanded Asm and
the projected byte model. `compatible` proves exact output equality
when both this route and the original candidate checker accept.

The actual compiler command theorem now includes this optional check.
It ties accepted artifacts and the rendered listing to the transcript
read by the successful compile action in the same session. It does not
assume the assembler or linker produced acceptable files. This remains
conditional on reading the same inputs and successful validation.

The explicit candidate module, command proof and root built in 2,421
jobs. Command axiom tests and all eight candidate queries reported only
standard axioms. `tests/integration/LoopCandidate.lean` passed with
actual default preprocessor transcripts, objects and PIEs. All 16
exhaustion, changed transcript and invalid file tests were rejected.

| Source | Checked instructions | Low 32 bits of RAX |
| --- | ---: | ---: |
| 01_return42.c | 6 | 42 |
| 02_arith.c | 6 | 30 |
| 03_if_while.c | 478 | 83 |
| 04_for_break_continue.c | 575 | 100 |

These are terminating signed-int main functions. Loop bodies with new
local declarations, general memory operations and calls remain outside
this composition. It covers a checked register-only instruction subset
with a 16-byte frame, mapped code, disjoint stack scratch space and a
valid caller return slot. The proof begins at function entry and ends
at RET. ELF loading, startup, OS services and hardware are out of scope.
Next expose the route through the checker command and rerun the entire
default profile and combined gate.

## 2026-12-14 · Optional source command

`CheckedSource.emit`, `verify` and `candidate` preserve existing successes
before trying structured loops. The `candidate_iff` theorem gives the
exact union of the two semantic checks, including equality of the chosen
output on overlap. `emit-passes` retains its original, narrower scope.
The `LoopSource.Returns` statement now uses the inductive Cabs judgment
`Terminates`, including original declaration groups. The earlier evaluator
characterization is a theorem through two-sided adequacy.

The explicit changed module and root build completed 2,429 jobs. All
six command guards and seven standard-only axiom queries passed. On
the 74 default-option triples, the CLI profile accepted 31 transcripts
and four source-to-image checks, preserving every original acceptance.
The original table remains a baseline of the unchanged old checker.

After building the compiler and library, run these from the project
directory with the runtime configured.

```sh
bash tests/binary-corpus.sh --source
bash tests/integration/check-loops.sh
```

The first command tests the entire default profile including actual
marked transcripts and original success preservation. The second tests
the CLI on both unchanged loops and another body. The canonical path
emits a listing, assembles and links it to a PIE, then verifies the
files. The transcript path uses driver preprocessing, compilation and
fixed-address linking. Both paths matched native GCC results on all
three inputs. Six rejections covered mismatched transcripts, objects
and images, the narrower direct mode and budget exhaustion. The checker
itself never executes supplied files.

The combined proof and regression gate now includes the command tests,
binary mutation and dynamic trace tests, plus both transformation
validator profiles. A full combined rerun is pending.

## 2026-12-14 · Repeated block-local declarations

After the initial proof gate passed its 156 test and tool files, the
last contributor delivered scoped-local adequacy. The current version
extends `LoopSource.read` with the scoped validator. It requires the
same lifetime model to validate both canonical and actual syntax trees.
The original fresh-stamp route remains. `Input.transport` proves
agreement at every observation budget, including exhaustion. All five
post-hoist intermediates agree above the explicit bound
`LoopProof.targetFuel`. Each returned value must originate at the raw
source and pass through a validated typed tree with well-defined reads.

All six peer tips are ancestors of `e4bbb26`. The added modules, changed
integration modules, entry proofs and root built in 2,436 jobs. The six
guards and six standard-only axiom queries in
`tests/integration/LoopScoped.lean` passed. Five additional examples
exercise repeated local initialization, nested shadowing, continue,
break and nested for loops. A sixth example reads an uninitialized local
on its second iteration. The hoisted evaluator can return the stale
integer, but both source semantics reject it and no listing is certified.
The scoped CLI, final proof audit and native reruns remain in progress.

### Scoped execution and whole-library audit

The CLI regression now includes shadowing an outer iterator within
each iteration, plus a stale read on the second iteration. It accepted
all four defined fixtures for both canonical PIE and marked ET_EXEC
routes. Both shadowing cases returned 15. The seven rejections include
the undefined program. Its object and executable were supplied only as
data, without native execution.

At `d9518f3` the explicit build of all 928 local modules passed in
2,438 jobs. The all-source boundary scan and
`bash tools/check-lcc-axioms.sh` passed. The complete dependency audit
includes generated and private declarations. Only `propext`,
`Classical.choice` and `Quot.sound` or subsets were present.

| Group | Modules | Declarations | Theorem declarations |
| --- | ---: | ---: | ---: |
| Library | 920 | 137,123 | 69,702 |
| Standalone | 3 | 189 | 22 |
| Compiler | 3 | 55 | 23 |
| Exporter | 2 | 39 | 7 |
| Total | 928 | 137,406 | 69,754 |

The independent [original 74-case table](Round2-candidates.tsv)
reproduced byte for byte from fresh builds. All 84 normal and 84 debug
cases, 94 selected upstream cases, 45 interpreter cases, 168 exports and
12 Coq typechecks passed. The complete combined run and updated test
inventory are still in progress.
