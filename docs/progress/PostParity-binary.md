# Linux x86-64 binary validation

The [read-only command](#2026-12-14--read-only-command-and-evidence-selection)
uses `Binary.checkSource_sound` to relate a preprocessed input to validated
function and integer-data ranges in an AMD64 object and linked file.
Execution claims cover only two projected families. The gate is optional.
At the latest checkpoint, 19 of 74 default-flag tests/c programs passed the
PIE file check, including five with a projected execution result. Fourteen
positive regression programs pass both link modes. The chronological
receipts below describe the narrower scope of earlier checkpoints.

## 2026-12-14 — ELF symbol and load evidence

`LCC.X86.Binary.Elf` works on raw ByteArrays. The profile covers ordinary
little-endian ELF64 AMD64 ET_REL objects and unstripped ET_EXEC or ET_DYN
files. The profile uses natural offsets, fixed record sizes, bounded ordinary
header counts, an unambiguous static symbol table and exact NUL-terminated
UTF-8 symbol names. `Elf.lookup_sound` supplies the section index and symbol
slot witnesses, binding, visibility, address, size and containment in a
file-backed executable section. `Elf.SymbolAt.unique` proves uniqueness.
`Elf.SymbolAt.get` connects every extracted function byte to the underlying
ByteArray. `Elf.mapped_iff` characterizes the existence of an RX PT_LOAD
covering the same file bytes at the symbol's link-time virtual address.
Use `Elf.Header` as well as the symbol predicate for header validity.

Built the module explicitly and `lake build LCC` (1,890 jobs). Ran
`RUNTIME=/home/degen2/lcc/runtime bash tests/binary-check.sh` with LCC's
actual `-c`, `-pie` and `-no-pie` on `tests/c/01_return42.c`. The 23-byte
main body matched across both links. Bad endianness, truncated headers,
wrong binding, damaged names, name prefixes and a section offset displaced
relative to PT_LOAD failed as expected. Axioms of those four results are
subsets of `[propext, Quot.sound]`.

These witnesses describe file contents. No whole-ELF validity, loader behavior,
uniqueness of segment mapping, startup, dynamic linking, machine execution,
or correctness of as/ld is inferred. The checker is separate from the default
driver. Next, relate expanded Asm instructions to those byte ranges, checking
PC-relative relocations and resolved destinations.

## 2026-12-14 — program, instruction and relocation validation

`LCC.X86.Binary.Validate` exposes `validate name expanded obj exe` and
`validate_sound`. Both artifacts are arbitrary byte arrays. The successful
checker supplies these facts in `Valid`.

* Every internal Asm definition has distinct, non-overlapping file ranges
  and a distinct linked virtual range with matching local/global binding,
  symbol name and mapped code. A public internal main is required.
* `Body` supplies an inductive `Stream` derivation consuming *all* bytes of
  both function symbols. Its label environment equals the marker offsets
  computed by that derivation. `Encoded` requires signed decoding from the
  actual linked bytes to reach each local branch or direct transfer target.
  The integer encoding grammar covers REX, ModRM, SIB, displacements, LEA,
  integer moves, stack operations, comparisons, selected arithmetic, shifts
  and CMOV, short or near local jumps, direct calls and tail jumps, plain
  returns and zero-width CFI adjustment and label markers. It is a partial
  specification of encodings, independent of the assembly text.
* `Elf.Relocations` characterizes every overlapping object RELA row in both
  directions. The entire code section must use only PC32 or PLT32 with valid
  four-byte ranges, and an overlapping row must be exactly a supported
  PLT32 direct transfer at the instruction's disp32 field, naming the correct
  symbol index with addend -4. REL tables for that section are rejected.
  `signed_imm` proves two's-complement round-trip under signed range bounds.
  `pc_relative` proves invariance under a common address bias.

`LCC.X86.Binary.Pipeline.validateResult_sound` connects the gate to
`Pipeline.finish_csyntax`. `validateCompilation` specializes to the default
`Pipeline.compile_csyntax` using the traced backend and actual expansion.
The checker makes no assumption about the printer, assembler or linker.
Successful validation is required independently for every new artifact.
There is no change to default driver behavior.

Explicit builds of Reloc, Encoding, Code, Validate and Pipeline and the root
(1,895 jobs) passed. `RUNTIME=/home/degen2/lcc/runtime bash tests/binary-check.sh`
passed on real LCC -E, -c, -pie and -no-pie outputs. 01_return42, 02_arith,
03_if_while, 07_args and 08_recursion validated in both link modes and exited
42, 30, 83, 82 and 85 respectively. The two multi-function tests contained
one and five PLT32 relocations. Rejection tests cover changed opcodes, symbol
lengths, linked return bytes, addends, symbol indices, types, places and
linked call displacements. 13_globals_init rejected in both modes. The
kernel reports only propext and Quot.sound on validate_sound, Valid.main,
checkBody_sound, encode_sound, signed_imm and checkRelocations_sound.
validateCompilation additionally uses Classical.choice.

The C frontend retains declarations for unused helpers such as
`__compcert_va_int32`. These may lack ELF symbols, and are accepted only
as declarations. Resolved transfers always require an internal definition.
Data definitions, external calls, indirect jumps, jump tables, inline
assembly, floating point, GOT accesses and unlisted instructions fail closed.
Nor does this validate arbitrary bytes outside the checked symbol ranges,
debug or unwind metadata, all segment aliases, dynamic relocations, CRT,
runtime code, libc, the loader, OS or processor. The general result is
structural. Next, derive execution for the constant-return leaf subset from
the checked bytes using explicit entry and memory conditions.

## 2026-12-14 — execution of the LCC constant-return frame

The new modules `Leaf`, `Machine`, `Run` and `Constant` move beyond byte
correspondence for a single useful family. All results are parametric in the
32-bit constant. `constantMain_exact` inverts the encoding relation. The
accepted function has exactly 23 bytes in both files and no overlapping
Rela rows. The separate executable `Machine.step` decodes bytes afresh
from flat memory. It projects RIP, RSP, RAX and memory, including the
eight-byte stack write, zero-extending MOVL and reading the return address
from the stack. The supported instructions do not depend on flags.

`Machine.validated_return` uses checker success and the usual global
environment lookup and code-shape premises. It proves a six-step return for
every memory satisfying `Machine.Entry`. This requires the actual function
bytes at the stated load bias, a valid eight-byte return slot, address
bounds, and a stack slot disjoint from code. The final state has the supplied
return address, RSP advanced by eight, the zero-extended result and exactly
the specified scratch write. `Machine.image_entry` constructs such a memory
from the linked file and return address under the layout bounds.

`compileConstant_sound` connects the successful optional `compileConstant`
gate on Csyntax and arbitrary actual files to the same program rendered by
the real backend, `Valid`, and an executable projected return on that
file-backed memory. The result value is computed by the gate. No premise
identifies an expected exit code or assumes the linker is correct.

Explicit module builds and the root (1,899 jobs) passed. The full
`tests/binary-check.sh` passed again in PIE and non-PIE modes. The new
negative constant fixture returned register value 4171510507 (process
status 235), alongside 42 and 30. Both files independently changing the
same immediate failed validation. The runtime comparison checks return
address, RSP, RAX, scratch bytes and preservation of the caller slot.
`#print axioms` gave [propext, Quot.sound] on `Machine.validated_return`
and `Machine.image_entry` and the standard three on `compileConstant_sound`.

There is no hardware equivalence proof, process loader, permission or fault
model, event semantics or execution theorem for the rest of the integer
grammar. The C semantics, driver IO, startup, runtime and expansion
equivalence are outside this result. Next, prove general call-site lookup
from arbitrary source positions to mapped file bytes, then extend concrete
execution to inter-function control flow.

## 2026-12-14 — call sites, relocated execution and return

`Site` projects individual checked instructions to actual file slices
indexed by the Asm code preceding them. `Stream.cut` retains independent
derivations for the prefix and suffix. `Valid.call` applies to any
`Pcall_s` in an accepted function, including recursive calls. It yields a
checked callee and call-site evidence. `CallSite.relocated` identifies
the actual ELF Rela row and proves the signed disp32 equals S - 4 - P
under every common load bias, for direct PLT32 resolution.

`CallSite.step` decodes the linked E8 instruction in memory and proves
the new PC, RSP and return-address write. `CallSite.roundtrip` executes the
call and a constant-return callee, ending at the exact continuation. These
results use the caller bytes at the load bias, address bounds, and, for the
round trip, the callee bytes and stack/code separation. They do not require
the caller itself to have any particular body.

`validated_caller` combines two checked program definitions, the actual
relocation, a 32-bit LEA and both returns into a 13-instruction projected
execution. It is parametric in the callee's constant n and returns I32.add n 1.
The shape is a standard eight-byte scratch frame around a direct call,
LEA 1(%eax), frame restoration and RET. The projected semantics preserve
all three writes in the final memory. `Machine.CallerEntry` requires the
loaded bytes of both symbols, caller return slot, address bounds and a
disjoint 24-byte scratch area. No semantics of unrelated ELF contents,
system startup, libraries or machine faults are implied.

Explicit builds of Site, Machine, Run, Call, Caller, Constant and the LCC root
(1,902 jobs) passed. `tests/binary-check.sh` passed on seven programs × two
link modes plus two rejected global-data cases. The additional
`tests/binary/caller.c` matched the theorem's actual expanded shape. The
independent interpreter and native link both returned 43. Changed relocation
fields or target bytes were rejected. Axioms on Valid.call, CallSite.relocated,
CallSite.step, CallSite.roundtrip and validated_caller are exactly
[propext, Quot.sound]. Next, connect an opt-in command to the gate for user
artifacts and retain explicit scope limits for unsupported programs.

## 2026-12-14 — read-only command and evidence selection

`tools/CheckBinary.lean` reads a default-options preprocessed unit, an
unstripped object and an unstripped executable for that compilation unit.
It does not invoke the artifacts. From the repository root, set RUNTIME to
the matching CompCert runtime directory and run

```sh
lake build lcc LCC.X86.Binary.Check
LCC=.lake/build/bin/lcc
"$LCC" -stdlib "$RUNTIME" -E tests/binary/caller.c > .lake/caller.i
"$LCC" -stdlib "$RUNTIME" -c .lake/caller.i -o .lake/caller.o
"$LCC" -stdlib "$RUNTIME" -pie .lake/caller.o -o .lake/caller
lake env lean --run tools/CheckBinary.lean --require-execution \
  .lake/caller.i .lake/caller.o .lake/caller
```

Without `--require-execution`, successful structural validation also exits
zero with an explicit scope message. A check failure exits 1. Bad arguments
and file IO errors exit 2. The normal compiler remains unchanged.

`LCC.X86.Binary.Check` proves `checkSource_sound` about the pure path from
the supplied preprocessed string and files through `Driver.FrontendHook.run`,
backend trace with reserved registers, expansion and rendering, to Valid and
a scope-specific Evidence witness. This includes the projected return value
on the two supported execution shapes. It does not establish preprocessing
or frontend semantic preservation, prove the read operations in IO or claim
the system has run the checked program. Artifact validation does not make
untrusted executables safe to run.

Explicit Check build, root build (1,903 jobs), and full binary regressions
passed. The command accepted both execution families in strict mode and
recursion in structural mode, rejecting recursion in strict mode and a
preprocessed unit paired with the wrong object and executable.
`checkSource_sound` uses [propext, Classical.choice, Quot.sound].
Next, relate arbitrary local branch targets in the byte stream to
`Asm.label_pos` and the x86 condition bits.

## 2026-12-14 — local branch semantics

`Stream.label` recovers an Asm prefix and its byte length from the
accepted marker environment. The no-duplicate-label property ensures
`Asm.label_pos` selects the same marker. `Body.jump` and `Valid.jump`
supply the source instruction witness, both file ranges, and a local
destination for any validated Pjcc or Pjmp_l. `Machine.jumpPC` reads
the actual opcode, optional 0F escape and signed short or near displacement.
`Machine.eval_condition` proves the low-nibble truth tables against
`Asm.eval_testcond` for all twelve Asm tests under correspondence of the
five concrete flag bits with the CR registers. `JumpSite.next` proves
the decoded mathematical successor, including fall-through for an untaken
branch, before address canonicality checks.

Label and Jump and the LCC root (1,905 jobs) built. `#print axioms` gave
[propext, Quot.sound] on Valid.jump and Machine.eval_condition. The full
`tests/binary-check.sh` regression passed. It now cross-checks every local
jump at all 32 flag combinations and rejects identical displacement changes
in both files. The added `near.c` exercises a six-byte forward JLE with
26 object relocations. The earlier loop includes short branches and a
back edge. Eight supported fixtures × two links passed, the global-data
case rejected in both modes, and all command-line tests passed. The
documented .i → .o → -pie strict command also returned the expected 43.

This is an individual branch proof, not a proof that earlier arithmetic
instructions produce valid flags or that the whole loop terminates.
Next, extend beyond direct PLT32 transfers to section-local assembler-
resolved tail jumps and widen the corpus.

## 2026-12-14 — resolved tail jumps and two-symbol memory

Checked locally resolved Pjmp_s tail jumps with signed EB or E9
displacements. Both object and linked operands must point at the named
function. The sections in the object must agree, object and linked bytes
must match and no overlapping RELA is admitted in this case. The existing
PLT32 path is retained. `Valid.tail` exposes either mode, a checked
destination body, and the decoded successor at any common load bias.

`Machine.pairImage_entry` now constructs the actual two-symbol memory from
file ranges, stack placement and a return address. The call execution scope
of `checkSource_sound` includes `Machine.PairReturns`, which needs only
numeric layout hypotheses and uses the validated non-overlap of the two
symbols. There is no premise requiring an already-loaded caller and callee
for this version.

Code, Label, Tail, PairImage, Check, dependent modules and root (1,907
jobs) built. The nine positive fixtures in both link modes, unsupported and
mutation checks, and read-only command regressions passed. `tail.c` checks
both JMP widths, 24 actual text relocations and exit status 26. Axioms on
Valid.tail and Machine.pairImage_entry are [propext, Quot.sound].
A first opt-in coverage audit applied checkSource to each default-options
PIE unit in tests/c, skipping the ten with FLAGS directives. Of 74
preprocessed/object/executable triples, 15 passed, including five
constant-return results. The other 59 were rejected as unsupported or
mismatched. Next, address the missing conversion and byte-move forms
observed in this audit.

## 2026-12-14 — integer conversion grammar and corpus report

Added byte-operand forms, including mandatory REX for SPL through DIL,
byte and word loads and stores, sign and zero extensions, 32-to-64-bit
moves, low register view changes, SETcc with zero extension, immediate
TEST, shifts by CL and sign extension for division. The rules keep operand
size overrides before REX and 0F escapes after it. These additions extend
structural coverage. Their arithmetic semantics remain open.

Built Encoding and the root (1,907 jobs). `tests/binary-check.sh` passed
on twelve positive programs in each link mode, plus negative tests, now
including tests/c 04, 29 and 32. The new `tests/binary-corpus.sh` applies
the read-only gate to every default-flag tests/c input without running the
resulting PIE executables. The initial extended audit accepted 18 of 74
cases, five with a projected execution result, and rejected 56 as unsupported
or inconsistent. Ten cases with FLAGS directives are outside this audit.
The script enforces the 18 known successes by number and reports all
rejects. Next, address RIP-relative global data and PC32.

## 2026-12-14 — initialized globals and RIP-relative PC32

Factored ELF record search and the shared input declarations for independent
use by `Data` and `Code`. `Valid.variable` requires a public default-visibility
STT_OBJECT in writable, allocated file-backed PROGBITS, mapped by RW
PT_LOAD. It verifies every initializer byte in both files, disjoint ranges
from code and other checked objects, and absence of overlapping data
relocations. Accepted initializer sequences use integer fields of widths
1, 2, 4 and 8. `Initial.size` recovers CompCert's `init_data_list_size`.
`Initialized.bytes` relates the underlying ByteArrays at every object byte.

`Valid.rip` and `RipSite.address` cover LEAQ, MOVL and MOVQ loads and
stores with RIP-relative addressing. They connect the overlapping raw PC32
record at the displacement field, exact symbol index, byte offset minus
four as the raw addend and linked signed disp32 to the checked object.
The access must fit the target symbol. Address calculation may reach the
one-past address. File-backed bytes precede any runtime modifications.

Every LCC.X86.Binary module and the root built explicitly (1,910 jobs).
`tests/binary-check.sh` passed with fourteen positive programs × two modes,
two unsupported global-pointer cases and mutation checks. Bubble sort has
seven PC32 references and exit status 22. The new `pc32.c` has two objects,
four PC32 references and exit status 45. Matching damage to both initializer
copies was rejected, as was damage to either copy alone. Axioms on
Valid.rip, RipSite.address, Initialized.bytes and Initial.size are subsets
of [propext, Quot.sound]. The extended `BinaryCorpus.lean` report on the
same 74 default-options PIE triples gave 19 accepted (five projected) and
55 rejected. Ten non-default inputs remain excluded.

Uninitialized COMMON or NOBITS, section-relative local data, pointer
relocations, read-only sections, GOT and external symbols, floating-point
and unsupported instructions remain closed. Neither the static checks nor
projected executions establish a loader, dynamic relocation, runtime, CRT,
OS, hardware or whole-C-program correctness theorem. Next, address section
symbol relocations for zero-initialized static storage.
