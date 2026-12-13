# Linux x86-64 binary validation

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
