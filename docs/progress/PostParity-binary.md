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
