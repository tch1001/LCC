# Post-parity x86-64 Linux runtime

## 2026-12-14 — scalar conversions

`LCC.Runtime.Conversions` models the arithmetic in the SysV versions of
`runtime/x86_64/i64_{utod,utof,dtou}.S`. `utod_builtin` and `utof_builtin`
prove both outputs for every 64-bit word, including conversion to single
without intermediate rounding to double. `dtou_builtin` proves the
double-to-unsigned implementation whenever LCC assigns an unsigned result.
LCC's Flocq semantics supplies the signed conversions and floating-point
instructions with round-to-nearest-even arithmetic. The 2^63 threshold was
proved from its literal bits. The high branch uses a separate exact
subtraction proof because the existing 32-bit bias theorem needs a threshold
at most 2^53.

`lake build LCC.Runtime.Conversions LCC` succeeded (1,890 jobs).
`lake env lean tests/RuntimeConversions.lean` passed all ten boundary tests.
All three builtin theorems report only `propext`, `Classical.choice` and
`Quot.sound`. No failing commands remain. At this checkpoint these are
arithmetic results only. Next prove the byte-level branches and ABI results
against the SysV external-call step. The library, linker and physical
machine remain outside the compiler theorem.

## 2026-12-14 — conversion leaves and the external step

`Image.fetch` decodes the constrained x86-64 register and branch forms and
resolves signed RIP-relative displacements to little-endian data. `check`
checks every instruction boundary, both branches and the resolved operands.
`run` executes the fetched instructions. The validation schedule supplies
no instructions to it. `invoke` runs through RET using a real `Mem.loadv`
at RSP. For a checked image and a defined scalar input, `invoke_correct`
and `invoke_after_push` give an actual `Asm.Step` through the matching
`EF_runtime`, with silent trace, unchanged post-CALL memory and pointwise
`Val.lessdef` on all registers. The latter theorem derives the return
load from a successful saved-PC store and proves memory unchanged outside
its eight-byte slot.

The proof starts at a resolved symbol with a post-CALL stack. The abstract
entry hides its return-address slot by popping RSP and setting RA. This is
a local step theorem. It does not identify the code block with ELF bytes,
prove a caller simulation, establish hardware semantics, or cover undefined
casts. The model uses LCC scalar floating point, tracks only live flags,
and assumes the byte slices correspond to the loaded image.

- `lake build LCC.Runtime.Leaf LCC.Runtime.Call LCC` passed (1,892 jobs).
- `lake env lean tests/RuntimeConversions.lean` passed the ten boundary
  tests and five standard-axiom checks including both ABI theorems.
- `RUNTIME=/home/degen2/lcc/runtime python3 tests/runtime-linked.py`
  used two placements of read-only data, testing both displacement signs.
  Six linked slices passed and ten damaged candidates were rejected, all by
  `decide +kernel`. Host linking and extraction are regression infrastructure.
- No failing commands remain. Next relate the SysV variadic layout to
  `Asmexpand.next_arg_locations` and `loc_arguments_elf64`, then prove
  cursor loads/stores. These helpers use the external-function fallback
  because the builtin lookup table defines no semantics for them.
