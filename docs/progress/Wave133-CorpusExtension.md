# Wave 133 — focused corpus extension

Label: `CorpusExtension`

## Scope

Added only the assigned sources `tests/c/67_*.c` through `tests/c/72_*.c`.
No Lean module, harness, root import, build file, or shared progress file was
changed.  There are no API changes.

The cases were selected against the upstream CompCert driver manual and the
corresponding `C2C` and x86 `Asmexpand` builtin semantics, after checking the
adjacent corpus cases 62–66:

- `67_builtin_ops.c`: byte swaps, nonzero count-leading/trailing-zero builtins,
  floating absolute value, and square root;
- `68_memcpy_aligned.c`: aligned copies of 3, 24, and 64 bytes, covering odd,
  small inline, and larger out-of-line expansion paths;
- `69_side_effect_lvalues.c`: comma/logical/conditional sequencing and compound
  lvalues whose addresses must be evaluated exactly once;
- `70_tailcalls.c`: direct, indirect, recursive, mutually recursive, integer
  stack-argument, and floating stack-argument tail-call shapes;
- `71_pointer_qualifiers.c`: `restrict`, one-past ranges, pointer subtraction,
  reverse traversal, and pointers to complete array rows;
- `72_c11_alignas.c`: C11 `_Alignas` on globals and members, aggregate layout,
  and runtime checks of the promised global addresses.

Every program has deterministic stdout and a self-checking zero exit status.
They avoid undefined shifts/count operations, overlapping copies, cross-object
pointer comparisons, unsequenced side effects, unsupported libc calls, and
large loops.

## Validation

Reference compiler:

```text
b90d29c708ef3479570abb51acbde4b63d8cd3c8fa9c2330c1a71cce72f51382  /home/degen2/lcc/ccomp
```

LCC executable used by the differential harness:

```text
81a81df255ee7ee804c30127fae4094d295ccf542352e8f69b5061aa167fb889  .lake/build/bin/lcc
```

Command:

```text
TIMEOUT=180 RUNTIMEOUT=20 bash tests/run.sh \
  67_builtin_ops 68_memcpy_aligned 69_side_effect_lvalues \
  70_tailcalls 71_pointer_qualifiers 72_c11_alignas
```

Result: all six cases match CompCert's stdout and exit status, all exit 0, and
all assembly differences are accepted by the existing classifier.

```text
67_builtin_ops          DIFF(12)  ordering   ok exit=0
68_memcpy_aligned       identical identical  ok exit=0
69_side_effect_lvalues  DIFF(24)  ordering   ok exit=0
70_tailcalls            DIFF(12)  ordering   ok exit=0
71_pointer_qualifiers   DIFF(12)  ordering   ok exit=0
72_c11_alignas          identical identical  ok exit=0
```

The reference assembly for case 70 retains `jmp combine3`, an indirect
`jmp *%rcx`, self-recursive `jmp sum_tail`, and the two mutual-recursion tail
jumps.  Its ten-integer and ten-double wrappers remain ordinary calls because
their stack arguments are not tail-call eligible on this ABI; they still cover
the separate stack-argument calling-convention path.

The first five sources also pass CompCert `-Wall -Werror -S`.  Case 72 passes
the normal `-std=c11` reference and differential path; CompCert's `-Wall`
enables its `c11-extensions` warning even under `-std=c11`, including from the
host `stddef.h`, so `-Wall -Werror` is not a meaningful gate for that case.
`git diff --check` passes for the six C files and this receipt.  No Lake build
applies to this C-only addition.

## Limits

- `clz`/`ctz` inputs are intentionally nonzero, matching their specified
  precondition.
- The copy case is non-overlapping, as required by memcpy semantics.
- Local automatic `_Alignas` was not retained: the native reference compiler
  accepted it but placed a requested 16-byte local array at remainder 8 on
  this target.  The committed case covers implemented global/member alignment
  without encoding that upstream limitation as a passing behavior.
- Validation is the existing x86-64 differential path and does not claim
  cross-target coverage or change the known `48_vm` timeout.
