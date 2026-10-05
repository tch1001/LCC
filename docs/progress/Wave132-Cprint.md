# Wave 132 — Cprint

## Scope

- Assigned module: `LCC/Cparser/Cprint.lean`.
- Source oracle: `/home/degen2/lcc/cparser/Cprint.ml`.
- Existing pointer-declarator and trailing-comma edits were preserved.

## Completed

- Reproduced the source printer's forced vertical layout for statement
  sequences, control-flow bodies, explicit blocks, function definitions,
  struct/union definitions, enum definitions, and blank lines between global
  declarations.
- Added two-space nesting indentation and line-directive breaks.
- Fixed the skipped-then `if` case to print a real logical-negation expression,
  preserving parentheses for compound conditions (`!(x < y)`, not `!x < y`).
- Restored the GNU statement-expression parentheses used when a non-expression
  statement appears in a `for` initializer or increment.
- Added focused guards for nested control flow, function locals and body
  layout, composite fields, and whole-program trailing spacing.

## Validation

- `~/.elan/bin/lake env lean LCC/Cparser/Cprint.lean`
- `flock /tmp/lcc-wave132-build.lock ~/.elan/bin/lake build LCC.Cparser.Cprint`
  — passed, 3 jobs.
- Compared source output shape with `ccomp -dparse` on existing
  `03_if_while.c`, `04_for_break_continue.c`, `06_goto.c`,
  `13_globals_init.c`, and `19_bitfields.c` corpus cases.
- `git diff --check -- LCC/Cparser/Cprint.lean`

## Remaining parity boundary

Width-sensitive `Format` soft breaks are still rendered as spaces. Long
expressions, function parameter lists, initializers, and extended-asm operands
can therefore differ in wrapping at the source formatter's margin. The forced
vertical statement/declaration layout covered here is deterministic and does
not require a general `Format` box engine.

No import or integration change is needed: `LCC.lean` and
`LCC/Driver/Frontend.lean` already import `LCC.Cparser.Cprint`.
