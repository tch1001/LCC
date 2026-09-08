# `cparser/Elab.ml` → `LCC/Cparser/Elab.lean`

Port of CompCert's `cparser/Elab.ml` (3,360 lines of OCaml, **unverified
in CompCert too**): elaboration from the `Cabs` parse tree to the C
simplified, typed syntax tree (`LCC.C`).  Entry point
`elab_file : Cabs.definition list → C.program`.

Import line for `LCC.lean` (not yet added; owner of `LCC.lean` must add
it once the file is complete):

```lean
import LCC.Cparser.Elab
```

## Build

```
~/.elan/bin/lake build LCC.Cparser.Elab
```

The file is kept **buildable after every increment**; the not-yet-ported
sections are marked with `-- TODO(elab-next): …` comments at the end of
the file, in OCaml source order.

## Deviations from the OCaml original

- OCaml's global mutable state (`top_declarations`, `top_environment`,
  `global_defines`, the `Env` stamp counter, the `Diagnostics` counters)
  lives in `ElabState`/`DiagState`; the elaborator runs in
  `ElabM := StateT ElabState Diagnostics.Diag`.
- The two forward references `elab_expr_f` / `elab_funbody_f` (OCaml
  `ref`s filled in later) become explicit function parameters
  (`ExprElab`, `FunbodyElab`) of the sections that need them; the knot is
  tied in `elab_expr` / `elab_definition`.
- OCaml exceptions: `Env.Error` → `wrap` on `Env.M` results;
  `Wrong_attr_arg`, `Exit`, `No_default_init`, `Overflow`/`Bad_digit` →
  local `Except`/`Option` results.  `Abort` is the `Diag` exception.
- `Debug.insert_*_declaration` (DWARF bookkeeping) has no counterpart;
  the `debuginfo` flag of `emit_elab` is kept but unused.
- Byte strings (`CStr`) are Lean `String`s whose characters are byte
  values 0..255 (Latin-1 view), so `String.length` is the byte count.
- `Env.initial ()` / `Env.is_builtin` read the builtins from
  `ElabState.initial`.
- Non-structural recursions use `partial def` (allowed; no `sorry`,
  `axiom`, `native_decide`, `bv_decide` anywhere).

## Section coverage

| # | OCaml lines | OCaml section | Lean status |
|---|---|---|---|
| 1 | 29–150 | error reporting, `wrap`, `emit_elab`, `mmap`, `previous_def`/`redef` | **done** |
| 2 | 151–277 | `combine_toplevel_definitions`, `enter_or_refine_ident*`, forward decls | **done** |
| 3 | 279–492 | constants (`parse_int`, `elab_int_constant`, chars, strings) | **done** |
| 4 | 494–510 | `elab_static_assert` | **done** |
| 5 | 512–629 | attributes (`elab_attr_arg`…`check_reduced_alignment`) | **done** |
| 6 | 631–690 | `typespec_rank`, `get_nontype_attrs`, `check_bitfield` | **done** |
| 7 | 692–1302 | `elab_specifier`, `elab_type_declarator`, params, name/field groups, struct/union, enum | **done** |
| 8 | 1303–1313 | `elab_type` (naked type, e.g. in a cast) | **done** |
| 9 | 1315–1761 | initializers (zippers, designators, `elab_init`, `elab_initializer`) | **done** |
| 10 | 1763–2591 | `elab_expr` (all of 6.5), calls, binops, `_Generic`, `sizeof`/`alignof`, `va_arg`, builtins, `elab_opt_expr`/`elab_for_expr`, `__func__type_and_init` | **done** |
| 11 | 2592–2796 | `enter_typedef`, `enter_decdef`, K&R params, `inherit_vararg` | **done** |
| 12 | 2798–3032 | `elab_fundef`, `elab_decdef`, `elab_definition` | **done** (same `mutual` block as 14) |
| 13 | 3034–3108 | extended asm operands, statement contexts, `check_switch_cases` | **done** |
| 14 | 3110–3347 | `elab_stmt`, `elab_stmt_new_scope`, `elab_block`, `elab_block_body`, `elab_funbody` | **done** |
| 15 | 3349–3360 | `elab_file` (entry point) | **done** |

**The port is complete**: all 15 sections of `Elab.ml` are ported and
`~/.elan/bin/lake build LCC.Cparser.Elab` is green with no warnings
(`Elab.lean`, 3480 lines).  There are no `TODO(elab-next)` markers left.

### Smoke tests run against `elab_file`

Built by hand as `Cabs.definition` values and printed with
`Cprint.print_if`; all elaborated without diagnostics:

- `int x = 1;` and `int f(int a) { return a + 1; }`
- `struct S { int a; char b; }; struct S s; enum E { A, B = 5 };`
- `int arr[] = {1,2,3};` → `int arr[3] = {1, 2, 3};` (`fixup_typ`)
- `char msg[] = "hi";` → `char msg[3] = {104, 105, 0};`
- `struct P p = { .y = 4, .x = 2 };` → `{2, 4}` (designators + zipper)
- a function with a `for`-with-declaration, a `switch`/`case`/`default`
  and `sizeof(struct P)` (block hoisting, `ecast` on case labels)
- a K&R definition `int kr(a, b) int a; double b; {…}` →
  `int kr(int a, double b)`

## Structure of the Lean file

Roughly OCaml order, with these `mutual` blocks (all `partial def`, which
is what replaces OCaml's `let rec … and …`):

1. `elab_specifier` … `elab_enum` (section 7) — takes `ee : ExprElab`
   because `elab_expr` is not defined yet.
2. `I.member` / `I.memberStruct` / `I.memberUnionFind` (the zipper).
3. `elab_designator` / `elab_list` / `elab_item` / `elab_single`
   (section 9) — also `ee`-parameterised.
4. `elab_expr` … `elab_gen` (section 10), which also defines
   `elab_expr_f : ExprElab := elab_expr ctx_constexp` — OCaml's
   `elab_expr_f := …`.  From here on everything calls `elab_expr_f`
   directly instead of taking an `ee` parameter.
5. `elab_fundef` / `elab_decdef` / `elab_definition` / `elab_stmt` /
   `elab_block_body` / `elab_funbody` (sections 12 + 14) — OCaml's three
   groups joined into one, which is what resolves `elab_funbody_f`.

`elab_file` follows, outside any `mutual`.

Places where the port deliberately differs from a literal transcription
(each is commented at the site):

- `elab_specifier`'s OCaml `ref`s become `let mut` and are frozen into
  immutable `let`s before the closures `restrict_check` / `simple` /
  `get_definition_attrs` are defined (Lean forbids capturing `let mut`).
- `elab_item`'s string-literal special case and `elab_single`'s aggregate
  case use a local `general` / `aggregate` action as the OCaml
  match-arm fallthrough.
- `field_of_dot_access` / `field_of_arrow_access` return `Option` in
  Lean, so the `&x.bitfield` check silently skips a missing field where
  OCaml would raise `Env.Error`.
- `Cflow.function_returns` takes a `Cflow.Config` instead of an `Env.t`;
  `cflow_config env` supplies `Ceval.integer_expr env` and `unroll env`.
- `Checks.*` take a `Checks.CheckConfig`; `elab_file` fills in
  `initialEnv := Env.initial …`.
- `Debug.insert_local_declaration` in `elab_block_body` has no
  counterpart and is dropped.
- `def` is a Lean keyword, so the OCaml pattern variable `def` is `d`.

## Files this port may touch

`LCC/Cparser/Elab.lean` (main), plus append-only additions to
`LCC/Cparser/Cutil.lean` and `LCC/Cparser/Ceval.lean` (noted below).

### Additions to `Cutil.lean` / `Ceval.lean`

(none — the port needed no additions to `Cutil.lean` or `Ceval.lean`;
both are unmodified.)
