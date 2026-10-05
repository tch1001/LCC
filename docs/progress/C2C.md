# C2C port

`LCC/Cfrontend/C2C.lean` ports `cfrontend/C2C.ml` (1,574 lines), the
translation from the elaborated C AST (`LCC.C`, produced by `Elab` and the
C-level transformations) to CompCert C (`LCC.Csyntax`).  It is **unverified
glue** — it is unverified in CompCert too.  The only proofs in this module are
kernel-checked recursion-decrease obligations; there are no semantic
correctness claims.

Status: **complete** (every OCaml definition is ported except the `Debug`
bookkeeping, see "Deliberate omissions"), with no unchecked recursive
declarations.  The module passes strict compilation and its focused build:

```text
lake env lean -DwarningAsError=true LCC/Cfrontend/C2C.lean
lake build LCC.Cfrontend.C2C
```

## Conventions of the port

* The OCaml global refs (`decl_atom`, `stringTable`, `wstringTable`,
  `stringNum`, `comp_env`, `currentLocation`, `currentFunction`) plus the
  `Camlcoq` atom table, the `Sections` tables and
  `CPragmas.reserved_registers` are one `State` record threaded through
  `C2CM := StateT State Diag`, where `Diag` is
  `LCC.Cparser.Diagnostics.Diag` (message counters + the `Abort` exception
  raised by `fatal_error`).
* `Camlcoq.intern_string` / `extern_atom` use the pure table of
  `LCC.Cfrontend.Atoms`; the final table is the `atoms` field of the
  resulting `State`.
* `Clflags` is an explicit record (`State.flags`); `Machine.config` is the
  constant x86-64 configuration of `LCC.Cparser.Machine`.
* `C2C.decl_atom` and its queries (`atom_is_static`, ...) live in
  `LCC/Common/Sections.lean` (namespace `LCC.C2C`) so the backend oracles
  can reach them; this file fills the table and re-exports the names.
* `process_pragma_hook` is not a ref: `convertGlobdecls` and
  `convertProgram` take an explicit `PragmaHook := String → C2CM Bool`.
  `C2C.process_pragma` is the adapter that runs
  `CPragmas.process_pragma` on the projection of `State` and replays its
  messages as diagnostics; `defaultPragmaHook` is the OCaml default
  `fun _ -> false`.
* `Env.set_builtins` is a value in the Lean `Env`, so `convertProgram`
  takes the resulting `Env.Initial` as an argument instead of reading
  OCaml's `Env.Init` globals.
* `Ctypes.program` carries the proof `build_composite_env prog_types = OK
  prog_comp_env`, so `convertProgram` finishes with `Ctypes.make_program`
  rather than building the record literally.
* OCaml evaluates function arguments right-to-left; the port evaluates
  sub-expressions in left-to-right source order.  Only the numbering of
  atoms created on the fly (`__stringlit_N`) can differ.
* OCaml `assert false` becomes an `error` diagnostic plus a harmless
  default value.
* `cparser/ExtendedAsm.ml` is a separate Lean module
  (`LCC/Cparser/ExtendedAsm.lean`); the processor-dependent
  `x86/CBuiltins.ml` is the `CBuiltins` section of this file.

## Total recursion and malformed inputs

All conversion APIs retain their original names and argument order.  Their
implementations are total as follows:

* `convertTyp` / `convertParams` use explicit fuel computed from the source
  type or parameter list plus the node counts of every typedef body in the
  finite environment.  An acyclic elaborator-produced typedef graph cannot
  exhaust this bound.  A hand-built cyclic graph aborts with the explicit
  diagnostic `malformed type: cyclic typedef expansion`.
* `projFunType` uses the same bound.  Its existing `Option` API reports a
  malformed cycle or missing typedef as `none`.
* `gensym_string_literal` gets one more attempt than the atom table has names.
  Candidate suffixes strictly increase while that table is unchanged, so the
  fatal exhaustion branch is unreachable for every atom table.
* The mutually recursive expression/lvalue/call/list converter uses eight
  fuel steps per executable AST node, plus eight.  This dominates every
  dispatcher transition and structural descent; the private zero-fuel branch
  is therefore unreachable through the public APIs on finite source ASTs.
* Statements/switches and initializers use executable structural node measures
  with kernel-checked decrease obligations.  Global declaration passes recurse
  structurally on the remaining declaration list.

Malformed direct inputs are not assigned invented semantics: cyclic aliases
and impossible fuel exhaustion abort explicitly, while malformed normalized
switch shapes retain the OCaml assertion boundary as an error diagnostic and
harmless empty switch body.

## Coverage

| `C2C.ml` | Lean | Notes |
| --- | --- | --- |
| `inline_status`, `literal_status`, `atom_info`, `decl_atom` | `LCC/Common/Sections.lean` (`LCC.C2C`), re-exported | needed by the backend oracles |
| `atom_is_static` … `atom_is_iso_inline_definition` | re-exported from `LCC.C2C` | |
| `atom_location`, `atom_literal` | `atom_location`, `atom_literal` | |
| `comp_env`, `currentLocation`, `currentFunction`, `stringNum`, `stringTable`, `wstringTable` | fields of `State` | |
| `process_pragma_hook` | `PragmaHook`, `defaultPragmaHook`, `process_pragma` | hook passed explicitly |
| `updateLoc`, `updateFunction` | same | |
| `error`, `fatal_error`, `unsupported`, `warning`, `string_of_errmsg` | same | |
| `x86/CBuiltins.ml` | `namespace CBuiltins` | `va_list_type`, `va_list_scalar`, `size_va_list`, `builtins`, `asm_mem_argument` |
| `ais_annot_functions`, `builtins_generic`, `builtins` | same | |
| `attributes` | same | |
| `constant_size_t`, `make_builtin_memcpy` | same | |
| `va_list_ptr`, `make_builtin_va_arg_by_val`, `make_builtin_va_arg_by_ref`, `make_builtin_va_arg` | same | |
| `convertInt32`, `convertInt64`, `convertIntZ` | same | |
| `log2`, `convertAttr`, `convertCallconv` | same | |
| `convertIkind`, `convertFkind` | same | |
| `checkResultType`, `checkArgumentType`, `checkFunctionType` | same | |
| `convertTyp`, `convertParams` | same public APIs, bounded mutual workers | typedef cycles abort explicitly |
| `convertTypArgs`, `convertTypAnnotArgs` | same | |
| `convertField`, `convertCompositedef` | same | `Debug.set_member_atom` / `set_composite_size` dropped |
| `projFunType`, `string_of_type`, `is_int64` | same | `projFunType` has a finite typedef bound |
| `gensym_string_literal`, `is_C_string`, `name_for_string_literal`, `typeStringLiteral`, `global_for_string` | same | fresh-name search is bounded by atom-table cardinality + 1 |
| `is_C_wide_string`, `name_for_wide_string_literal`, `typeWideStringLiteral`, `global_for_wide_string`, `globals_for_strings` | same | `Hashtbl.fold` order → `Std.HashMap.fold` order |
| `z_of_str`, `checkFloatOverflow`, `convertFloat` | same | |
| `check_volatile_bitfield`, `ezero`, `ewrap` | same | |
| `convertExpr` | `convertExpr` + `convertBinaryOp` / `convertBinaryAssignOp` | operator tables factored out of the two big `EBinop` cases; public API wraps a node-count fuel worker |
| `convertExpr`'s `ECall` cases | `convertCall`, `convertCallDefault` | `__builtin_debug`, `__builtin_annot`, `__builtin_annot_intval`, `__builtin_ais_annot`, `__builtin_memcpy_aligned`, `__builtin_fabs`, `__builtin_va_start` / `_va_arg` / `_va_end` / `_va_copy`, `__builtin_sel`, `__builtin_expect`, `printf` under `-interp` |
| `convertLvalue`, `convertExprList` | same | |
| `convertAsm` | same | calls `LCC.Cparser.ExtendedAsm.transf_asm` |
| `swrap`, `convertStmt`, `convertSwitch`, `convertSwitchCase` | same | |
| `convertFundef` | same | `Debug.atom_parameter` / `atom_local_variable` / `atom_global` dropped |
| `re_builtin`, `convertFundecl` | `re_builtin` is a prefix test | |
| `convertInit`, `convertInitList`, `convertInitializer` | same | |
| `convertGlobvar` | same | `Sections.for_variable` takes the attributes and the size as arguments in Lean |
| `convertGlobdecls`, `convertCompositedefs` | same (+ `hook` argument) | |
| `helper_functions`, `helper_function_declaration`, `add_helper_functions` | same | |
| `translEnv` | same | |
| `IdentSet`, `cleanupGlobals` | `IdentSet := Std.HashSet C.ident` | |
| `public_globals` | same (takes the `AtomTable`) | |
| `debug_set_struct_mem_ofs`, `debug_set_struct_ofs` | — | dropped, see below |
| `convertProgram` | same (+ `Env.Initial` and `PragmaHook` arguments) | |

## Deliberate omissions and integration boundaries

* All `Debug.*` calls (DWARF bookkeeping) and therefore
  `debug_set_struct_mem_ofs` / `debug_set_struct_ofs`: there is no Lean
  `Debug` module, and they do not influence the generated program.
* `AisAnnot.validate_ais_annot` is now connected in the
`__builtin_ais_annot` case. Its pure validation result is replayed through
`Cparser.Diagnostics`, preserving ordinary errors plus the
`Wrong_ais_parameter`/`Unused_ais_parameter` warning categories.

## Hooking it up

`LCC.lean` does not import this module yet.  The line to add, next to the
other `Cfrontend` imports (it is currently missing between
`LCC.Cfrontend.Atoms` and `LCC.Cfrontend.CPragmas`):

```lean
import LCC.Cfrontend.C2C
```

A driver (`Frontend`) will call, in `C2CM` (run with
`StateT.run … { flags := … }` over `Diag`):

```lean
let init ← Env.set_builtins C2C.builtins   -- in the Gensym monad
… C2C.convertProgram init C2C.process_pragma p
```

and use `C2C.attributes` for `Cutil.attribute_class` lookups.

## Focused checks

The file ends with `#guard`s on the pure helpers plus conversion behavior.  The
conversion guards cover a 64-level nested builtin expression, nested aggregate
initializers, a representative normalized switch, a typedef chain, two
pre-existing string-literal-name collisions, cyclic typedef rejection, the
private zero-fuel diagnostic, and malformed switch rejection.  Existing guards
still cover `re_builtin`, the binary-operator tables, `z_of_str`, helper count,
AIS diagnostic replay, `__builtin_memcpy_aligned`, and the
`__builtin_va_list` typedef.
