# Unused C-declaration cleanup port

`LCC.Cparser.Cleanup` ports `cparser/Cleanup.ml` and its `program` entry
point.

Completed:

- recursive reference collection through C types, expressions, initializers,
  declarations, statements, assembly operands, functions, fields, and enums;
- externally visible global seeding, repeated reachability saturation, and
  removal of unreferenced functions, variables, composites, typedefs, and
  enum definitions;
- source-compatible storage/inline visibility rules and accumulator order;
- a pure `programWithEvents` companion API whose typed removal events
  distinguish `Debug.remove_unused` for global declarations from
  `Debug.remove_unused_function` for function definitions, in the exact
  forward effect order of OCaml's `simpl_globdecls` traversal;
- `replayRemovalEvents` folds those events left-to-right over an explicit
  `LCC.Debug.DebugInformation.State`, dispatching to `remove_unused` and
  `remove_unused_function`, while `programWithDebug` returns the cleaned
  program together with the final debug state;
- `program` remains the original `program → program` API and projects the
  cleaned AST, whose retained declarations remain in the source accumulator
  order;
- pure identifier-set threading in place of OCaml mutable `IdentSet` and
  explicit bounded fuel for all mutually recursive AST traversals;
- executable guards covering interleaved kept and removed declarations and
  functions, reverse retained-AST order, typed event distinction, event
  ordering, removal of global/function debug entries, and preservation of
  retained and unrelated debug entries.

Debug mutation remains explicit and persistent: `programWithEvents` only
reports events, while `programWithDebug` applies them to caller-supplied state.
Removed composites, typedefs, and enums correctly produce no debug-removal
event, matching `remove_unused_debug`.  This is unverified frontend glue,
matching the status of CompCert's OCaml module, and uses no `partial`, `unsafe`,
axioms, or evaluator escapes.

Verification:

- `lake env lean -DwarningAsError=true LCC/Cparser/Cleanup.lean` passes;
- `lake build LCC.Cparser.Cleanup` passes (its replayed dependency output has
  the existing `LCC/Cparser/Cutil.lean` linter warnings);
- focused kernel `#guard` checks embedded in `Cleanup.lean` pass;
- `git diff --check` and the forbidden-construct scan pass.
