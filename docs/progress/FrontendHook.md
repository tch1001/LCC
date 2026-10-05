# Standalone frontend hook

Status: integrated by `Pipeline.defaultFrontEnd` in Wave 132, with strict
checks and the combined library/executable build passing. See
`Wave132-Pipeline.md` for retained debug state and remaining boundaries.

## Scope

The module composes the existing `LCC.Cparser.Parse`, `LCC.Cparser.Elab`, and
`LCC.Cfrontend.C2C` ports into a standalone frontend value:

```lean
LCC.Driver.FrontendHook.frontEnd : LCC.Driver.FrontendHook.FrontEnd
```

The import path is `LCC.Driver.FrontendHook`. It is independent of Pipeline;
Pipeline adapts its own options and dump callback to this interface.

The implementation is split at the effect boundary:

- `translate` is the frontend computation in `Diagnostics.Diag`;
- `run` supplies the driver's diagnostics configuration and returns a pure
  `Except Diagnostics.Abort` value with all messages retained;
- `diagnosticLines` renders the complete ordered output, including the
  top-level error summary required for a direct fatal abort;
- `parseWith` is the `IO` callback factory. It prints those lines, invokes an
  explicit success-side `DumpCallback`, and returns the callback tuple;
- `parse` and `frontEnd` use `noDumps`, while `frontEndWith` lets an integrating
  driver provide dump behavior without coupling this module to
  `Pipeline.writeDumps`;
- `parseTranslationWith` retains Elab state, Unblock debug events, and the
  full C2C state; `frontEnd` packages that richer callback, while `parse`
  preserves the tuple projection for existing standalone callers.

No mutable frontend globals are introduced. The builtin environment and its
gensym counter, diagnostics state, elaborator state, pragma/section state, and
Camlcoq/C2C tables are all explicit values threaded through the existing
monads.

## Upstream ordering and state fidelity

The composition follows `cparser/Parse.ml` and `driver/Frontend.ml`:

1. reset diagnostics;
2. check and parse preprocessed source text;
3. run `Elab.elab_file`, then `Diagnostics.check_errors`;
4. run the same pass order as `Parse.transform_program`, retaining Unblock
   debug events, with partial/full switch
   normalization from `option_funstructured_switch`, and the configured
   struct-passing and packed-struct passes;
5. perform the outer transformation checkpoint;
6. call `C2C.convertProgramWithDebugEvents` with the same `Env.Initial` used
   by Elab, its debug collector, Unblock events, and `C2C.process_pragma`;
7. retain the complete translation; the compatibility projection returns
   `C2C.State.atoms` and `C2C.State.decl_atom` alongside the converted program.

The IO boundary starts from `Options.diagnostics` but clears its message
buffer, preserving warning activation, `-Werror`, fatal/max-error behavior,
format selection, and option display. On failure it emits every retained
message and throws `Pipeline.frontEndErrorMessage`, allowing the driver's
temporary-file cleanup and exit-status handling to remain authoritative.

## Focused checks

The Lean file contains executable `#guard` checks for:

- successful parsing/elaboration/C2C conversion of a static object, including
  lookup through the exact returned atom table and the corresponding
  `decl_atom` static flag;
- propagation of the driver's all-warnings-as-errors policy through Elab,
  retention of `-Werror,-Wint-conversion`, and preservation of the diagnostic
  summary on abort.

Verification commands:

```text
lake env lean -DwarningAsError=true LCC/Driver/FrontendHook.lean
lake build LCC.Driver.FrontendHook
```

## Limitations

- This file is not imported by `LCC.lean`, `LCCMain.lean`, or
  `LCC/Driver/Pipeline.lean`, and it does not replace the current default
  hook. A caller must import it and pass `FrontendHook.frontEnd` explicitly.
- The callback begins with already-preprocessed text. Preprocessor process
  execution remains the pipeline's responsibility.
- The hook does not write `-dparse` or `-dc` files. Those dump effects are not
  part of the `FrontEnd.parse` field's result. An integration can pass a
  `DumpCallback` to `frontEndWith`; it receives `Options`, the source name, and
  the complete `Translation`, including the exact `C2C.State.decl_atom` table.
- Timing labels and `Debug.init_compile_unit` bookkeeping from the OCaml
  frontend are not represented by the current Lean APIs.
- `Parse.check_preprocessed` and `Parse.parse_string` expose failures as
  `Except String`; the adapter preserves those texts through
  `Diagnostics.fatal_error_raw`, but cannot recover richer structured source
  locations than those APIs return.
- Builtins are reconstructed as an explicit value per invocation instead of
  relying on OCaml's process-global `Frontend.init`. This keeps compilations
  isolated and deterministic but does not preserve a process-wide gensym
  counter across multiple compilation units.
