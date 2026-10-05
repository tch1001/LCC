# Backend oracles — typeclass instances

CompCert leaves a handful of `Parameter`s / `Axiom`s in its verified Coq
files and binds them, at extraction time, to unverified OCaml heuristics
(`extraction/extraction.v`, `x86/extractionMachdep.v`).  LCC keeps that
dependency constructive: each parameter is a **typeclass** next to the code
that uses it, and the ported OCaml heuristic supplies an **instance**.  No
`sorry`, `axiom`, `native_decide` or `bv_decide` is involved — the glue is
unverified only in the sense that the heuristics themselves have no proofs
(exactly as in CompCert), not in the sense of being assumed.

Rule of thumb followed here: **exactly one instance per class**, placed in
the file that ports the OCaml module implementing it, plus a `mk…`
constructor for the driver when the OCaml original reads global mutable
state (`Clflags` refs, `C2C.decl_atom`, the `Camlcoq` atom tables).

## Coverage

| Class | Declared in | Instance | Instance lives in | CompCert original |
| --- | --- | --- | --- | --- |
| `RTLgen.BranchPredictionOracle` | `LCC/Backend/RTLgen.lean:415` | `instBranchPredictionOracle` | `LCC/Backend/RTLgenaux.lean` | `RTLgenaux.more_likely` |
| `Selection.IfConversionHeuristic` | `LCC/Backend/Selection.lean:365` | `instIfConversionHeuristic` (+ `mkIfConversionHeuristic`) | `LCC/Backend/Selectionaux.lean` | `Selectionaux.if_conversion_heuristic` |
| `Inlining.InliningOracle` | `LCC/Backend/Inlining.lean:28` | `instInliningOracle` (+ `mkInliningOracle`) | `LCC/Backend/Inliningaux.lean` | `Inliningaux.inlining_info` / `inlining_analysis` / `should_inline` |
| `Linearize.EnumerationOracle` | `LCC/Backend/Linearize.lean:33` | `instEnumerationOracle` | `LCC/Backend/Linearizeaux.lean` | `Linearizeaux.enumerate_aux` |
| `SelectOp.SymbolRelocationOracle` | `LCC/X86/SelectOp.lean:18` | `instSymbolRelocationOracleDefault` (+ `mkSymbolRelocationOracle`) | `LCC/X86/SelectOp.lean` | `x86/extractionMachdep.v`, over `C2C.atom_is_external` / `C2C.atom_needs_GOT_access` |
| `SplitLong.HelperFunctions` | `LCC/X86/SplitLong.lean:16` | `instHelperFunctions` (+ `mkHelperFunctions`, `helper_names`) | `LCC/X86/SplitLong.lean` | `Selection.get_helpers` / `C2C`'s `__compcert_i64_*` `EF_runtime` declarations |
| `Compiler.CompilerPrinters` | `LCC/Driver/Compiler.lean:64` | `instCompilerPrintersNone` | `LCC/Driver/Compiler.lean` | `PrintClight/PrintCminor/PrintRTL/PrintLTL/PrintMach.print_if` |
| `Asmexpandaux.InternStringOracle` | `LCC/Backend/Asmexpandaux.lean:38` | *(none — built per unit)*, bridge `Atoms.Table.toOracle` | `LCC/Backend/Asmexpandaux.lean` | `Camlcoq.intern_string` |
| `CompilerOptions` (`Compopts`) | `LCC/Driver/Compopts.lean:15` | `instCompilerOptionsDefault` (+ `Clflags.compilerOptions`) | `LCC/Driver/Clflags.lean` | `Extract Constant Compopts.* => "fun _ -> !Clflags.option_*"` |
| `Allocation.RegallocOracle` | `LCC/Backend/Allocation.lean:1214` | `instance : RegallocOracle` | `LCC/Backend/Regalloc.lean:1315` | `Regalloc.regalloc` (owned by the Regalloc port) |
| `SimplExpr.FreshIdentOracle` | `LCC/Cfrontend/SimplExpr.lean:58` | `Pipeline.freshIdentOracle` (per unit) | `LCC/Driver/Pipeline.lean` | `Camlcoq.first_unused_ident` |

`ExternalCalls`, `Cstrategy.StrategyDecisions` and `Cexec.ImmSafeDecisions`
are semantic/proof-side interfaces, not extraction oracles, and are out of
scope here.

## What each instance does

### `RTLgenaux` — `instBranchPredictionOracle`
`more_likely c ifso ifnot = size_stmt ifso > size_stmt ifnot`: the larger
branch is put in fall-through position.  Unchanged from the OCaml.

### `Selectionaux` — `instIfConversionHeuristic`
`mkIfConversionHeuristic cfg` wraps `if_conversion_heuristic cfg`, i.e. the
`-fif-conversion` / `-Obranchless` dispatch over `fast_cmove`,
`cost_criterion` and `optimization_criterion`.  The default instance uses
`defaultConfig` = CompCert's initial flag values (`-fif-conversion` on,
`-Obranchless` off), which is what the OCaml refs hold before the command
line is parsed.

### `Inliningaux` — `instInliningOracle`
`Info := inlining_info` (call counts + address-taken set), `analyze :=
inlining_analysis cfg`, `shouldInline := should_inline cfg`, i.e. the
`inline` / `noinline` specifier first, then `static_called_once`.  The
default instance uses `default_config`: CompCert's initial flags
(`-finline`, `-finline-functions-called-once` both on) and an **empty**
`C2C.decl_atom`, so no function is known to be `static`, `inline` or
`noinline` and nothing is inlined.  The driver must call
`mkInliningOracle` with the real `inlining_config` once `C2C` has run.

### `SelectOp` — `instSymbolRelocationOracleDefault`
`mkSymbolRelocationOracle system atom_is_external atom_needs_GOT_access`
reproduces `x86/extractionMachdep.v` exactly (`macos` → `atom_is_external`;
`cygwin` → `atom_is_external` if `Archi.ptr64`, else constantly `false`;
otherwise `atom_needs_GOT_access`).  Both predicates read `C2C.decl_atom`
and the `Clflags` refs in OCaml; in LCC they are explicit arguments, filled
by the driver with `LCC.C2C.atom_is_external flags atoms` and
`LCC.C2C.atom_needs_GOT_access flags atoms` (`LCC/Common/Sections.lean`).
The default instance is the ELF, non-PIC non-PIE case — constantly `false`.

### `SplitLong` — `instHelperFunctions`
`helper_names` lists the fifteen `__compcert_i64_*` names in
`Selection.get_helpers` order; `mkHelperFunctions t` interns them in an
`Atoms.Table` (`Camlcoq.intern_string`) and returns the record together with
the updated table, so that a table already filled by `C2C` yields exactly
the atoms `C2C` used for those names.  The default instance interns into
`Atoms.empty`, i.e. atoms `1`…`15`.

### `Compiler` — `instCompilerPrintersNone`
All five printers are no-ops: `-dclight`, `-dcminor`, `-drtl`, `-dltl`,
`-dmach` all off.  The ported printers do exist and are available to the
driver — `print_if` / `print_program` in `LCC/Cfrontend/PrintClight.lean`,
`LCC/Backend/PrintCminor.lean`, `LCC/Backend/PrintRTL.lean`,
`LCC/Backend/PrintLTL.lean`, `LCC/Backend/PrintMach.lean` — but they are
pure: each `print_if` *returns* the file name and the text
(`Option (String × String)`) instead of writing it.

### `Asmexpandaux` — `Atoms.Table.toOracle`
`Atoms.Table.toOracle t` turns the front end's finished atom table into the
read-only `InternStringOracle` the expander needs.  No global instance is
declared on purpose: the table is per-compilation-unit, and a global default
would map every name to the same atom.  The driver installs it with `letI`
once `C2C` has returned its table.

## Deviations from CompCert

- **No global mutable state.**  Every oracle that reads `Clflags` refs,
  `C2C.decl_atom` or the `Camlcoq` atom tables takes them as an explicit
  argument of a `mk…` constructor; the parameterless instance documents,
  and is pinned to, the state CompCert starts from (initial flag values,
  empty tables).  A driver that does not call the `mk…` constructors gets a
  correct but conservative compiler: no inlining, no GOT-relative accesses,
  no `-d*` dumps.
- **`InternStringOracle` cannot allocate.**  `Camlcoq.intern_string`
  allocates a new atom for an unseen name; `Table.toOracle` is pure and maps
  every unknown name to `Camlcoq.first_unused_ident`.  All names
  `Asmexpand` interns are declared by `C2C` in the unit being compiled, so
  the fallback is not reached on well-formed input; several unknown names
  would collapse onto one atom.
- **Printers return strings.**  See `instCompilerPrintersNone` above: the
  `Unit`-valued class cannot carry the printers' output, so the instance is
  the "no dump options" behaviour rather than a wrapper around the ported
  printers.
- **`Selectionaux.fast_cmove`** is specialised to x86-64 (`Archi.ptr64`)
  instead of CompCert's multi-architecture string test; likewise
  `mkSymbolRelocationOracle` keeps the `system` dispatch but the `cygwin`
  branch uses the LCC `Archi.ptr64`.
- **`mk…` definitions are `@[reducible]`**, as Lean requires for
  definitions of class type (same style as `Clflags.compilerOptions`).

### `SimplExpr` — `Pipeline.freshIdentOracle`

`Pipeline.freshIdentOracle atoms` supplies `Camlcoq.first_unused_ident` as
`Atoms.first_unused_ident atoms` at the compilation-unit boundary. It is
installed locally beside `Atoms.Table.toOracle`, because the next fresh atom
depends on the table produced by C2C; a global default would be unsound across
units. All extraction-oracle classes now have their intended default or
per-unit realization.

## Build status

`lake build LCC.Driver.Compiler LCC.X86.Asmexpand` is green with these
instances (139 jobs), including the proof modules that mention the classes
(`SelectOpproof`, `SelectLongproof`, `SplitLongproof`, `ConstpropOpproof`,
`Selectionproof`): the new global instances never shadow the local
`variable [...]` instances those files use.
