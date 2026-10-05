# Wave 132 — Clightgen runtime

Final parent integration: `lake build LCC lcc clightgen` passed all 2,119 jobs
after the frontend-hook regression was repaired. The executable checks below
use the freshly linked clightgen binary.

Scope: `LCC/Export/Runtime.lean` and `ClightgenMain.lean`.

## Implemented

- `-timings` now measures the source driver phases `Parsing`, `Elaboration`,
  `Emulations`, and `CompCert C generation` through the existing explicit
  `LCC.Timing` state.  Replayed C2C conversion is accumulated under the same
  generation timer, and timers print on both successful and exceptional exit.
- Generated `.v`, `.parsed.c`, `.compcert.c`, and `.light.c` writes remove a
  partial destination if `IO.FS.writeFile` fails.
- Clight export supplies the serializer's `firstUnused` seed: canonical mode
  uses `128`, and short mode uses the accumulated atom table's first unused
  identifier.  Generated temporaries therefore receive upstream-compatible
  `_t'1` names and definitions throughout the executable path.
- Preprocessor temporaries remain protected by `finally`; `-dprepro` outputs
  remain intentionally persistent, including when a later front-end phase
  fails.
- Response files are expanded before configuration lookup and command-line
  parsing.  This makes `-conf` and `-target` inside response files visible to
  the same explicit-missing-configuration check as direct arguments.

## Validation

- Warning-as-error elaboration passes for both owned Lean files.
- The locked focused build
  `lake build LCC.Export.Runtime ClightgenMain` passes all 166 jobs.
- The parent integration build produced `.lake/build/bin/clightgen` and built
  `LCC.Export.Runtime:c.o`, `ClightgenMain:c.o`, and `clightgen:exe`.  Its root
  target failed only in the separately owned `LCC.Driver.FrontendHook` guard.
- Executable smokes pass for direct explicit `-o`, two-input source-order
  output, rejection of ambiguous multi-input `-o` before output creation,
  nested response files, and direct or response-file-supplied missing `-conf`.
- Successful and failing `-timings` runs print the reached source-named phases;
  two inputs accumulate into one four-line table, while a parse failure prints
  the reached `Parsing` timer before returning status 2.
- A preprocessing failure under `-dprepro` leaves no `.i`, and a parse failure
  after implicit preprocessing leaves the dedicated temporary directory empty.
  A pre-existing explicit output remains byte-identical when compilation fails
  before output generation.
- Canonical and short Clight output both define and consistently use `_t'1`
  temporary names.  Normalized output has no duplicate temporary definitions.
  Generated Coq output contains the expected `Definition prog` / `mkprogram`
  envelope.

## Integration notes

- `ClightgenMain.lean` must remain the `clightgen` executable root in
  `lakefile.toml`; that file is orchestrator-owned in this wave.
- Exported generated-temporary naming is consumed through the ExportClight
  worker's optional `firstUnused` API; no serializer-owned file was modified.
- The new Elab/Unblock/C2C debug-event handoff is deliberately not added here:
  upstream `ExportDriver.ml` does not include debug command-line actions and
  this runtime's `option_g` therefore remains false, making those callbacks a
  specified no-op.  If clightgen later accepts debug options, Runtime must
  retain Elab's collector and Unblock events and call
  `C2C.convertProgramWithDebugEvents` as documented in `Wave132-C2C.md`.
