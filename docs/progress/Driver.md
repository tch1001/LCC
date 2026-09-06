# `LCC/Driver/Driver.lean`

Ports the pure command-line and input-dispatch layer of `driver/Driver.ml`.
The explicit driver state composes the existing frontend, assembler, linker,
diagnostic, and debug option specifications. It records source-file kinds,
deferred linker inputs, output naming, dump/interpreter flags, and validation
errors in a `CompilationPlan`-style interface without process-global refs.

Covered driver behavior includes:

- `-c`, `-E`, `-S`, `-o`, optimization, PIC/PIE, alignment, tracing, sdump,
  interpreter, and `-f` option families, including the legacy `-fsse` alias
  for the FPU option;
- diagnostics options and debug options;
- `.c`, preprocessed C, assembly, preprocessed assembly, headers, objects,
  archives, shared objects, and `.o.*` input dispatch;
- CompCert's no-link and ambiguous-output validation rules;
- source-compatible usage text assembled from the already-ported option
  modules.

External process execution remains in `Driveraux`, `Frontend`, `Assembler`,
and `Linker`; C-to-assembly execution is intentionally left as the callback
boundary needed by the active `Elab`/`C2C` integration.

The driver now also exposes `CompilationPlan`: a typed, pure schedule for
preprocessing, the pending C-to-assembly callback, assembly, interpretation,
and optional linking. `Artifact` distinguishes stdout, named outputs, and
temporary files, while `LinkInput` preserves generated artifacts separately
from explicit linker arguments. The runtime can execute this plan once the
active elaboration/C2C boundary is connected.

Verification:

- `lake build LCC.Driver.Driver`
- `lake env lean -DwarningAsError=true LCC/Driver/Driver.lean`
- focused guards for option order, output naming, debug flags, input dispatch,
  usage text, and representative `CompilationPlan` phase counts
