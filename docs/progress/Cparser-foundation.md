# Cparser foundation: C, Diagnostics, Machine, Env, Cutil, Ceval

Port of the foundation of CompCert's C elaborator (OCaml, `cparser/`) to
Lean.  UNVERIFIED GLUE: CompCert has these in OCaml too.  Later waves
(Elab, the C-level transformations, C2C) build on these files.

Status (build with `lake build LCC.Cparser.<M>`):

| File | OCaml source | Lines | Builds |
|---|---|---|---|
| `LCC/Cparser/C.lean` | `C.mli` | 376 | yes |
| `LCC/Cparser/Diagnostics.lean` | `Diagnostics.ml`/`.mli` | 531 | yes |
| `LCC/Cparser/Machine.lean` | `Machine.ml` | 328 | yes |
| `LCC/Cparser/Env.lean` | `Env.ml`/`.mli` | ~450 | yes |
| `LCC/Cparser/Cutil.lean` | `Cutil.ml`/`.mli` | — | in progress |
| `LCC/Cparser/Ceval.lean` | `Ceval.ml` | — | pending |

Import lines to add to `LCC.lean` (not edited by this wave):

```
import LCC.Cparser.Diagnostics
import LCC.Cparser.Machine
import LCC.Cparser.Env
import LCC.Cparser.Cutil
import LCC.Cparser.Ceval
```

(The doc is completed at the end of the wave; see the per-file sections
below.)
