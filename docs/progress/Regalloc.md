# Register allocator (unverified oracle): XTL / Splitting / IRC / Regalloc

Port of CompCert's OCaml register allocator (`backend/XTL.ml`,
`Splitting.ml`, `IRC.ml`, `Regalloc.ml`), which is unverified glue in
CompCert too: its output is checked by the verified validator in
`LCC/Backend/Allocation.lean` (`RegallocOracle`).

Status (checkpoint, in progress):

| File | Status |
|---|---|
| `LCC/Backend/XTL.lean` | builds |
| `LCC/Backend/Splitting.lean` | todo |
| `LCC/Backend/IRC.lean` | todo |
| `LCC/Backend/Regalloc.lean` | todo |
