# Register allocator (unverified oracle): XTL / Splitting / IRC / Regalloc

Port of CompCert's OCaml register allocator (`backend/XTL.ml`,
`Splitting.ml`, `IRC.ml`, `Regalloc.ml`), which is unverified glue in
CompCert too: its output is checked by the verified validator in
`LCC/Backend/Allocation.lean` (`RegallocOracle`).

Status (checkpoint, in progress):

| File | Status |
|---|---|
| `LCC/Backend/XTL.lean` | builds |
| `LCC/Backend/Splitting.lean` | builds |
| `LCC/Backend/IRC.lean` | builds |
| `LCC/Backend/Regalloc.lean` | todo |

IRC gotchas: inside `namespace LCC` the name `Float` is `LCC.Float`
(Flocq binary64), so spill costs use `_root_.Float`; `Array.setD` does
not exist (use `setIfInBounds`).
