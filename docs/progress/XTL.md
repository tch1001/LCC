# XTL extended-basic-block transformation

`LCC.Backend.XTL` is the Lean port of CompCert's `backend/XTL.ml`. Its
generic `transform_basic_blocks` API remains unchanged for register
allocation clients.

The recursive chain from an extended-basic-block head through single-
predecessor successors is implemented by the private
`transform_block_fuel` worker. The public `transform_block` derives a bound
from the finite `PTree` code and passes it as fuel, removing the former
partial-definition escape while retaining the OCaml-shaped interface.

Verification: `lake env lean -DwarningAsError=true LCC/Backend/XTL.lean` and
the umbrella `LCC` build pass.
