# Linearizeaux CFG enumeration

`LCC.Backend.Linearizeaux` ports CompCert's `backend/Linearizeaux.ml`, the
heuristic basic-block enumerator used by the verified `Linearize` pass.

The join-point traversal is implemented as a finite worklist over the LTL
CFG. Basic-block construction retains the source-level `start_block`,
`start_blocks`, `in_block`, `do_instr_list`, and `next_in_block` helper
signatures, but delegates recursion to fuelled workers. The bound is derived
from the finite `PTree` code, including instruction and successor counts.
Malformed or cyclic input therefore terminates conservatively, while
well-formed CFGs follow the same visited-set and join-point decisions as the
OCaml implementation.

Verification: `lake env lean -DwarningAsError=true
LCC/Backend/Linearizeaux.lean` and the umbrella `LCC` build pass.
