# `LCC/Backend/Machregsnames.lean`

Ports `backend/Machregsnames.ml` and `.mli` into the standalone namespace
`LCC.Machregsnames`.

Implemented:

- `name_of_register`, returning the canonical display name for an x86 machine
  register;
- `register_by_name`, using the existing total x86 lookup after uppercasing
  the input;
- the internal inverse name table, derived from `LCC.register_names` with a
  persistent association list.

The association-list construction preserves the OCaml hash-table behavior:
because aliases are inserted in source order and looked up from the front,
the last alias wins (`EAX` rather than `RAX` for `AX`). No mutable global
state is introduced.

Verification: `lake env lean -DwarningAsError=true LCC/Backend/Machregsnames.lean`.

The module is standalone and does not modify `LCC.lean`, `PROGRESS.md`,
`README.md`, or existing agent files.
