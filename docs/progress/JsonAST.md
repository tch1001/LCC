# `LCC/Backend/JsonAST.lean`

Ports `backend/JsonAST.ml` as a pure serializer for CompCert's assembly JSON
dump. Section names, initialized-data values, variables, functions, compile
metadata, architecture selection, and mnemonic lists are preserved. The
driver and C2C inputs that were OCaml globals are explicit in `JsonAST.Config`:
the atom printer, atom table, target/system options, working directory, and
argv.

The x86 assembly program type supplies `Unit` for global-variable payloads, so
the port serializes `Asm.program` without inventing a C type. Filesystem output
remains the caller's responsibility, keeping this layer pure.

Verification:

- `lake build LCC.Backend.JsonAST`
- `lake env lean -DwarningAsError=true LCC/Backend/JsonAST.lean`
- focused `#guard` checks for mnemonic joining and top-level JSON fields
