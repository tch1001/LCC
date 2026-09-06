# `LCC/Debug/Debug.lean`

Ports the typed seam from `debug/Debug.ml`/`.mli`:

- the complete `Implem` callback record;
- the forwarding API used by backend debug hooks;
- explicit `StateT` implementation selection replacing the OCaml global
  implementation reference;
- the source default no-op implementation, including `exists_section = true`.

`DwarfTypes.debug_entries` is retained as an opaque typed boundary because the
DWARF data model itself is a separate unported source module. This preserves
the callback type without fabricating a debug-entry representation.

Verification:

- `lake build LCC.Debug.Debug`;
- strict warning-as-error compilation;
- forbidden-placeholder and whitespace checks.

The module is disjoint from the active frontend/backend work and does not
modify `LCC.lean`.
