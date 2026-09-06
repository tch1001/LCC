# Json helper port

`LCC.Backend.Json` ports the formatter-independent helpers from
`backend/Json.ml`:

- JSON strings, booleans, integers, options, objects, members, and arrays;
- CompCert integer/float bit-pattern and atom helpers;
- the generated-integer counter, represented as an explicit `StateM` rather
  than a mutable OCaml reference.

The source's intentionally minimal string escaping behavior is preserved.
The module is unverified serialization glue and has no filesystem effects.
