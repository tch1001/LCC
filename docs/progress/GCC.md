# GCC compatibility table port

`LCC.Cparser.GCC` ports `cparser/GCC.ml` as immutable Lean data over the
verified C AST types.

Completed:

- the `__builtin_va_list` typedef;
- all 136 CompCert GCC builtin function signatures, including variadic flags
  and target-dependent `size_t` arguments;
- all 33 GCC 5 compatibility attributes and their `Cutil.attribute_class`
  classifications.

The module remains standalone until the active `Elab`/`C2C` integration wave
connects builtin initialization and target-specific builtin tables.
