# `LCC/Driver/Interp.lean` (`LCC.Interp`)

Ports the executable, source-level interpreter boundary from
`driver/Interp.ml`.

Covered behavior:

- source-compatible event and event-value rendering, including pointer offsets;
- signed `Ptrofs` offsets are rendered with `I64.signed` (while memory replay
  retains unsigned offsets), matching `camlint_of_coqint` in `Interp.ml`;
- conversion of C values to observable external-call arguments;
- the interpreter world program, with volatile globals made writable and other
  global initializers cleared;
- the `main` entry-point adapters for `int main(void)`, hosted two-argument
  `main`, and no-argument entry functions;
- explicit world construction and trace replay;
- a non-exiting `Cexec` step adapter returning termination, stuck behavior, or
  world-updated successors;
- executable preparation using the verified C semantics' initial-state
  constructor.

OCaml's process-global `trace`, `mode`, formatter, and recursive world are
represented by explicit `Config`, `Mode`, `World`, and result values. The
module deliberately leaves external `printf` policy and process termination
to the driver callback/IO boundary; no `sorry`, `axiom`, or native decision
shortcut is used.

Verification:

- `lake env lean -DwarningAsError=true LCC/Driver/Interp.lean`
- focused kernel-evaluated rendering and external-argument guards

The negative-offset guards cover the signed rendering contract (`-1` remains
`-1` rather than becoming the 64-bit unsigned representation).

This module is standalone and does not modify the active frontend elaborator,
register allocator, assembly printer, or shared `LCC.lean` import list.
