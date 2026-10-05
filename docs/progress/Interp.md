# `LCC/Driver/Interp.lean` (`LCC.Interp`)

Ports the executable, source-level interpreter boundary from
`driver/Interp.ml`.

Covered behavior:

- source-compatible event and event-value rendering, including pointer offsets;
- signed `Ptrofs` offsets are rendered with `I64.signed` (while memory replay
  retains unsigned offsets), matching `camlint_of_coqint` in `Interp.ml`;
- conversion of C values to observable external-call arguments at both the
  full `Csem.genv` and symbol-only `Cexec.ExternalRunner` boundaries,
  including pointers to static globals;
- total, explicitly bounded extraction of NUL-terminated byte strings from
  CompCert memory, with focused guards for success, fuel exhaustion, and
  invalid byte values;
- pure parsing of the source interpreter's C99 `printf` conversion grammar,
  with executable integer, character, bounded string, pointer, `%g`/`%G`,
  width, flag, and precision handling; the source's exact length/argument
  dispatch and diagnostic spellings are preserved, and its intentionally raw
  string/pointer branches ignore numeric formatting flags just like OCaml;
  unsupported floating presentations remain visible as
  `<unrecognized format>` pending their exact decimal/hex rendering slice;
- pure `printf` external-call emulation returning both emitted text and the
  `World × Trace × Val × Mem` semantic result, plus its ready-to-use
  `Cexec.ExternalRunner` projection and the source-faithful rejecting inline-
  assembly runner;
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
module keeps actual `printf` output and process termination at the driver
callback/IO boundary.  Its pure formatter, memory-string reader, and
symbol-environment argument conversion are wired into the external runner;
the IO driver only needs to emit `ExternalCallResult.output`.  No `sorry`,
`axiom`, or native decision shortcut is used.

Verification:

- `lake env lean -DwarningAsError=true LCC/Driver/Interp.lean`
- focused kernel-evaluated rendering and external-argument guards

The negative-offset guards cover the signed rendering contract (`-1` remains
`-1` rather than becoming the 64-bit unsigned representation).

This module is standalone and does not modify the active frontend elaborator,
register allocator, assembly printer, or shared `LCC.lean` import list.
