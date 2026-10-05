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
  with executable integer, character, bounded string, pointer, and exact
  `%f`/`%e`/`%E`/`%g`/`%G`/`%a` formatting. Floating conversion uses natural
  arithmetic and half-even rounding, including signed zero, subnormals,
  special values, alternate forms, precision, and sign/width/zero padding;
  the source's exact length/argument dispatch and diagnostic spellings are
  preserved, its intentionally raw string/pointer branches ignore numeric
  formatting flags just like OCaml, and `%A` remains source-faithfully
  unrecognized;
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
- source-faithful recursive stuck-subexpression diagnostics;
- output-preserving external-call attempts, including `printf` bytes emitted
  before argument-to-event conversion makes a semantic call stuck;
- bounded `First`/`Random` single-path execution reports containing selected
  rules, traces, successor states, worlds, output, termination/stuck/fuel
  status, and detailed preparation errors;
- executable preparation using the verified C semantics' initial-state
  constructor. `printf` return values count UTF-8 bytes exactly as OCaml's
  `String.length`, including non-ASCII output.

OCaml's process-global `trace`, `mode`, formatter, and recursive world are
represented by explicit `Config`, `Mode`, `World`, and result values. The
module keeps actual `printf` output and process termination at the driver
callback/IO boundary.  Its pure formatter, memory-string reader, and
symbol-environment argument conversion are wired into the external runner;
the IO driver only needs to emit `ExternalCallResult.output`.  No `sorry`,
`axiom`, or native decision shortcut is used.

Verification:

- `lake env lean -DwarningAsError=true LCC/Driver/Interp.lean`
- `lake build LCC.Driver.Interp`
- focused kernel-evaluated rendering and external-argument guards

A 693-case floating-format differential corpus matched OCaml 4.07.1's
`caml_format_float` byte-for-byte across finite values, zeros, subnormals,
infinities/NaNs, ties, alternate forms, precision, and padding.

The negative-offset guards cover the signed rendering contract (`-1` remains
`-1` rather than becoming the 64-bit unsigned representation).

`Mode.All` remains explicit rather than pretending to have source parity:
CompCert structurally deduplicates states, while proof-carrying Lean memories
do not yet have a verified executable equality. `explore_all_fuel` therefore
keeps every state and an explicit bound; `execute_fuel` reports
`unsupportedAllMode` until that comparator is supplied.

This module is standalone and does not modify the active frontend elaborator,
register allocator, assembly printer, or shared `LCC.lean` import list.
