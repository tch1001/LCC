# Post-parity driver verification

## 2026-12-14 — pure driver paths

* `LCC.Driver.FrontendHookProof` factors successful `FrontendHook.run` into
  the original string check, parse, elaboration in the exact builtin environment,
  cleanup-event replay, debug-aware C-to-C passes, both diagnostic checkpoints
  with zero errors, and conversion with the resulting Unblock events. This is
  a data-flow theorem. It leaves the meaning of each intermediate to the
  corresponding language proofs.
* `LCC.Driver.PipelineProof` specializes compiler simulation to
  `Pipeline.compile_csyntaxTrace`, for all concrete flags, atom tables,
  relocation and inlining policies, and allocator configurations. The only
  remaining typeclass parameter is the external-call semantics. The proof
  uses classical decisions for the two existing strategy propositions locally.
  If all source behaviors are a given silent termination, every behavior of
  this pre-expansion Asm has that same result.
* `Pipeline.compile_csyntax_ok` connects the String result of the pure driver to
  the simulated program, successful expansion, and the exact renderer.
  `finish_translation_ok` splits both rendering paths, including the debug
  expansion state and source list. These facts confer no semantic guarantee
  on assembly strings, binary code or DWARF.
* `lake build LCC.Driver.Pipeline LCC.Driver.PipelineProof LCC.Driver.FrontendHookProof LCC`
  and `lake env lean tests/PipelineProof.lean` pass. All five public checks
  report exactly `[propext, Classical.choice, Quot.sound]`. Both proof modules
  are root imports, outside the original five-theorem closure.
* Next prove equal compiler results through profiling, including the alternate
  allocator and `-dalloctrace`. Then relate normal IO returns to the actual
  front-end result and assembly emission. Filesystem, OS, external tool,
  runtime and hardware fidelity are separate obligations.
