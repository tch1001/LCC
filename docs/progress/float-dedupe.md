# Float-layer dedupe: shared `binary_round_aux_exact`, `from_parsed`/`exact_inverse`

Agent wave 2026-08-23 (PROGRESS.md queue items 3 and 4). Files touched:
`LCC/Flocq/FloatConv.lean`, `LCC/X86/ConstpropOpproof.lean`,
`LCC/Lib/Floats.lean`, `LCC/X86/SelectDiv.lean`. Full `lake build` green.

## 1. `binary_round_aux_exact` / `shr_fexp_exact` de-privatised

Removed `private` from the two lemmas in `LCC/Flocq/FloatConv.lean` (they keep
their location, so their public names are `LCC.Float32'.shr_fexp_exact` and
`LCC.Float32'.binary_round_aux_exact` — the whole FloatConv file lives in
`namespace Float32'` even though these two are generic over `{prec emax}`; a
future cleanup could rehome them, e.g. into `LCC.Flocq`). They now carry the
doc comments the ConstpropOpproof copies had.

The verbatim duplicates in `LCC/X86/ConstpropOpproof.lean` are deleted
(statements had NOT drifted — identical modulo the name of the private
`Zdigits2 (m.toNat) = m.digits2.toNat` helper used inside the proof, which
each file still has for its other lemmas: FloatConv's `Zdigits2_pos`,
ConstpropOpproof's `zdigits_pos` — the latter is still used by
`shr_fexp_shift`). ConstpropOpproof now has `import LCC.Flocq.FloatConv`; the
call site inside `namespace Float` is qualified as
`Float32'.binary_round_aux_exact`, the one inside `namespace Float32'` stays
unqualified.

## 2. `Floats.lean` TODOs at the old lines 519/735 closed

`LCC/Lib/Floats.lean` now has `import LCC.Lib.IEEE754_extra` and, mirroring
`lib/Floats.v`:

* `Float.from_parsed (base intPart : Pos) (expPart : Int) : Float :=
  Bparse base intPart expPart` (Coq: `Bparse 53 1024 __ __`; the format
  instantiation happens through the `Float = BinaryFloat 53 1024` return type);
* `Float.exact_inverse : Float → Option Float := Bexact_inverse`;
* the same pair for `Float32'` (24/128).

Both `TODO(flocq-strategy, Stage 2+)` comments are gone. Note the Lean
`Bexact_inverse` re-checks the decidable `bounded` where Coq discharges a
`Program` obligation; `IEEE754_extra.Bexact_inverse_total` proves the check
never fails, so the definitions agree (see
docs/progress/Constpropproof-IEEE754extra.md).

## 3. `SelectDiv.exact_inverse` now defers to the shared definition — APPLIED

`LCC/X86/SelectDiv.lean`'s `private def exact_inverse` kept its exact
signature (`{prec emax : Nat} → BinaryFloat prec emax → Option _`) but its
body is now just `Flocq.BinaryFloat.Bexact_inverse f`. The only observable
difference from the old inlined body is the mantissa constant:
`Pos.iterXO (prec - 1) .xH` vs the shared `Bexact_inverse_mantissa prec =
Pos.shiftl_nat .xH (prec - 1)` — the two recursions unfold to identical
constructor trees (`iterXO (n+1) xH = xO (iterXO n xH)`,
`shiftl_nat xH (n+1) = xO (shiftl_nat xH n)`), so at the two closed formats
SelectDiv uses (53/1024, 24/128) whnf produces the same literal and defeq
behaviour is unchanged. `LCC.X86.SelectDivproof` (192k, being edited by a
concurrent agent) currently contains no reference to `exact_inverse` at all
and rebuilt green after the swap, as did the full tree.

## Verification

    'LCC.ConstpropOpproof.make_mulfimm_correct_2' depends on axioms: [propext, Classical.choice, Quot.sound]
    'LCC.Float.from_parsed' depends on axioms: [propext, Quot.sound]
    'LCC.Float.exact_inverse' depends on axioms: [propext]
    'LCC.Float32'.from_parsed' depends on axioms: [propext, Quot.sound]
    'LCC.Float32'.exact_inverse' depends on axioms: [propext]
    'LCC.Float32'.binary_round_aux_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
    'LCC.Float32'.shr_fexp_exact' depends on axioms: [propext, Quot.sound]

No `sorry` / `axiom` / `native_decide` / `bv_decide` in any touched file.
Full `~/.elan/bin/lake build`: **Build completed successfully (144 jobs)**
(one pre-existing `linter.unusedSectionVars` note elsewhere in the tree, not
from these files).

## Gotchas for the next agent

* Because `LCC/Lib/Floats.lean` now imports `LCC.Lib.IEEE754_extra`, that
  module is finally in the root import graph (its own progress doc noted it
  was not wired into `LCC.lean`); anything importing Floats sees `Bparse`,
  `Bexact_inverse`, `Zlog2`, `pos_pow`, ….
* A stale-olean race with parallel agents made one `lake build` fail spuriously
  (missing `ValueDomain.olean`); an immediate retry succeeded. Retry before
  debugging.
* The shared scratchpad is used by sibling agents — uniquely-named scratch
  files only.
