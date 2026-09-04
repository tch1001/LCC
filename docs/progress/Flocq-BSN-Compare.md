# Flocq IEEE754/BinarySingleNaN — wave 2, non-rounding operations

*Status date: 2026-09-04.  Continues docs/progress/Flocq-BSN.md (wave 1).
Sibling wave-2 files (other agents): `BSN_Arith.lean`, `BSN_DivSqrt.lean`,
`Lib/IEEE754_extra_reals.lean`.*

New file: **`LCC/Flocq/Reals/BSN_Compare.lean`** (734 lines, 43 declarations).
Build:

```
~/.elan/bin/lake build LCC.Flocq.Reals.BSN_Compare
```

Green, **zero warnings**, with **no `sorry`, no `axiom`, no `native_decide`,
no `bv_decide`, no TODOs**.

Import line for `LCC.lean` (NOT applied; add after `import LCC.Flocq.Reals.BSN`):

```lean
import LCC.Flocq.Reals.BSN_Compare
```

Imports: `LCC.Flocq.Reals.BSN` and `LCC.Flocq.Reals.Operations`.
No existing file was edited (kernel files stay Mathlib-free).

Coq source of truth: `/home/degen2/lcc/flocq/IEEE754/BinarySingleNaN.v`
(+ `IEEE754/Binary.v` for the payload-carrying wrappers).

## 1. What is proved (file order, with Coq line refs)

### §0 Kernel-side bridges (Lean-only; kernel is Mathlib-free so they live here)
- `LCC.Pos.compareCont_toNat` — `Pos.compareCont r p q` is the comparison of
  `p.toNat`/`q.toNat` with `r` on a tie (Coq `Pos.compare_cont_spec`).
- `Pos_compareCont_eq_Zcompare` — `Pos.compareCont .eq p q = Zcompare (Zpos p) (Zpos q)`
  (Coq `Pos2Z.inj_compare`).  This is the only non-trivial bridge the
  comparison theorems need.
- `BinaryFloat.B2R_build_nan`, `is_finite_strict_build_nan`,
  `not_nan_of_is_finite`, `B2SF_SF2B` (the kernel's `SF2B` decodes a valid,
  non-NaN `SpecFloat` on the nose — the LCC counterpart of Coq's
  `B2SF_SF2B`, restricted to what the re-checking `SF2B` can decode).

### §1 Opposite / absolute value (Coq l.450–530)
- `B2R_Bopp` (l.460), `is_finite_strict_Bopp` (l.483),
  `B2R_Babs` (l.505), `is_nan_Babs` (l.513), `is_finite_strict_Babs` (l.527).
- Already in the kernel (LCC/Flocq/Binary.lean), not duplicated:
  `Bopp_involutive`, `Bsign_Bopp`, `is_finite_Bopp`, `is_nan_Bopp`,
  `Bsign_Babs`, `is_finite_Babs`, `Babs_idempotent`, `Babs_Bopp`.

### §2 Comparison (Coq l.555–680)
- `F2R_lt_of_bounded_exp_lt` (Coq's inner assertion `Hb`),
  `Rcompare_F2R_bounded` (Coq's `Hc`),
  **`Bcompare_correct`** (l.562): `Bcompare f1 f2 = some (Rcompare f1.B2R f2.B2R)`
  for finite `f1 f2` — no `PrecGt0`/`PrecLtEmax` needed (only
  `Monotone_exp (fexp prec emax)`, which is unconditional).
- `Bcompare_swap` (l.614) was already in the kernel (stated with
  `Option.map Ordering.swap`); `Bcompare_swap'` restates it in Coq's
  `match … with Some c => Some (CompOpp c) | None => None` shape.
- `Beqb` / `Bltb` / `Bleb` (defined here exactly as stdlib `SFeqb`/`SFltb`/
  `SFleb` over `Bcompare`, l.628/652/666), `Beqb_correct` (l.630),
  `Beqb_refl` (l.641), `Bltb_correct` (l.654), `Bleb_correct` (l.668).

### §3 Fused multiply-add (Coq BinarySingleNaN.v l.2088–2205, Binary.v l.1123–1157)
- `Bfma_szero` (Binary.v l.1123, payload-level: `SFfma_szero m x.B2SF y.B2SF z.B2SF`).
- `Fplus_eq_Operations` — the kernel's `Int × Int` `Fplus` (Round.lean) *is*
  `Operations.Fplus radix2` (Operations.lean); `F2R_Fplus_Fmult`, `F2R_Fmult`.
- `SF2B_binary_normalize` — `SF2B nan (Flocq.binary_normalize …) =
  BinaryFloat.binary_normalize …` (both fallbacks unreachable; uses wave 1's
  `binary_normalize_correct` + `is_nan_binary_normalize`).
- `Bfma_correct_binorm` (Coq's inner `BINORM`), **`Bfma_correct`**
  (Binary.v l.1129 = BinarySingleNaN.v l.2139).

### §4 A few values (Coq l.2721–2830)
- `Bone` (l.2723), `B2SF_Bone` (ties it to Coq's literal definition),
  `generic_format_1`, `Bone_spec`, `Bone_correct` (l.2725),
  `is_finite_strict_Bone` (l.2745), `is_nan_Bone` (l.2753),
  `is_finite_Bone` (l.2761), `Bsign_Bone` (l.2768).
- `Bmax_float_proof` (l.2782), `Bmax_float` (l.2816), `B2SF_Bmax_float`
  (= `binary_overflow prec emax .mode_ZR false`, `rfl`).
- `Bnormfr_mantissa` (l.2822), `Bnormfr_mantissa_correct` (l.2824).

## 2. Dropped / not applicable

- **`erase` / `erase_correct`** (l.425/436): *not applicable*.  The kernel has
  no `erase`; in Coq it only exists to rebuild the `bounded` proof term with
  `eq_refl`, which Lean's definitional proof irrelevance makes a no-op.
- **Not needed by CompCert, unported** (by assignment): `Bnearbyint*`,
  `Btrunc`, `Bldexp*`, `Bfrexp*`, `Bulp*`, `Bsucc*`, `Bpred*`.
- Nothing else was dropped: every theorem in scope is fully proved.

## 3. Adaptations (on top of Flocq-BSN.md §2)

- **`Bcompare` shape.**  The kernel's `Bcompare` is stdlib `SFcompare`
  inlined on `BinaryFloat`, with `Pos.compare_cont Eq` for the equal-exponent
  case and the kernel's `Zcompare` for exponents.  The proof therefore goes
  through `Pos_compareCont_eq_Zcompare` + `Zcompare_antisym` (kernel) +
  `Zcompare_eq_lt/_gt` (Bracket.lean, iff form — **do not** re-declare them,
  the names are taken) + `Rcompare_F2R`/`Rcompare_opp` (reals side).
- **`Beqb`/`Bltb`/`Bleb`** are new defs in this file (namespace
  `LCC.Flocq.BinaryFloat`), one-liners over `Bcompare` exactly as stdlib
  `SFeqb`/`SFltb`/`SFleb`.  CompCert's `Floats.v` uses `Bcompare` directly
  (`cmp_of_comparison`), so nothing downstream depends on these names yet.
- **`Bfma_correct`** is stated at the payload level (Coq `Binary.Bfma_correct`),
  with Coq's `let res := …` inlined and the overflow branch stated with
  `B2SF` instead of `B2FF` (same convention as wave 1's `BofZ_correct`).
  The proof mirrors Coq's: `ADDZERO` (one factor zero ⇒ result is `z`, or
  `B754_zero (Bfma_szero …)`) + `BINORM` (three `binary_normalize` calls).
  The kernel's `SFfma` is definitionally `binary_normalize` applied to the
  projections of `Fmult`/`Fplus (Fmult …)`, so each of the three
  `binary_normalize` cases is discharged by a `have hsf : Bfma … = SF2B _
  (binary_normalize … (Fplus …).1 (Fplus …).2 …) := rfl`.
- **`Bone := BofZ 1`.**  Coq: `SF2B _ (proj1 (binary_round_correct mode_NE
  false 1 0))`.  The kernel has no proof-carrying `SF2B`, but `BofZ 1 =
  BinaryFloat.binary_normalize mode_NE 1 0 false`, whose positive branch is
  `binary_round mode_NE false 1 0` — `B2SF_Bone` checks this equality, so
  the two definitions agree on the nose.  `Bone_correct` then falls out of
  wave 1's `BofZ_correct` + `round_generic` on `generic_format_1`
  (`generic_format_bpow` at exponent `0`).
- **`Bmax_float`** is the constructor `B754_finite false (Pos.ofNat2 (2^prec-1))
  (emax - prec) Bmax_float_proof` (Coq's `SF2B _ Bmax_float_proof`);
  the mantissa is written as the kernel's `binary_overflow` writes it
  (`Pos.ofNat2 (2 ^ prec - 1)` for Coq's `shift_pos (Z.to_pos prec) 1 - 1`),
  and `Bmax_float_proof` is literally the finite branch of wave 1's
  `binary_overflow_correct` at `mode_ZR`.  Both take
  `[PrecGt0 prec] [PrecLtEmax prec emax]` (instance arguments on a `def`).
- **`Bnormfr_mantissa`** returns a `Nat` (`m.toNat` / `0`) for Coq's `N`
  (`N.pos m` / `N0`).  Its hypothesis is `(1:ℝ)/2 ≤ |B2R x| ∧ |B2R x| < 1`;
  the proof uses `mag_unique_pos` with `bpow radix2 (0-1) = 1/2` (`norm_num`)
  and `mag_F2R_digits2` (BSN.lean).  Note that `omega` needs
  `Pos.toNat_pos m.digits2` in context — Coq gets `0 < Z.pos _` for free.

## 4. Gotchas for the next agent

- `Zcompare_eq_lt`, `Zcompare_eq_eq`, `Zcompare_eq_gt` exist in
  `LCC/Flocq/Reals/Bracket.lean` as **iffs** (`Zcompare x y = .lt ↔ x < y`);
  use `.mpr`.
- `SF2B_B2SF` (Round.lean) takes an `is_nan x = false` proof as its third
  argument — pass the constructor explicitly (`SF2B_B2SF _ (.B754_finite s m e h) rfl`)
  or unification cannot see through the `rfl`.
- Don't `show` a goal that mentions an unfolded `Flocq.binary_normalize`
  applied to literals: the defeq check timed out (200k heartbeats).
  `unfold` + `rw [if_neg, if_pos]` is instant.  `Pos.ofNat2 1 = .xH` is
  `unfold Pos.ofNat2; rfl` (well-founded recursion; plain `rfl`/`decide` may not).
- `Bcompare` reduces by `rfl` on any pair of *constructors* once the signs
  are `cases`'d (the kernel's `Bcompare_swap` proof relies on the same); for
  the finite/finite case use `simp only [Bcompare]` then `cases s1 <;> cases s2`.
- `cond_Zopp false m` is cleared by `simp only [cond_Zopp, Bool.false_eq_true,
  ↓reduceIte]`; `cond_Ropp` likewise with `↓reduceIte`.
- The `Bfma_correct` `hsf : … := rfl` equations are the only place the file
  depends on the exact `let`-structure of the kernel's `SFfma`; if `SFfma`
  is ever restated, those two `rfl`s are what to fix.

## 5. `#print axioms`

```
'LCC.Pos.compareCont_toNat' depends on axioms: [propext, Quot.sound]
'LCC.Flocq.Pos_compareCont_eq_Zcompare' depends on axioms: [propext, Classical.choice, Quot.sound]
'LCC.Flocq.BinaryFloat.B2R_Bopp' depends on axioms: [propext, Classical.choice, Quot.sound]
'LCC.Flocq.BinaryFloat.is_finite_strict_Bopp' depends on axioms: [propext]
'LCC.Flocq.BinaryFloat.B2R_Babs' depends on axioms: [propext, Classical.choice, Quot.sound]
'LCC.Flocq.BinaryFloat.is_nan_Babs' depends on axioms: [propext]
'LCC.Flocq.BinaryFloat.is_finite_strict_Babs' depends on axioms: [propext]
'LCC.Flocq.BinaryFloat.Bcompare_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'LCC.Flocq.BinaryFloat.Bcompare_swap'' depends on axioms: [propext, Quot.sound]
'LCC.Flocq.BinaryFloat.Beqb_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'LCC.Flocq.BinaryFloat.Beqb_refl' depends on axioms: [propext]
'LCC.Flocq.BinaryFloat.Bltb_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'LCC.Flocq.BinaryFloat.Bleb_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'LCC.Flocq.BinaryFloat.Fplus_eq_Operations' depends on axioms: [propext, Classical.choice, Quot.sound]
'LCC.Flocq.BinaryFloat.SF2B_binary_normalize' depends on axioms: [propext, Classical.choice, Quot.sound]
'LCC.Flocq.BinaryFloat.Bfma_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'LCC.Flocq.BinaryFloat.generic_format_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'LCC.Flocq.BinaryFloat.Bone_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'LCC.Flocq.BinaryFloat.is_finite_strict_Bone' depends on axioms: [propext, Classical.choice, Quot.sound]
'LCC.Flocq.BinaryFloat.is_nan_Bone' depends on axioms: [propext, Classical.choice, Quot.sound]
'LCC.Flocq.BinaryFloat.is_finite_Bone' depends on axioms: [propext, Classical.choice, Quot.sound]
'LCC.Flocq.BinaryFloat.Bsign_Bone' depends on axioms: [propext, Classical.choice, Quot.sound]
'LCC.Flocq.BinaryFloat.Bmax_float_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
'LCC.Flocq.BinaryFloat.B2SF_Bmax_float' depends on axioms: [propext, Classical.choice, Quot.sound]
'LCC.Flocq.BinaryFloat.Bnormfr_mantissa_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'LCC.Flocq.BinaryFloat.B2SF_Bone' depends on axioms: [propext, Classical.choice, Quot.sound]
```

(Obtained with a scratch file `import LCC.Flocq.Reals.BSN_Compare` +
`#print axioms …`, run via `lake env lean`; the scratch file is not in the repo.)
