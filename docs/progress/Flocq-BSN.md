# Flocq IEEE754/BinarySingleNaN — wave 1 (B2R + rounding correctness)

*Status date: 2026-08-30.  Continues docs/progress/Flocq-Calc.md §4
("Notes for the B2R/BinarySingleNaN wave").  Strategy: docs/flocq-strategy.md.*

New file: **`LCC/Flocq/Reals/BSN.lean`** (1,382 lines, 80 declarations).
Build:

```
~/.elan/bin/lake build LCC.Flocq.Reals.BSN
```

Green, with **no `sorry`, no `axiom`, no `native_decide`, no `bv_decide`**.

Import line for `LCC.lean` (NOT applied; add after
`import LCC.Flocq.Reals.CalcSqrt`):

```lean
import LCC.Flocq.Reals.BSN
```

Coq source of truth: `/home/degen2/lcc/flocq/IEEE754/BinarySingleNaN.v`
(+ `IEEE754/Binary.v` for the payload-carrying variants and
`/home/degen2/lcc/lib/IEEE754_extra.v` for `BofZ`).
**No changes were made to `LCC/Flocq/Binary.lean` or `LCC/Flocq/Round.lean`** —
the kernel had everything wave 1 needed.

## 1. What is proved (file order)

### §1 Format parameters (Coq: section `Binary` header)
`PrecGt0` / `PrecLtEmax` classes + the four concrete instances (24/128,
53/1024), `Prec_gt_0_of_PrecGt0`, `fexp_eq_FLT_exp` (`rfl`!), `fexp_valid`,
`fexp_monotone`, `emin_lt_emax`, `fexp_emax`.

### §2 Value functions (Coq: `SF2R`, `B2R`, `B2R_SF2B`, `SF2R_B2SF`)
`SF2R` (+4 `@[simp]` equations), `BinaryFloat.B2R` (+4), `SF2R_B2SF`,
`B2R_SF2B`.

### §3 `bounded` → `generic_format`
`canonical_canonical_mantissa`, `canonical_bounded`, `generic_format_B2R`,
`FLT_format_B2R`, `is_finite_strict_B2R`.

### §4 Injectivity
`bounded_iff`, `mag_F2R_digits2` (Lean-only helpers), `B2R_inj`,
`B2R_Bsign_inj`.

### §5 Range of bounded floats
`bounded_lt_emax`, `bounded_ge_emin`, `bounded_le_emax_minus_prec`,
`abs_B2R_lt_emax`, `abs_B2R_le_emax_minus_prec`, `abs_B2R_ge_emin`,
`bounded_canonical_lt_emax`.

### §6 `shr` vs. `truncate`
`shr_m_shr_record_of_loc`, `loc_of_shr_record_of_loc`,
`shr_record_of_loc_loc_of_shr_record`, `shr_1_eq`, `le_shr1_le`,
`loc_of_shr_1`, `inbetween_shr_1`, `inbetween_repeat_shr_1`, `inbetween_shr`,
`le_repeat_shr_1`, `le_shr_le`, **`shr_truncate`**, **`shr_fexp_truncate`**.

### §7 Rounding modes
`SpecFloat.is_finite` (Coq `is_finite_SF`, introduced in BinarySingleNaN.v
itself), `round_mode`, `valid_rnd_round_mode`, `le_choice_mode_le`,
`round_mode_choice_mode`, `is_nan_binary_overflow`, `binary_overflow_correct`,
`binary_fit_aux_correct`.

### §8 The centerpiece
`binary_round_aux_eq` (Lean-only equation form),
**`binary_round_aux_correct'`**, **`binary_round_aux_correct`**.

### §9 `shl_align` / `binary_round`
`toNat_shiftl_nat`, `shl_align_correct'`, `shl_align_correct`,
`snd_shl_align`, `shl_align_fexp_correct`, **`binary_round_correct`**,
`SpecFloat.not_nan_of_is_finite`, `is_nan_binary_round`.

### §10 `binary_normalize`
SF-level **`binary_normalize_correct`**, `is_nan_binary_normalize`;
then, at the payload level, `is_nan_B2SF`, `is_finite_SF_B2SF`, `sign_B2SF`,
`B2SF_binary_normalize`, **`BinaryFloat.binary_normalize_correct`**.

### §11 CompCert extra layer
**`BofZ_correct`** (CompCert `IEEE754_extra.BofZ_correct`).

## 2. Adaptations to the payload-carrying kernel

- **Coq's `B2R` splits into two.**  Coq has `BinarySingleNaN.binary_float`
  (payload-free, carries all the proofs) *and* `Binary.binary_float`
  (payload-carrying wrapper).  LCC has only the payload-carrying
  `BinaryFloat` plus the proof-free `SpecFloat` used by the computation
  pipeline.  So: `LCC.Flocq.SF2R : SpecFloat → ℝ` (Coq `SF2R radix2`) states
  every theorem about a *pipeline result* (`binary_round_aux`,
  `binary_fit_aux`, `binary_round`, SF-level `binary_normalize`), and
  `LCC.Flocq.BinaryFloat.B2R` (Coq `Binary.B2R`) states every theorem about an
  *argument* (`generic_format_B2R`, `abs_B2R_lt_emax`, `B2R_inj`, …).
- **`Zpos`.**  `Zpos m` is `((m.toNat : Nat) : Int)`; `Zpos (digits2_pos m)` is
  `((m.digits2.toNat : Nat) : Int)`.  The crossing to `Zdigits radix2` is
  `Zpos_digits2_pos` / `Zdigits_digits2` / `Zdigits2_Zdigits` (Digits.lean) —
  exactly the bridge Flocq-Calc.md §4.2 predicted.
- **Section hypotheses → classes.**  Coq's
  `Context (prec_gt_0_ : Prec_gt_0 prec) (prec_lt_emax_ : Prec_lt_emax prec emax)`
  becomes `PrecGt0 prec` / `PrecLtEmax prec emax` over the kernel's **`Nat`**
  parameters, with `Prec_gt_0_of_PrecGt0` bridging to FLT.lean's
  `Prec_gt_0 (prec : Int)`.  Concrete instances for 24/128 and 53/1024 are
  provided so every theorem is directly usable at binary32/binary64.
- **`fexp` is `FLT_exp` definitionally.**  `fexp_eq_FLT_exp` is `rfl`, so
  `FLT_exp_valid`/`FLT_exp_monotone` transport to `fexp prec emax` by defeq
  (`fexp_valid`, `fexp_monotone` are term-mode one-liners).
- **`B2R_SF2B`.**  LCC's `SF2B` re-checks the decidable `bounded` instead of
  transporting a proof, and takes the architecture's NaN handler; the
  hypothesis is `SpecFloat.valid_binary … = true`, and the `S754_nan` case
  materializes the handler's payload (value `0`, as in Coq).
- **`shr_1` on `Int.tdiv`/`Int.tmod`.**  The kernel writes `shr_1` with
  truncated division (Coq matches on the binary representation of `Z`);
  `shr_1_eq` converts to `/`/`%` on nonnegative mantissas — the only ones the
  pipeline produces — after which `omega` reasons about it natively.
  Coq's `shr_nat` is unnecessary: the kernel's `shr` is *already* defined by
  `Nat.repeat`, so `inbetween_shr` / `le_shr_le` induct on `n.toNat` directly.
- **`binary_normalize` is split.**  Coq's `binary_normalize` returns a
  `binary_float` (built by `SF2B` from `proj1 (binary_round_correct …)`).
  LCC has the SF-level `LCC.Flocq.binary_normalize` and the payload-level
  `BinaryFloat.binary_normalize`, which re-checks `bounded` and falls back to
  `+0` on two "unreachable" branches.  `B2SF_binary_normalize` discharges both
  fallbacks (they are exactly what Coq gets for free from `SF2B`), and
  `BinaryFloat.binary_normalize_correct` then transports the SF-level result
  through `SF2R_B2SF` / `is_finite_SF_B2SF` / `sign_B2SF`.
- **`BofZ_correct`.**  CompCert states the overflow branch with `B2FF`
  (`Binary.v`'s `full_float`); the kernel's `binary_overflow` produces a
  `SpecFloat`, so the branch is stated with `B2SF`.  `Z.ltb n 0` is
  `decide (n < 0)`.
- **Equation-passing style** throughout for Coq's `let '(m, e, l) := …`
  (matching CalcRound.lean's convention): `shr_truncate`, `inbetween_shr`,
  `shl_align_correct*`, `binary_round_aux_eq`.
- **`SpecFloat.is_finite`** is *new* in this file — Coq introduces
  `is_finite_SF` in BinarySingleNaN.v itself, so this is faithful, not a
  kernel change.

## 3. Proof notes worth keeping

- `binary_round_aux_correct'` follows Coq's proof step for step, but reorders
  it so that `truncate` is destructed *once* up front
  (`rcases htr : truncate radix2 (fexp prec emax) (mx, ex, lx)`) and the
  pipeline is rewritten through `binary_round_aux_eq`; this avoids Coq's
  `refine (_ (…))` continuation gymnastics entirely.
- The `0 ≤ mx` side condition that Coq discharges *last* (from
  `inbetween_float_bounds` + `Rabs_pos`) is needed *first* in Lean, because
  `shr_fexp_truncate` takes it as a hypothesis.  Same for `0 ≤ m1'`.
- `binary_round_aux_correct` (unprimed) is **derived** from the primed version
  via `cexp_inbetween_float` (Coq duplicates the whole 100-line proof).  The
  `x ≠ 0` hypothesis of the primed version comes for free from `0 < mx`.
- `mag 0 = 1` (vs. unspecified in Coq) never bit: every `mag` use in this file
  is under an explicit `≠ 0`/`0 <` hypothesis established beforehand.
- `linear_combination` is **not available** in this import chain; the
  `bpow`-scaling identities are done with `rw [← h]; ring`.
- `congr 1` on a `FlocqFloat` equality descends to the *record*, not the
  `Fnum` field — use a `have … : Fnum-level equation` + `rw` instead.

## 4. Frontier for wave 2

Everything below is untouched and appends after §11 (the file is structured so
that wave 2 only appends; §6 already contains `le_shr_le`, a Bplus
prerequisite):

- **`shr_limit`** (Coq BinarySingleNaN.v:1000) — the one §6 lemma *not* ported
  (its Coq proof is a 40-line nested `Pos.iter` induction).  It is used only by
  `Bplus_correct`, so wave 2 needs it first.
- `Bmult_correct_aux` / `Bmult_correct`;
- `Fplus_naive_correct`, `Bplus_correct`, `Bminus_correct`;
- `Bdiv_correct_aux` / `Bdiv_correct` and `Bsqrt_correct_aux` /
  `Bsqrt_correct` — these are the ones Flocq-Calc.md §2 identified as
  consuming exactly `Fdiv_core_correct` + `mag_div_F2R` and
  `Fsqrt_core_correct` + `mag_sqrt_F2R`, with the kernel-alignment bridges
  (`Zpower_of_nonneg`, `Zdigits2_Zdigits`,
  `Bracket.new_location_of_loc_Exact`, `Int.sqrt` defeq) already in place;
- `Bfma_correct`;
- `Bcompare_correct`, `Beqb/Bltb/Bleb_correct`, `erase_correct`,
  `B2R_Bopp`/`B2R_Babs` (all cheap, none needed by wave 1);
- the rest of CompCert `IEEE754_extra` (`ZofB_correct`, `ZofB_range_correct`,
  `Bconv_correct`, `BofZ` arithmetic laws).

All of these can quote `binary_round_aux_correct`, `binary_round_correct`,
`binary_normalize_correct` and `binary_overflow_correct` as-is.
