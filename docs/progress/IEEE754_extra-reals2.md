# CompCert `lib/IEEE754_extra.v` — wave 3 (arithmetic-dependent remainder)

*Status date: 2026-09-05.  Continues docs/progress/IEEE754_extra-reals.md
(wave 2), consuming docs/progress/Flocq-BSN-Arith.md, Flocq-BSN-DivSqrt.md
and Flocq-BSN-Compare.md.  Sibling of the same wave (other agent):
`LCC/Flocq/Reals/Round_odd.lean` + `LCC/Lib/IEEE754_extra_odd.lean`.*

New file: **`LCC/Lib/IEEE754_extra_reals2.lean`** (655 lines, 21 theorems:
9 CompCert theorems + 12 private helpers).
Build:

```
~/.elan/bin/lake build LCC.Lib.IEEE754_extra_reals2
```

Green, **zero warnings**, with **no `sorry`, no `axiom`, no `native_decide`,
no `bv_decide`, no TODOs** — every item of the assignment is fully proved.

Import line for `LCC.lean` (NOT applied; add after
`import LCC.Lib.IEEE754_extra_reals`):

```lean
import LCC.Lib.IEEE754_extra_reals2
```

Imports: `LCC.Lib.IEEE754_extra_reals`, `LCC.Flocq.Reals.BSN_Arith`,
`LCC.Flocq.Reals.BSN_DivSqrt`, `LCC.Flocq.Reals.BSN_Compare`.
Coq source of truth: `/home/degen2/lcc/lib/IEEE754_extra.v`
(+ `/home/degen2/lcc/flocq/Prop/Sterbenz.v` for the private Sterbenz port).
**No existing file was edited.**

## 1. What is proved (file order, with Coq line refs)

### §0 Private bridges
- `bpow2_natCast` (copy of the wave-2 private lemma).
- `generic_format_plus` (Sterbenz.v:38), `generic_format_plus_weak`
  (Sterbenz.v:96), `sterbenz_aux` (Sterbenz.v:122) — private, generic in
  `beta`/`fexp` under `[Valid_exp fexp] [Monotone_exp fexp]`, proofs follow
  Coq's line by line (`generic_format_F2R'` + `Operations.F2R_plus` /
  `Fexp_Fplus` + `mag_le_bpow`; the boundary case via
  `generic_format_abs_inv` + `generic_format_bpow` + `mag_generic_gt`).
  Flocq's `Prop/Sterbenz.v` has no LCC port; these are the first copies.
- `BinaryFloat.B2SF_inj_of_not_nan` (copy of wave 2's private lemma; Coq's
  `B2FF_inj`), `not_nan_of_B2SF_overflow` (Lean-only: the non-NaN side of
  every overflow branch, from `is_nan_binary_overflow`),
  `eq_BofZ_of_spec` (Lean-only: a float satisfying the `BofZ_correct`
  specification of `n` *is* `BofZ n` — the shared closing step of all four
  `BofZ_*` theorems), `xor_decide_lt_mul` (Coq's inline `SIGN` assertions),
  `Bmult_eq_BofZ_of_spec` (`eq_BofZ_of_spec` in the shape `Bmult_correct`
  produces: `is_finite = (true && true)`, sign under `is_nan = false →`).

### §1 Commutation of `BofZ` with `+`, `-`, `*` (namespace `BinaryFloat`)
| Lean | Coq | Notes |
|---|---|---|
| **`BofZ_plus`** | l.300 | `Bplus plus_nan .mode_NE (BofZ p) (BofZ q) = BofZ (p + q)` under `integer_representable p/q` |
| **`BofZ_minus`** | l.331 | idem with `Bminus` / `p - q` |
| **`BofZ_mult`** | l.365 | idem with `Bmult` / `p * q`, extra `0 < q` |
| **`BofZ_mult_of_pos_left`** | derived | symmetric positive-factor corollary via `Bmult_commut` |
| **`BofZ_mult_2p`** | l.412 | `Bmult mult_nan .mode_NE (BofZ x) (BofZ (2^p)) = BofZ (x * 2^p)`; `p : Nat` (Coq `0 <= p`), `(p : Int) ≤ emax - 1` |

### §2 `ZofB` and subtraction
| Lean | Coq | Notes |
|---|---|---|
| **`ZofB_minus`** | l.797 | needs `sterbenz_aux` (above) for Coq's `EXACT` |
| **`ZofB_range_minus`** | l.872 | `ZofB_range_inversion` + `ZofB_minus` + `ZofB_range_intro` |

### §3 Algebraic identities
| Lean | Coq | Notes |
|---|---|---|
| **`Bmult2_Bplus`** | l.919 | `Bplus plus_nan m f f = Bmult mult_nan m f (BofZ 2)` with CompCert's `NAN` compatibility hypothesis |
| **`Bdiv_mult_inverse`** | l.1037 | `Bdiv div_nan m x y = Bmult mult_nan m x z` when `Bexact_inverse y = some z`, with CompCert's `NAN` hypothesis |

### §4 Change of format and comparison
- `Bcompare_nan_l` / `Bcompare_nan_r` (Lean-only, private: `Bcompare` of a
  NaN is `none`), `Bconv_widen_finite_shape` (Lean-only, private: widening
  `B754_finite s …` yields `B754_finite s _ _ _` — the constructor-level
  reading of `Bconv_widen_exact`, replacing Coq's `now destruct
  binary_normalize`),
- **`Bcompare_Bconv_widen`** (l.1430): `Bcompare (Bconv conv_nan m x)
  (Bconv conv_nan m y) = Bcompare x y` for `prec1 ≤ prec2`, `emax1 ≤ emax2`
  (Coq: `prec2 >= prec1`, `emax2 >= emax1`), under `[PrecGt0 prec1]
  [PrecGt0 prec2] [PrecLtEmax prec2 emax2]` (what `Bconv_widen_exact` needs).

## 2. Dropped

Nothing.  Every assigned theorem is fully proved.

## 3. Still missing from `IEEE754_extra.v` after this file

`grep -o "^\(Theorem\|Lemma\|Remark\|Definition\|Program Definition\|Fixpoint\) …"`
on the `.v` file against `^theorem|^def` on the union of
`LCC/Lib/IEEE754_extra.lean`, `IEEE754_extra_reals.lean`,
`IEEE754_extra_reals2.lean`, `LCC/Flocq/Reals/BSN*.lean`,
`LCC/Flocq/Round.lean`, `LCC/Flocq/Binary.lean` leaves exactly the
Round_odd family, which the sibling agent is porting in
`LCC/Flocq/Reals/Round_odd.lean` + `LCC/Lib/IEEE754_extra_odd.lean`:

- `round_odd_flt` (l.492)
- `round_odd_fix` (l.507)
- `Zrnd_odd_int` (l.546)
- `BofZ_round_odd` (l.610)

Nothing else from `IEEE754_extra.v` is missing.

## 4. Adaptations / proof notes

- **Statement shapes.**  All theorems are stated against the kernel's
  `Bplus`/`Bminus`/`Bmult`/`Bdiv`/`BofZ`/`ZofB`/`ZofB_range`/`Bconv`/
  `Bexact_inverse` (`LCC/Flocq/Round.lean`, `Lib/IEEE754_extra.lean`), with
  the NaN handler passed exactly as the `*_correct` theorems take it.
  `integer_representable`, `PrecGt0`/`PrecLtEmax` and the `Nat`-exponent
  conventions are wave 2's.
- **Closing overflow branches.**  Coq closes them with `B2FF_inj`; here the
  `*_correct` theorems give `B2SF (…) = binary_overflow …` on both sides, so
  `B2SF_inj_of_not_nan` needs one side to be non-NaN, which
  `not_nan_of_B2SF_overflow` extracts from the very same equation
  (`is_nan_B2SF` + `is_nan_binary_overflow`).
- **`BofZ_plus`/`BofZ_minus` sign match.**  `Bplus_correct`'s sign clause is
  `match Rcompare (p + q) 0 with | .eq => (match .mode_NE with | .mode_DN => … | _ => p<?0 && q<?0) …`;
  after `Rcompare_IZR` + `unfold Zcompare` a `by_cases` on `p + q < 0` /
  `p + q = 0` reduces it; the inner `match .mode_NE …` is closed by `show`
  (it reduces by `rfl`).  The overflow branch's `decide (p < 0) = decide
  (q < 0)` (resp. `= !decide (q < 0)`) is turned into `p<0 ↔ q<0` with
  `of_decide_eq_true`/`of_decide_eq_false` (resp. by `rw` + `Bool.noConfusion`).
- **`BofZ_mult_2p`.**  Coq's `H3` (`cexp (x * 2^p) = cexp x + p`) is
  `mag_mult_bpow` + `mag_ge_bpow` (for `prec + 1 ≤ mag x`) + `omega` after
  `unfold fexp emin`.  Coq's `H4` (`round x * 2^p = round (x * 2^p)`) needs
  `unfold round scaled_mantissa` **then** `rw [H3, hcast, h2pR, neg_add,
  bpow_plus]`, **then** `unfold F2R; simp only` and only then the second
  `bpow_plus` — the exponent sum sits inside `Fexp` and is invisible to `rw`
  until `F2R` is unfolded (first build failure).
- **`ZofB_minus`.**  `sterbenz_aux radix2 (fexp prec emax) …` finds the
  `Valid_exp`/`Monotone_exp` instances `fexp_valid`/`fexp_monotone`
  (BSN.lean) automatically.  The no-overflow bound `|B2R f - q| < bpow emax`
  is `abs_lt` + `linarith` from `q ≤ 2^prec = bpow prec < bpow emax`.
  Coq's `Ztrunc_floor` twice + `Zfloor_minus` closes the final `congr 1`.
- **`Bmult2_Bplus`, non-finite `f`.**  For `f = B754_infinity s` the goal is
  closed by `rfl` after materialising `BofZ 2` as `B754_finite false _ _ _`
  (`revert A B C; generalize BofZ 2 = g; cases g`: the zero case is
  refuted by `A : 0 = 2` via `norm_num`) **and** `cases s` — `SFadd` on two
  infinities tests `sx == sy`, which does not reduce on a variable.  For
  `f = B754_nan …`: `unfold Bplus Bmult; rw [NAN _ _ rfl B]; show …; rw
  [SFadd_nan_l, SFmul_nan_l]`.
- **`Bdiv_mult_inverse`, non-finite `x`.**  Don't `subst` the sign equation
  `sz = sy` before the NaN case: `NAN` must be applied with all three floats
  given explicitly (`NAN (B754_nan …) (B754_finite sy …) (B754_finite sz …)
  rfl rfl rfl`), and after `subst` the surviving variable name is not the one
  you expect.  `subst` only in the infinity case, where `rfl` then closes
  `SFdiv`/`SFmul` on `S754_infinity × S754_finite`.
- **`Bcompare_Bconv_widen`.**  `Bcompare_correct` (BSN_Compare) needs no
  format hypotheses.  In the mixed cases `Bcompare_nan_l/r` need the NaN-ness
  of `Bconv conv_nan m (B754_nan …)` as `(by simp only [Bconv]; exact
  is_nan_build_nan _)` — a bare `rfl` cannot see through `build_nan`.  Every
  other mixed case is `rw [Bconv_widen_finite_shape …]; rfl` or plain `rfl`.

## 5. Notes for siblings / the orchestrator

- The private Sterbenz lemmas (`generic_format_plus`,
  `generic_format_plus_weak`, `sterbenz_aux`) are generic and would be at
  home in a future `LCC/Flocq/Reals/Sterbenz.lean`; if such a file is
  created, delete the copies here (they are `private`, so no name clash
  arises in the meantime).
- `B2SF_inj_of_not_nan` and `bpow2_natCast` are private copies of wave-2
  private lemmas (same statements); a shared home would remove the
  duplication.
- Nothing in this file touches the Round_odd family; `BofZ_round_odd`'s
  file can import this one or not, independently.

## 6. `#print axioms` (acceptance test, run on a scratch file, since deleted)

```
'LCC.Flocq.BinaryFloat.BofZ_plus' depends on axioms: [propext, Classical.choice, Quot.sound]
'LCC.Flocq.BinaryFloat.BofZ_minus' depends on axioms: [propext, Classical.choice, Quot.sound]
'LCC.Flocq.BinaryFloat.BofZ_mult' depends on axioms: [propext, Classical.choice, Quot.sound]
'LCC.Flocq.BinaryFloat.BofZ_mult_2p' depends on axioms: [propext, Classical.choice, Quot.sound]
'LCC.Flocq.BinaryFloat.ZofB_minus' depends on axioms: [propext, Classical.choice, Quot.sound]
'LCC.Flocq.BinaryFloat.ZofB_range_minus' depends on axioms: [propext, Classical.choice, Quot.sound]
'LCC.Flocq.BinaryFloat.Bmult2_Bplus' depends on axioms: [propext, Classical.choice, Quot.sound]
'LCC.Flocq.BinaryFloat.Bdiv_mult_inverse' depends on axioms: [propext, Classical.choice, Quot.sound]
'LCC.Flocq.BinaryFloat.Bcompare_Bconv_widen' depends on axioms: [propext, Classical.choice, Quot.sound]
```
