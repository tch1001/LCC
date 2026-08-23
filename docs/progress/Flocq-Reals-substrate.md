# Flocq reals substrate — wave 1 (Core: Zaux → FLT)

*Status date: 2026-08-24.  Strategy context: docs/flocq-strategy.md (option (c)
→ discharge-axioms plan; this substrate is the real-number theory that the
`B2R`-correctness work will be proved against).*

All modules below build green with **no `sorry`, no `axiom`, no
`native_decide`**:

```
~/.elan/bin/lake build LCC.Flocq.Reals.Zaux LCC.Flocq.Reals.Raux \
  LCC.Flocq.Reals.Defs LCC.Flocq.Reals.Round_pred \
  LCC.Flocq.Reals.Float_prop LCC.Flocq.Reals.Generic_fmt LCC.Flocq.Reals.FLT
```

Import lines for `LCC.lean` (NOT yet applied; add after `import LCC.Flocq.Round`):

```lean
import LCC.Flocq.Reals.Zaux
import LCC.Flocq.Reals.Raux
import LCC.Flocq.Reals.Defs
import LCC.Flocq.Reals.Round_pred
import LCC.Flocq.Reals.Float_prop
import LCC.Flocq.Reals.Generic_fmt
import LCC.Flocq.Reals.FLT
```

## 1. Coverage per file

Counts are top-level declarations (`Theorem/Lemma/Definition/Class/Instance/
Inductive` on the Coq side).  "Ported" includes Lean-only unfolding helpers
(each doc-commented as such).  Every ported declaration keeps its Flocq name
and carries a doc comment citing its `.v` counterpart.

| Lean file (LCC/Flocq/Reals/) | Coq source | Coq decls | Lean decls | Coverage / deliberate drops |
|---|---|---:|---:|---|
| Zaux.lean (158 ln) | Core/Zaux.v | 80 | 18 | Radix + `Zpower` + `cond_Zopp` lemmas — the slice the reals side uses. Dropped: `Zmissing` (omega), proof-irrelevance section (built-in), `Even_Odd` (Round_NE wave), `Div_Mod`/`Same_sign` (Calc wave), bool comparisons (`decide`), `fast_pow_pos`/`Iter` (kernel-side). |
| Raux.lean (867 ln) | Core/Raux.v | 168 | 130 | Complete except: `sqrt_*` family (Calc/Sqrt wave), `mag_mult/plus/minus/div` (Ulp & error-analysis only), `exp_le`/`bpow_exp`/`LPO*` (artifacts of Coq's `ln`-based `mag`), `Rmin/Rmax` micro-lemmas (Mathlib has them). |
| Defs.lean (80 ln) | Core/Defs.v | 12 | 12 | **Complete.** |
| Round_pred.lean (291 ln) | Core/Round_pred.v | 78 | 29 | The DN/UP/N core Generic_fmt needs: uniqueness, monotonicity, opp, DN/UP-split, sign lemmas, `Rnd_NA_pt_N`, `satisfies_any`(+`_eq`). Dropped: `Rnd_NG`/`Rnd_N0` theory, `satisfies_any_imp_*`, `round_val/fun_of_pred` choice gadgets — port `Rnd_NG` half with Round_NE (wave 2). |
| Float_prop.lean (291 ln) | Core/Float_prop.v | 36 | 32 | Complete except the three `Zdigits`-flavoured statements (`Zdigits_mag`, `mag_F2R_Zdigits`, `mag_F2R_bounds_Zdigits`) — blocked on a Digits.v port — and `float_distribution_pos` (used only by Calc/Bracket). |
| Generic_fmt.lean (1771 ln) | Core/Generic_fmt.v | 133 | 142 | **Complete except 4 declarations**: `subnormal_exponent` (FTZ/Ulp only), and the `Znearest0` ties-to-zero trio `valid_rnd_N0`/`round_N0_pt`/`round_N0_opp` (CompCert never uses N0). Everything else is in, including `Valid_exp/Valid_rnd/Exp_not_FTZ/Monotone_exp`, `generic_format` + closure lemmas, the full `round` suite (`round_DN_pt/UP_pt/ZR_pt/N_pt/NA_pt`, `round_generic`, `generic_format_round`, `round_le`/`round_ge_generic`/`round_le_generic`, `round_abs_abs`, `abs_round_{ge,le}_generic`, opp/abs lemmas for DN/UP/ZR/AW/N/NA, `round_bounded_{small,large}[_pos]`, `round_{DN,UP}_small_pos`, `round_DN_UP_lt`, `round_large_pos_ge_bpow`, `mag_round[_ZR]`, `mag_DN`, `cexp_DN`, `scaled_mantissa_DN`, `generic_N_pt_DN_or_UP`, `round_N_middle`, `round_N_small[_pos]`, `Znearest_*` incl. `Znearest_opp`, `ZnearestA`, `round_NA_opp`), and the whole `Inclusion` section (`generic_inclusion[_mag/_lt_ge/_le_ge/_le/_ge]`, `generic_round_generic`). |
| FLT.lean (420 ln) | Core/FLX.v + FLT.v + FIX.v (subset) | 65 | 42 | `FIX_exp/FLX_exp/FLT_exp` + `Valid_exp`/`Monotone_exp` instances, `Prec_gt_0`, all format↔generic equivalences (`FLX_format`, `FLXN_format`, `FLT_format`, `FIX_format`), `satisfies_any` for each, FLT↔FLX (`cexp_FLT_FLX`, `generic_format_FLT_FLX`, `generic_format_FLX_FLT`, **`round_FLT_FLX`**), FLT↔FIX (`cexp_FLT_FIX`, `generic_format_FIX_FLT`, `generic_format_FLT_FIX`), FLX↔FIX (`FIX_format_FLX`, `FLX_format_FIX`), `generic_format_FLX_1`, `generic_format_FLT_1`, `generic_format_FLT_bpow`, `FLT_format_bpow`, `eq_0_round_0_FLX`, `gt_0_round_gt_0_FLX`. Dropped: every `ulp`/`succ`/`pred`/`negligible_exp` lemma (Ulp wave) and `exists_NE_*` (Round_NE wave). |

## 2. Mathlib mapping choices (the contract for later waves)

- **Names**: Flocq's names are the public API, verbatim (`round_DN_pt`,
  `generic_format_opp`, …), under namespace `LCC.Flocq`.  Coq section
  variables (`beta`, `fexp`, `emin`, `prec`) are **explicit** leading
  arguments; Coq classes (`Valid_exp fexp`, `Valid_rnd rnd`, `Monotone_exp`,
  `Exp_not_FTZ`, `Prec_gt_0 prec`) are Lean classes used as
  instance-implicits.
- `R` = `ℝ`, `IZR` = the `Int → ℝ` coercion; `Z` = `Int`.
- `Zfloor/Zceil` = `Int.floor`/`Int.ceil`; `Ztrunc/Zaway` are the Coq
  if-combinations.  `Zfloor (-x) = -Zceil x` is Mathlib `Int.floor_neg`.
- `bpow beta e` = `(beta.val : ℝ) ^ (e : ℤ)` (`zpow`).
- `mag beta x = Int.log beta.val.toNat |x| + 1` (no `Real.log`).
  **Divergence**: Coq's `mag 0` is an unspecified integer; ours is exactly
  `1`.  No Flocq lemma is affected (they all assume `x ≠ 0` or hold anyway),
  but never *rely* on `mag 0`'s value in new statements.
- `Rcompare` returns `Ordering` (matching the computable kernel's
  `Zcompare` in LCC/Flocq/Binary.lean); `Rle_bool`/`Rlt_bool`/`Req_bool` are
  `decide` of the classical order.
- Coq `/2` is `(1/2 : ℝ)` everywhere (`Rcompare_floor_ceil_middle`,
  `Znearest`, `Znearest_half`, …).
- `Znearest` takes `choice : Int → Bool`; `ZnearestA = Znearest (fun m =>
  decide (0 ≤ m))` (a `def`, with `Valid_rnd` instance `valid_rnd_NA`).
  Mode mapping for the kernel: `mode_NE ↦ Znearest (fun m => !(decide
  (m % 2 = 0))`-style choice — fixed in Round_NE wave), `mode_ZR ↦ Ztrunc`,
  `mode_DN ↦ Zfloor`, `mode_UP ↦ Zceil`, `mode_NA ↦ ZnearestA`.
- One-constructor Coq `Inductive` props (`FLX_format` etc.) are existentials
  over `FlocqFloat beta`; `satisfies_any` is a structure.
- Instances proved: `valid_rnd_DN/UP/ZR/AW/opp/N/NA`, `FIX/FLX/FLT_exp_valid`,
  `FIX/FLX/FLT_exp_monotone`, `monotone_exp_not_FTZ`.

Proof-style notes: `omega` atomizes `mag`/`fexp` applications, so most
integer-exponent reasoning is `unfold cexp FLX_exp; omega`.  Beware `rw`
with `Zrnd_IZR`: `rnd` is a metavariable in the equation head, so always
`rw [Zrnd_IZR (rnd := rnd)]`.  `Int.sub` is defeq to `+ -`, so a `congr 1`
on `bpow` exponents can close the goal before a following `ring` (use
`try ring`).

## 3. What the next wave needs to know

Target order per strategy doc: **Digits → Bracket/Calc (Round) → Ulp →
Round_NE → IEEE754 B2R correctness of the computable kernel**
(LCC/Flocq/Binary.lean).

1. **Digits.v first.**  Three Float_prop theorems are parked on it
   (`Zdigits_mag`, `mag_F2R_Zdigits`, `mag_F2R_bounds_Zdigits`) and the
   Binary-layer `bounded`/`canonical_mantissa` proofs need
   `Zdigits`-vs-`mag` transfer.  The kernel's `Pos.digits2` /
   `Zdigits2` (LCC/Flocq/Round.lean) is radix-2 only; Digits.v is generic
   radix — port the generic one and instantiate.
2. **The kernel's `fexp` is `FLT_exp`.**  `LCC.Flocq.fexp prec emax e =
   max (e - prec) (emin prec emax)` (Binary.lean:95) is definitionally
   `FLT_exp (emin prec emax) (prec : Int) e`.  The bridging lemma is a
   one-liner; state it early in the B2R file and everything here
   (`FLT_exp_valid`, `round_FLT_FLX`, `generic_format_FLT_bpow`, …)
   applies to the kernel's format directly.  `Prec_gt_0` holds for both
   binary32/64 instantiations.
3. **Bracket needs `float_distribution_pos`** (Float_prop TODO) — port it
   together with Bracket; its Coq proof is elementary given `lt_F2R`
   machinery already here.
4. **Ulp.v** will unpark the dropped FLX/FLT lemmas (`ulp_FLX_le`,
   `ulp_FLT_small`, `succ/pred_*_exact_shift`, `negligible_exp_*`,
   `eq_0_round_0_negligible_exp`).  Keep their Flocq statements; the FLT/FLX
   files already contain everything they depend on.
5. **Round_NE.v** needs the `Rnd_NG` half of Round_pred.v (deliberately
   dropped this wave: `Rnd_NG_pt_unique[_prop]`, `Rnd_NG_pt_monotone`,
   `satisfies_any_imp_*`) plus `Exists_NE` and `Zaux.Even_Odd`.  Add those
   to Round_pred.lean/Zaux.lean at that point — they are self-contained.
6. **Rounding-predicate glue is done**: `round_DN_pt/round_UP_pt/round_ZR_pt/
   round_N_pt/round_NA_pt` connect the executable `round` to the `Rnd_*_pt`
   predicates, and `generic_round_generic` + the `generic_inclusion_*` family
   cover the FLT⊆FLX / double-format arguments `Bconv`/`IEEE754_extra` use.
7. `Znearest0` (ties-to-zero) and `subnormal_exponent` are the only
   Generic_fmt omissions; nothing in the CompCert surface reaches them.

## 4. Top 3 risks (for the B2R wave)

1. **`mag 0 = 1` divergence.**  Coq's `mag` is a sig-type with unspecified
   value at 0; ours is total with `mag 0 = 1`.  All ported lemmas guard with
   `x ≠ 0`, but Binary.v proofs sometimes destruct Coq's `mag` and use the
   witness *before* the nonzero hypothesis is available.  Any such script
   must be reorganized (settle `x = 0` first) rather than transcribed —
   mistranscription here would produce unprovable (not false) goals and
   burn time.
2. **`Zdigits`/`digits2` mismatch.**  The computable kernel counts digits
   with `Pos.digits2` (binary, on a `Pos` type); Flocq's Digits.v counts
   with generic-radix `Zdigits` on `Z`.  The `canonical_mantissa ↔
   canonical (Generic_fmt)` equivalence — the heart of `B2R`-level
   `generic_format`-membership of `bounded` floats — crosses this bridge.
   Getting `Zdigits2 = Zdigits radix2` and `Zdigits_mag` right (incl. the
   `Pos → Int` casts) is the main schedule risk of wave 2.
3. **Defeq-brittleness of the `round`/`F2R` unfolding style.**  Proofs here
   lean on definitional unfolding (`show`/`rfl` through `round`, `F2R`,
   `scaled_mantissa`, structure-literal projections) rather than simp sets.
   It works on Lean 4.32.1/Mathlib v4.32.1 but is sensitive to Mathlib
   renames (`push_neg` deprecation warnings are already visible) and to any
   future change of `Ztrunc`/`Zaway` to pattern-match style.  Budget a
   deprecation pass per toolchain bump, and prefer citing the helper
   lemmas (`round_eq_fexp`, `mul_bpow_neg_cancel`, `bpow_split`,
   `Znearest_eq_DN/mid/UP`) over fresh `unfold`s in new files.
