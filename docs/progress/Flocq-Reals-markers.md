# Flocq reals substrate — closing the `TODO(flocq-reals)` markers

Date: 2026-09-05.  Scope: the five wave-1 substrate files
`LCC/Flocq/Reals/{Raux,Round_pred,Float_prop,Generic_fmt,FLT}.lean`
(Coq source of truth: `/home/degen2/lcc/flocq/Core/*.v`, Flocq 4.2.2).

Before this pass there were 9 `TODO(flocq-reals)` markers across these
files, several of them stale (the named Coq declarations had since been
ported in Bracket/CalcDiv/CalcSqrt/Ulp/Round_NE).  After it there are **2**,
both precise (Coq name + line) and justified (see §3).

Verification: `lake build LCC.Flocq.Reals.BSN_Arith LCC.Flocq.Reals.BSN_Compare
LCC.Lib.IEEE754_extra_odd` — green (1531 jobs).  No `sorry`/`axiom`/
`native_decide`/`bv_decide`.  Axioms of every new declaration: §4.

## 1. Per-file table

"Coq decls" counts `Theorem/Lemma/Definition/Class/Instance/Inductive/Record/
Notation` in the `.v` file (the `Notation bpow := …` line of each file counts
once and is "pointer → Raux.lean").  "Ported (this file)" counts Coq
declarations with a same-named Lean declaration in the file.  "Pointer" =
ported in another substrate file, named in the header.  "Dropped" =
deliberately not ported, reason in the header (no TODO).  "Still open" =
carries a `TODO(flocq-reals)` marker.

| Lean file | Coq source | Coq decls | Ported (this file) | Pointer (ported elsewhere) | Dropped (justified) | Still open (TODO) |
|---|---|---:|---:|---:|---:|---:|
| Raux.lean (1114 ln) | Core/Raux.v | 168 | 156 | 3 — `Rcompare_sqr`, `mag_sqrt` → CalcSqrt.lean; `mag_div` → CalcDiv.lean | 9 — `exp_le`, `bpow_exp`, `IZR_Zpower_pos`, `bpow_powerRZ`, `mag_prop`, `sqrt_ge_0`, `sqrt_neg`, `sqrt_bpow`, `sqrt_bpow_ge` | 0 |
| Round_pred.lean (834 ln) | Core/Round_pred.v | 78 | 72 | 5 — `Rnd_NG_pt_unique_prop`, `Rnd_NG_pt_unique`, `Rnd_NG_pt_monotone`, `Rnd_NG_pt_refl`, `Rnd_NG_pt_opp_inv` → Round_NE.lean | 0 | 1 — `Rnd_NG_unique` |
| Float_prop.lean (309 ln) | Core/Float_prop.v | 37 | 33 | 4 — `bpow` → Raux; `Zdigits_mag`, `mag_F2R_Zdigits`, `mag_F2R_bounds_Zdigits` → Bracket.lean | 0 | 0 |
| Generic_fmt.lean (1860 ln) | Core/Generic_fmt.v | 140 | 135 | 1 — `bpow` → Raux | 4 — the `only parsing` notations `rndDN`/`rndUP`/`rndZR`/`rndNA` | 0 |
| FLT.lean (441 ln) | Core/FIX.v + FLX.v + FLT.v | 11 + 28 + 29 = 68 | 8 + 17 + 17 = 42 | 15 — `bpow` ×3 → Raux; `ulp_FIX`, `negligible_exp_FLX`, `ulp_FLX_0`, `ulp_FLX_1`, `succ_FLX_1`, `negligible_exp_FLT`, `ulp_FLT_0`, `ulp_FLT_small`, `ulp_FLT_pred_pos` → Ulp.lean; `exists_NE_FIX/FLX/FLT` → Round_NE.lean | 0 | 11 — `ulp_FLX_le`, `ulp_FLX_ge`, `ulp_FLX_exact_shift`, `succ_FLX_exact_shift`, `pred_FLX_exact_shift`, `ulp_FLT_le`, `ulp_FLT_gt`, `ulp_FLT_exact_shift`, `succ_FLT_exact_shift_pos`, `succ_FLT_exact_shift`, `pred_FLT_exact_shift` (one marker) |

Round_pred.v, Float_prop.v and Generic_fmt.v are now at 100 % of their
Coq counterparts (modulo the placement pointers and the four
backward-compat notations).  Raux.v is at 100 % of what makes sense without
`Real.sqrt`/`Real.exp` (§3).  FIX.v/FLX.v/FLT.v are at 100 % of what can be
stated below `Ulp.lean` (§3).

## 2. What this pass ported (71 new declarations)

All keep their Flocq names, carry a `Coq \`File.name\`` doc comment, and sit
in an appendix section at the end of the file (Raux, Round_pred,
Float_prop) or at the Coq position (Generic_fmt, FLT).

### Raux.lean — 27 (section `Raux_appendix`)
`Rabs_minus_le`, `Rmult_neq_reg_r`, `Rmult_neq_compat_r`,
`Rmult_min_distr_r`, `Rmult_min_distr_l`, `Rmin_opp`, `Rmax_opp`,
`Rinv_lt`, `Rinv_le`, `Rsqr_le_abs_0_alt`, `Rcompare_prop` (inductive) +
`Rcompare_spec`, `Rmin_compare`, `Rle_bool_prop` + `Rle_bool_spec`,
`Rlt_bool_prop` + `Rlt_bool_spec`, `Req_bool_prop` + `Req_bool_spec`,
`IZR_Zpower_nat`, `mag_mult`, `mag_plus`, `mag_minus`, `mag_minus_lb`,
`mag_plus_ge`, `eqb_sym`, `eqb_false`, `eqb_true`, `LPO_min`, `LPO`,
`LPO_Z`.
Conventions: `Rsqr_le_abs_0_alt` is stated with `x * x` (Coq `x²`);
`IZR_Zpower_nat` with `r.val ^ e` for `e : ℕ`; `LPO*` are classical
disjunctions (Coq's `sumor` gadgets take a decidability hypothesis, dropped);
`eqb_*` are about Lean's `==` on `Bool`.

### Round_pred.lean — 43 (section `Round_pred_appendix`)
`Rnd_DN`, `Rnd_UP`, `Rnd_ZR`, `Rnd_N`, `Rnd_NG`, `Rnd_NA`, `Rnd_N0`
(rounding-function predicates); `round_val_of_pred` + `_spec`,
`round_fun_of_pred` + `_spec` (Coq's sig types split into a
`Classical.choose` definition and its property); `round_unique`,
`Rnd_DN_unique`, `Rnd_UP_unique`, `Rnd_DN_opp`, `Only_DN_or_UP`,
`Rnd_ZR_abs`, `Rnd_ZR_pt_monotone`; `Rnd_NA_NG_pt`,
`Rnd_NA_pt_unique_prop`, `Rnd_NA_pt_unique`, `Rnd_NA_unique`,
`Rnd_NA_pt_monotone`, `Rnd_NA_pt_refl`, `Rnd_NA_pt_idempotent`;
`Rnd_N0_NG_pt`, `Rnd_N0_pt_unique_prop`, `Rnd_N0_pt_unique`, `Rnd_N0_pt_N`,
`Rnd_N0_unique`, `Rnd_N0_pt_monotone`, `Rnd_N0_pt_refl`,
`Rnd_N0_pt_idempotent`; `round_pred_ge_0`, `round_pred_gt_0`,
`round_pred_le_0`, `round_pred_lt_0`; `Rnd_DN_pt_equiv_format`,
`Rnd_UP_pt_equiv_format`; `satisfies_any_imp_DN`, `satisfies_any_imp_UP`,
`satisfies_any_imp_ZR`, `NG_existence_prop`, `satisfies_any_imp_NG`,
`satisfies_any_imp_NA`, `satisfies_any_imp_N0`.
Conventions: the `Rnd_NG_pt_*` lemmas live in Round_NE.lean (above this
file), so `Rnd_NA_pt_unique_prop`/`Rnd_N0_pt_unique_prop` are stated with
`Rnd_NG_pt_unique_prop` unfolded (definitionally equal — checked with an
`example`), and `Rnd_NA_pt_unique`/`Rnd_N0_pt_unique` are proved directly
(equal absolute values + same sign) instead of through `Rnd_NG_pt_unique`.
`satisfies_any_imp_NG` is the full Coq proof (Round_NE.lean had skipped it
because `Rnd_NE_pt_total` came from the executable rounding).

### Float_prop.lean — 1
`float_distribution_pos` (unused in Flocq 4.2.2 itself; its historical
client was a pre-2.0 Bracket.v — ported for completeness).

### Generic_fmt.lean — 5
`subnormal_exponent` (section `not_FTZ`), `Znearest0` (as a `def`, like
`ZnearestA`), `valid_rnd_N0` (instance), `round_N0_pt`, `round_N0_opp`.
`round_N0_pt`/`round_N0_opp` mirror the existing `round_NA_pt`/
`round_NA_opp` proofs with the tie-break flipped and use the new
`Rnd_N0_pt_N` from Round_pred.lean.

### FLT.lean — 1
`round_FIX_IZR`.  Coq states it for `radix2`; it holds for every radix and
is stated so (`round_FIX_IZR radix2` is Coq's).

## 3. Pointers placed and remaining open items

### Pointer comments (stale markers replaced)
- Raux.lean header: `Rcompare_sqr` (Raux.v:587), `mag_sqrt` (:2116) →
  CalcSqrt.lean prelude; `mag_div` (:2067) → CalcDiv.lean.
- Round_pred.lean header: the `Rnd_NG_pt_*` family (Round_pred.v:701-753) →
  Round_NE.lean.
- Float_prop.lean header: `Zdigits_mag`, `mag_F2R_Zdigits`,
  `mag_F2R_bounds_Zdigits` (Float_prop.v:464-495) → Bracket.lean prelude.
- FLT.lean header: the nine `ulp`/`succ`/`negligible_exp` lemmas listed in
  the table → Ulp.lean section `Ulp_FIX_FLX_FLT`; `exists_NE_FIX/FLX/FLT`
  → Round_NE.lean.

### Justified drops (documented in the headers, no TODO)
- Raux.v `sqrt_ge_0` (:195), `sqrt_neg` (:206), `sqrt_bpow` (:1563),
  `sqrt_bpow_ge` (:1572): they need `Real.sqrt`, i.e. importing
  `Mathlib.Analysis.Real.Sqrt` (topology) into the base of the substrate —
  a permanent import-weight tax on ~60 downstream files for lemmas nobody
  uses: `sqrt_ge_0`/`sqrt_neg` are literally Mathlib `Real.sqrt_nonneg` /
  `Real.sqrt_eq_zero'` (CalcSqrt.lean and BSN_DivSqrt.lean already use
  those), and `sqrt_bpow`/`sqrt_bpow_ge` serve only Prop/Div_sqrt_error.v.
  If wanted, they belong in CalcSqrt.lean's prelude (one `rw`/`simp` each).
- Raux.v `exp_le` (:161), `bpow_exp` (:1526): about Coq's `exp`/`ln`, used
  there only to build the `ln`-based `mag`; ours is `Int.log`-based.
- Raux.v `IZR_Zpower_pos` (:1352), `bpow_powerRZ` (:1368): Coq
  `positive`/`powerRZ` encodings; `bpow` *is* `zpow` here and `IZR_Zpower`
  / `IZR_Zpower_nat` cover the integer-power casts.
- Raux.v `mag_prop` (:1583): Coq's sig-type packaging of `mag`; the Lean
  `mag` is a plain function with `bpow_mag_le`/`bpow_mag_gt` as its bounds.
- Generic_fmt.v `rndDN`/`rndUP`/`rndZR`/`rndNA` (:2420-2423): `only parsing`
  Flocq-1.4 compatibility aliases of `Zfloor`/`Zceil`/`Ztrunc`/`ZnearestA`.

### Still open — the two remaining `TODO(flocq-reals)` markers
1. **Round_pred.lean header — `Rnd_NG_unique` (Round_pred.v:778).**  The
   one-line function corollary of `Rnd_NG_pt_unique`.  It cannot be stated
   in Round_pred.lean (`Rnd_NG_pt_unique_prop`/`Rnd_NG_pt_unique` live in
   Round_NE.lean, above it) and Round_NE.lean was out of scope for this
   task.  Nothing in Flocq or CompCert uses it.  Home: Round_NE.lean, right
   after `Rnd_NG_pt_unique`.
2. **FLT.lean header — the 11 FLX/FLT `ulp`/`succ`/`pred` lemmas**
   `ulp_FLX_le` (FLX.v:276), `ulp_FLX_ge` (:291), `ulp_FLX_exact_shift`
   (:305), `succ_FLX_exact_shift` (:320), `pred_FLX_exact_shift` (:344),
   `ulp_FLT_le` (FLT.v:324), `ulp_FLT_gt` (:349), `ulp_FLT_exact_shift`
   (:366), `succ_FLT_exact_shift_pos` (:381), `succ_FLT_exact_shift` (:394),
   `pred_FLT_exact_shift` (:419).  Structural: `ulp`/`succ`/`pred` are
   defined in Ulp.lean, which imports FLT.lean, so they cannot live in the
   Coq file's Lean counterpart; their home is Ulp.lean's `Ulp_FIX_FLX_FLT`
   appendix (out of scope here).  Verified unused: no file in Flocq's
   IEEE754/ or Calc/ layers, nor CompCert's lib/, references any of them
   (they serve Flocq's Prop/ error-analysis files).  All are short given
   `ulp_neq_0`, `succ_eq_pos`, `mag_mult_bpow`, `cexp_FLT_FLX`.

## 4. Axioms

`#print axioms` on all 71 new declarations (scratch file importing
`LCC.Flocq.Reals.FLT`):

- 68 declarations: `[propext, Classical.choice, Quot.sound]`
- `eqb_sym`, `eqb_false`, `eqb_true`: no axioms

No other axiom appears.  Also checked: `Rnd_NA_pt_unique_prop F hF` is
accepted at the folded type
`∀ x d u, … → (fun a b => |a| ≤ |b|) x u → (fun a b => |a| ≤ |b|) x d → d = u`
(so it can be passed to Round_NE's `Rnd_NG_pt_unique` verbatim).

## 5. Notes for later waves

- Raux.lean's appendix uses only `Mathlib.Data.Real.Archimedean`-level
  lemmas; no new imports were added to any of the five files.
- The wave-1 coverage table in `Flocq-Reals-substrate.md` §1 and its
  "next steps" items 3/4/5/7 are superseded by this document.
- The existing lint warnings printed while building these files
  (`Raux.lean` `cond_Ropp_plus` `<;>`, `Round_pred.lean:178/190` `simpa`,
  `Float_prop.lean:85` dead `push_cast`/`ring`, `Generic_fmt.lean`
  `round_NA_opp` no-op `change`, the deprecated `Mathlib.Data.Real.Archimedean`
  import) all predate this pass and were left alone.
