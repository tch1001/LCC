# Flocq reals substrate — wave: Ulp.v + Round_NE.v

*Status date: 2026-08-29.  Continues docs/progress/Flocq-Reals-substrate.md
(wave 1: Zaux → FLT) and Flocq-Digits.md.  Strategy: docs/flocq-strategy.md.*

Both modules build green with **no `sorry`, no `axiom`, no `native_decide`**:

```
~/.elan/bin/lake build LCC.Flocq.Reals.Ulp LCC.Flocq.Reals.Round_NE
```

Full `lake build` also green.  Import lines for `LCC.lean` (NOT applied;
add after `import LCC.Flocq.Reals.FLT`):

```lean
import LCC.Flocq.Reals.Ulp
import LCC.Flocq.Reals.Round_NE
```

## 0. Resumption note: the three inherited Ulp.lean errors

The previous session died mid-task leaving Ulp.lean at 1,327 lines with three
errors; all were proof-script slips, not statement problems:

1. **1096 (`round_UP_pred_plus_eps`)** — `rw [hx0'] at hpx` rewrote *every*
   `x` in `hpx : pred x ≤ x`, so `le_antisymm` no longer matched the goal
   `pred x = 0`.  Fixed by rewriting hypothesis *and* goal
   (`rw [hx0'] at hpx hp ⊢`).
2. **1231 (`error_lt_ulp_round`)** — after
   `rcases round_DN_or_UP … <;> rw [hr]`, the first branch's goal
   `round Zfloor y ≤ round Zfloor y` was closed by `rw`'s trailing `rfl`
   (Mathlib tags `le_refl @[refl]`), so the bullet `· exact le_refl _` hit
   the *second* goal and stuck on a `Preorder ?m` metavariable.
3. **1232** — the consequent "No goals to be solved" on the now-orphaned
   second bullet.  Fixed 2+3 by splitting the branches (`exact hr.ge` /
   `rw [hr]; exact le_trans …`) instead of relying on `rfl`-closure.

## 1. Coverage

### LCC/Flocq/Reals/Ulp.lean (2,035 ln) ← Core/Ulp.v

**Complete.**  116 Coq top-level declarations; every one is ported except
`Z_le_dec_aux` (Coq decidability gadget, classical in Lean — noted in the
file header).  This wave added the entire tail of Ulp.v (the dead agent had
reached `error_le_half_ulp_round`):

- order/monotonicity: `pred_le`, `succ_le`, `pred_le_inv`, `succ_le_inv`,
  `pred_lt`, `succ_lt`;
- `succ_le_plus_ulp`, `generic_format_plus_ulp` (the ~100-line Coq
  binade-crossing proof, done here via `Monotone_exp` + a
  `mag_unique_pos` computation);
- DN/UP characterizations: `round_DN_ge_UP_gt`, `round_UP_le_DN_lt`,
  `pred_UP_le_DN`, `UP_le_succ_DN`, `pred_UP_eq_DN`, `succ_DN_eq_UP`,
  `round_DN_eq`, `round_UP_eq`;
- `ulp` of successors/rounds: `ulp_ulp_0`, `ulp_succ_pos`, `ulp_pred_pos`,
  `ulp_round_pos`, `ulp_round`, `succ_round_ge_id`, `pred_round_le_id`;
- round-to-nearest vs midpoints: `round_N_le_midp`, `round_N_ge_midp`,
  `round_N_ge_ge_midp`, `round_N_le_le_midp`, `round_N_eq_DN[_pt]`,
  `round_N_eq_UP[_pt]`, `round_N_plus_ulp_ge`, `round_N_eq_ties`.

Coq's `let d := round …` statement-`let`s are inlined into the statements
(`round_N_eq_DN/UP` take the midpoint hypothesis on the literal rounds).

**Appendix (same file):** the FIX/FLX/FLT `ulp` corollaries deferred from
FLT.lean, which cannot live there (FLT.lean must not import Ulp — the
dependency runs the other way): `ulp_FIX`, `negligible_exp_FLX`,
`ulp_FLX_0`, `ulp_FLX_1`, `succ_FLX_1`, `negligible_exp_FLT`, `ulp_FLT_0`,
`ulp_FLT_small`, `ulp_FLT_pred_pos`.  That is every member of the family
used by IEEE754/BinarySingleNaN.v, Round_NE.v, or the Prop/ files we
target.  Still unported (nothing on the CompCert path uses them; port on
demand): `ulp_FLX_le`, `ulp_FLX_ge`, `ulp_FLX_exact_shift`,
`succ/pred_FLX_exact_shift`, `ulp_FLT_le`, `ulp_FLT_gt`,
`ulp_FLT_exact_shift`, `succ_FLT_exact_shift[_pos]`,
`pred_FLT_exact_shift`.

### LCC/Flocq/Reals/Round_NE.lean (new, 633 ln) ← Core/Round_NE.v

**Complete** — all 4 definitions, the `Exists_NE` class, and all 10
theorems of Round_NE.v: `NE_prop`, `Rnd_NE_pt`, `DN_UP_parity_pos_prop`,
`DN_UP_parity_prop`, `DN_UP_parity_aux`, `DN_UP_parity_generic_pos`,
`DN_UP_parity_generic`, `Rnd_NE_pt_total`, `Rnd_NE_pt_monotone`,
`Rnd_NE_pt_round`, `round_NE_pt_pos`, `round_NE_opp`, `round_NE_abs`,
`round_NE_pt`.  Plus, from other Coq files:

- the `Rnd_NG` half of Round_pred.v (deliberately dropped in wave 1),
  ported *here* because this task's file footprint was fixed:
  `Rnd_NG_pt_unique_prop`, `Rnd_NG_pt_unique`, `Rnd_NG_pt_monotone`,
  `Rnd_NG_pt_refl`, `Rnd_NG_pt_opp_inv` (each doc-tagged with its Coq
  home).  A later cleanup may move them into Round_pred.lean verbatim.
- `Zaux.Zeven_Zpower_odd` and a `Z.even_pow` corollary (`Zeven_Zpower`),
  stated with `% 2`.
- `exists_NE_FIX` (instance), `exists_NE_FLX`, `exists_NE_FLT` (theorems
  taking Coq's section hypothesis `Z.even beta = false ∨ 1 < prec` as the
  explicit argument `beta.val % 2 = 1 ∨ 1 < prec`; for the kernel's
  radix-2 formats instantiate with `Or.inr` and `Prec_gt_0`).

**Not ported:** `satisfies_any_imp_NG` (and the rest of Coq's
`satisfies_any_imp_*` choice machinery).  Coq needs it only for
`Rnd_NE_pt_total`; we instead witness totality directly with the
executable rounding via `round_NE_pt` — same statement, no choice gadget.

## 2. Mapping choices added by this wave

- **`ZnearestE`** is an `abbrev` (reducible) for
  `Znearest (fun m => !(m % 2 == 0))` — reducibility makes `valid_rnd_N`
  instance search and `rw` with `Znearest`-lemmas work through it, and the
  choice function is *syntactically* the computable kernel's `mode_NE`
  tie-break (`cond_incr (round_N (!(mx % 2 == 0)) lx) mx`,
  LCC/Flocq/Round.lean).  This settles the mode-mapping placeholder from
  wave 1.
- **Parity is arithmetic, not boolean**: Coq `Z.even m = true` ⇢
  `m % 2 = 0` (`Int.emod` agrees with `Z.even` on all signs); the parity
  flip `Z.even mu = negb (Z.even md)` ⇢ `mu % 2 = (md + 1) % 2`.  Every
  parity step is then `omega`.  `Even/Odd`↔`% 2` bridges
  (`Int.even_iff`/`Int.odd_iff`) appear only inside the two `Zpower`
  parity helpers.
- **Midpoint dichotomy in x-space**: `round_NE_pt_pos` cases on
  `x - round Zfloor x = round Zceil x - x` (after settling
  `generic_format x` separately), then reuses wave-1's `round_N_middle`
  and `Rnd_N_pt_unique` instead of re-unfolding `Znearest`/`Rcompare`.
  This shortens Coq's 100-line midpoint script considerably.
- `rw` pitfalls worth remembering (each cost one round-trip):
  rewriting `ulp_neq_0 … x` captures `ulp x` occurring *inside* a larger
  term (`x + ulp x`) — compute the `cexp`/`mag` equality first, then
  rewrite once; `rw [← hd]` where `hd : round … mid = u` rewrites the
  `u`s inside `mid` itself — use `rwa [hd] at (round_DN_pt … mid)`
  instead; `unfold scaled_mantissa` unfolds *all* occurrences including
  ones you wanted kept — use `show` to unfold just the head.

## 3. FLT.lean TODO(flocq-reals) markers

FLT.lean is untouched (append-only rule; nothing appendable there).  Its
two header TODOs are now *structurally* discharged elsewhere:

- "ulp/succ/pred/negligible_exp … port with Ulp wave" → done, in
  Ulp.lean's appendix section (see §1; FLT.lean cannot host them without
  an import cycle).
- "`exists_NE_*` … Round_NE wave" → done, end of Round_NE.lean.

The header comment text still says "TODO"; editing it was out of scope for
an append-only file.  Same status for Round_pred.lean's header note about
the `Rnd_NG` half (now living in Round_NE.lean).

## 4. Notes for the next waves (Bracket/Calc, then B2R)

1. **`Rnd_NE_pt` glue is ready for `Bnearbyint`/`Bround` correctness**:
   `round_NE_pt` + `Rnd_NE_pt_monotone/total/round` are exactly what
   BinarySingleNaN.v's `round_mode mode_NE` proofs consume.  For the
   kernel's formats instantiate
   `haveI := exists_NE_FLT radix2 (emin prec emax) prec (Or.inr hprec)`
   with `hprec : 1 < prec` (true for binary32/64).
2. **`error_*_ulp_round` + `ulp_FLT_small` + `negligible_exp_FLT`** are
   the pieces `Bplus`/`Bmult` error lemmas and `IEEE754_extra` need; all
   present.  `succ_le` (the one Ulp-tail lemma BinarySingleNaN.v cites) is
   in, as are `pred_UP_eq_DN`/`succ_DN_eq_UP`/`round_DN_eq`/`round_UP_eq`
   which Bracket-style "location" arguments lean on.
3. **Bracket/Calc wave** still needs `float_distribution_pos`
   (Float_prop TODO) — unchanged.  The `round_N_eq_DN_pt`/`round_N_eq_UP_pt`
   pair ported here is what Prop/Round_odd.v (double rounding) uses, if
   that ever enters scope.
4. **Statement divergences to keep in mind downstream**: parity is `% 2`
   (see §2) — when Binary.v proofs compare `Z.even` booleans, translate
   through `omega`-friendly `% 2` facts rather than `Bool` rewriting.
   `DN_UP_parity_*_prop`'s conclusion is `xu.Fnum % 2 = (xd.Fnum + 1) % 2`.
5. **Deprecation debt**: ~15 `push_neg` deprecation warnings in Ulp.lean
   (Mathlib wants `push Not`), plus a few unused-variable warnings —
   cosmetic, batch them in the next toolchain-bump pass.
