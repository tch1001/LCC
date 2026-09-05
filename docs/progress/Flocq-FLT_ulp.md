# Flocq reals substrate — closing the last two `TODO(flocq-reals)` markers

Date: 2026-09-05.  Continues docs/progress/Flocq-Reals-markers.md (§3 listed
the two remaining open items) and Flocq-Ulp-RoundNE.md.  Coq source of
truth: `/home/degen2/lcc/flocq/Core/{FLX,FLT,Round_pred}.v` (Flocq 4.2.2).

After this pass there are **0** `TODO(flocq-reals)` markers under
`LCC/Flocq/Reals/`.  FIX.v, FLX.v, FLT.v and Round_pred.v are now at 100 %
of their Coq declarations (modulo the placement pointers documented in each
file header and the justified drops of Flocq-Reals-markers.md §3).

Verification (all green, 1537 jobs):

```
~/.elan/bin/lake build LCC.Flocq.Reals.FLT_ulp LCC.Flocq.Reals.Round_NE \
                       LCC.Lib.Floats_reals LCC.Lib.IEEE754_extra_odd
```

No `sorry`/`axiom`/`native_decide`/`bv_decide`.  The new file compiles with
no warnings of its own.  Axioms: §3.

## 1. New file — `LCC/Flocq/Reals/FLT_ulp.lean` (module `LCC.Flocq.Reals.FLT_ulp`)

Imports `LCC.Flocq.Reals.Ulp` (hence FLT).  Hosts the 11 lemmas that Coq
keeps in FLX.v/FLT.v but that mention `ulp`/`succ`/`pred`, which in LCC are
defined in Ulp.lean *above* FLT.lean (so they could not sit in the Coq
file's Lean counterpart, and Ulp.lean's own appendix was left untouched).

| Lean declaration | Coq | Notes |
|---|---|---|
| `ulp_FLX_le` | FLX.v:276 | `[Prec_gt_0 prec]` (for `ulp_FLX_0` at `x = 0`) |
| `ulp_FLX_ge` | FLX.v:291 | idem |
| `ulp_FLX_exact_shift` | FLX.v:305 | idem |
| `succ_FLX_exact_shift` | FLX.v:320 | idem; negative branch via the helper below |
| `pred_FLX_exact_shift` | FLX.v:344 | idem |
| `ulp_FLT_le` | FLT.v:324 | no `Prec_gt_0` needed (goes through `cexp_FLT_FLX`) |
| `ulp_FLT_gt` | FLT.v:349 | `[Prec_gt_0 prec]` (for `ulp_FLT_0`) |
| `ulp_FLT_exact_shift` | FLT.v:366 | hypotheses `x ≠ 0`, `emin + prec ≤ mag x`, `emin + prec - mag x ≤ e` as in Coq |
| `succ_FLT_exact_shift_pos` | FLT.v:381 | |
| `succ_FLT_exact_shift` | FLT.v:394 | negative branch via the helper below |
| `pred_FLT_exact_shift` | FLT.v:419 | |

Plus one Lean-only helper, `pred_pos_exact_shift_of_ulp beta fexp y e`:
for `0 < y`, if `fexp (mag y + e - 1) = fexp (mag y - 1) + e` and
`ulp (y * bpow e) = ulp y * bpow e`, then
`pred_pos (y * bpow e) = pred_pos y * bpow e`.  Coq proves this twice
inline (the `x < 0` halves of `succ_FLX_exact_shift` and
`succ_FLT_exact_shift` are textually identical `Rcompare_mult_r` scripts);
here the FLX instance discharges the `fexp` side condition by `ring` and
the FLT instance by `omega` (after `mag_opp`).

Statement conventions: Coq section variables `beta`/`prec`/`emin` are
explicit leading arguments; `Prec_gt_0 prec` is instance-implicit only on
the lemmas whose proof needs it (listed above).  All statements are
otherwise verbatim Flocq (`|x| * bpow (1 - prec)`, `max`-free thanks to
`FLT_exp` being unfolded only inside proofs).

Proof notes:
- `mag_mult_bpow` + `bpow_plus` + `ring`/`omega` on the exponent is the
  whole story for the `ulp_*_exact_shift` lemmas; `omega` handles the
  `max` in `FLT_exp` directly.
- The `if`-based `pred_pos`/`succ` definitions are unfolded with
  `rw [if_pos/if_neg]`; the `Classical` decidability instance of the
  definitions poses no problem to `rw`.
- `ulp_FLT_le` reuses `cexp_FLT_FLX` (already in FLT.lean) instead of
  destructuring `mag` as Coq does.

## 2. `Rnd_NG_unique` — placed in `LCC/Flocq/Reals/Round_NE.lean`

Coq `Round_pred.Rnd_NG_unique` (Round_pred.v:778) is the one-line function
corollary of `Rnd_NG_pt_unique`, which the Ulp/Round_NE wave placed in
Round_NE.lean (above Round_pred.lean).  It therefore cannot be stated in
Round_pred.lean's appendix and now sits in Round_NE.lean directly after
`Rnd_NG_pt_unique`, doc-tagged with its Coq home.  Statement is Coq's
(`Rnd_NG_pt_unique_prop F P → Rnd_NG F P rnd1 → Rnd_NG F P rnd2 → ∀ x,
rnd1 x = rnd2 x`); `Rnd_NG` itself is Round_pred.lean's.

## 3. Marker replacements

- `LCC/Flocq/Reals/FLT.lean` header: the 11-name `TODO(flocq-reals)` bullet
  is now a pointer "ported in LCC/Flocq/Reals/FLT_ulp.lean" with the same
  Coq line references.
- `LCC/Flocq/Reals/Round_pred.lean` header: the `Rnd_NG_unique` TODO bullet
  is now a pointer to Round_NE.lean.

No other line of FLT.lean, Round_pred.lean, Ulp.lean or Round_NE.lean was
touched; all existing declarations and names are intact.

## 4. Axioms

`#print axioms` (scratch file via `lake env lean`, deleted afterwards) on
all 13 new declarations (`pred_pos_exact_shift_of_ulp`, the 11 FLX/FLT
lemmas, `Rnd_NG_unique`):

- every one: `[propext, Classical.choice, Quot.sound]`

No other axiom appears.

## 5. Follow-ups

- **`LCC.lean` import line (NOT applied, per the task's file footprint):**
  add after `import LCC.Flocq.Reals.Ulp` (line 41):

  ```lean
  import LCC.Flocq.Reals.FLT_ulp
  ```

- Flocq-Reals-markers.md §1's table and §3 "Still open" are superseded by
  this document (FLT.lean: 11 → 0 open, pointer count +11;
  Round_pred.lean: 1 → 0 open, pointer count +1).
- Nothing in Flocq's IEEE754/Calc layers or CompCert's lib/ consumes these
  lemmas (they serve Flocq's Prop/ error-analysis files), so no downstream
  file changes.
