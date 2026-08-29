# Flocq reals substrate — wave: Calc layer (Bracket, Operations, Round, Div, Sqrt)

*Status date: 2026-08-29.  Continues docs/progress/Flocq-Reals-substrate.md
(wave 1: Zaux → FLT), Flocq-Digits.md, and Flocq-Ulp-RoundNE.md.
Strategy: docs/flocq-strategy.md.*

All five modules build green with **no `sorry`, no `axiom`, no
`native_decide`, no `bv_decide`**:

```
~/.elan/bin/lake build LCC.Flocq.Reals.Bracket LCC.Flocq.Reals.Operations \
  LCC.Flocq.Reals.CalcRound LCC.Flocq.Reals.CalcDiv LCC.Flocq.Reals.CalcSqrt
```

Import lines for `LCC.lean` (NOT applied; add after
`import LCC.Flocq.Reals.Round_NE`):

```lean
import LCC.Flocq.Reals.Bracket
import LCC.Flocq.Reals.Operations
import LCC.Flocq.Reals.CalcRound
import LCC.Flocq.Reals.CalcDiv
import LCC.Flocq.Reals.CalcSqrt
```

(`Bracket`/`Operations`/`CalcRound` were committed by the previous session;
`CalcDiv` existed but did not build — see §0 — and `CalcSqrt` is new.)

## 0. Resumption note: the three inherited CalcDiv.lean errors

The previous session died mid-write; all three failures were proof-endgame
slips in already-correct statements:

1. **`inbetween_int_div`, exact branch** — a stray `ring` after a
   `field_simp` that had already closed the goal ("no goals to be
   solved").  Deleted.
2. **`Fdiv_core_correct`, both `Hv` blocks** — `field_simp` could not
   cancel `bpow beta e2` (and friends) because the nonzero fact existed
   only as the universally quantified
   `hbne : ∀ a, bpow beta a ≠ 0`, which `field_simp`'s discharger does not
   instantiate; the leftovers (`… * (bpow e2)⁻¹ = …`) then defeated `ring`.
   Branch 1 was fixed by instantiating the `≠ 0` facts as local `have`s and
   finishing with a deterministic
   `rw [div_mul_eq_mul_div, div_eq_div_iff …]; ring_nf` cross-multiplication.
3. **Branch 2 of the same** — same root cause, plus `field_simp`
   re-merging `bpow` products into unpredictable exponent normal forms
   (`e1 - e2 + e2 - e2` …).  Replaced `field_simp` entirely by the
   cross-multiplication pattern: `div_eq_div_iff`, then a single
   `bpow_plus`-derived `key` equation, then `rw [mul_mul_mul_comm, key,
   mul_mul_mul_comm]`.

Lesson recorded for later waves: **`field_simp` + `bpow` towers is
fragile** — its simp set re-associates `bpow` products and ring-normalizes
the integer exponents, so syntactic `≠ 0` hypotheses stop matching.  The
`div_eq_div_iff` cross-multiplication with one `← bpow_plus` collapse is
deterministic and shorter.

## 1. Coverage

### LCC/Flocq/Reals/Bracket.lean (595 ln) ← Calc/Bracket.v  *(committed previously)*

**Complete** — all 37 declarations of Bracket.v: `inbetween_loc`, the
`inbetween` inductive, `inbetween_spec/unique/bounds[_not_Eq]/
distance_inexact[_abs]/ex`, the whole `Fcalc_bracket_step` section
(`ordered_steps` … `inbetween_step_Mi_Mi_even`),
`new_location_even/odd` (+ `_correct`), `new_location` (+ `_correct`),
the `plus/mult` `compat/reg` quartet, and the float instances
(`inbetween_float[_bounds]`, `inbetween_int`,
`inbetween_float_new_location[_single]`, `inbetween_float_ex/unique`).
Coq's `location` is the computable kernel's `Location`
(LCC/Flocq/Round.lean = stdlib `SpecFloat.location`); everything lives in
namespace `LCC.Flocq.Bracket` to avoid colliding with the kernel's
2-argument `new_location*`, and the bridge
`Bracket.new_location_of_loc_Exact` equates the two at `loc_Exact`.

Plus a prelude (Coq home Float_prop.v, parked by wave 1 on the Digits
port): `Zdigits_mag`, `mag_F2R_Zdigits`, `mag_F2R_bounds_Zdigits`; and
`Zcompare_eq_lt/eq/gt` inversion helpers.
**`float_distribution_pos` was determined unneeded**: nothing in
Flocq 4.2.2 uses it (its client was a pre-2.0 Bracket.v) — this closes the
"Bracket/Calc wave still needs float_distribution_pos" item from
Flocq-Ulp-RoundNE.md §4.

### LCC/Flocq/Reals/Operations.lean (143 ln) ← Calc/Operations.v  *(committed previously)*

**Complete** — all 16 declarations: `Falign` (+ `_spec`, `_spec_exp`),
`Fopp`/`F2R_opp`, `Fabs`/`F2R_abs`, `Fplus`/`F2R_plus`/`Fplus_same_exp`/
`Fexp_Fplus`, `Fminus`/`F2R_minus`/`Fminus_same_exp`, `Fmult`/`F2R_mult`.
Namespace `LCC.Flocq.Operations` (the kernel defines radix-2
`Fplus`/`Fmult`/`Falign` on `Int × Int` in `LCC.Flocq`).  Coq's
left-nested triples become `Int × Int × Int` with `.1/.2.1/.2.2`
projections in the specs.

### LCC/Flocq/Reals/CalcRound.lean (1,106 ln) ← Calc/Round.v  *(committed previously)*

**Complete** — every declaration of Round.v:

- `cexp_inbetween_float[_loc_Exact]`, `inbetween_float_round[_sign]`,
  `le_cond_incr_le`;
- per-mode integer/float lemmas for DN, UP, ZR, N, NE, NA — the full
  `inbetween_int_*`/`inbetween_float_*` matrix including the `_sign`
  variants;
- `truncate_aux` (+ `_comp`), `truncate`, `truncate_0`,
  `generic_format_truncate`, `truncate_correct_format`,
  `truncate_correct_partial['][']`, `truncate_correct[']`;
- `round_any_correct`, `round_trunc_any_correct[']`,
  `round_sign_any_correct`, `round_trunc_sign_any_correct[']`;
- all 30 `round_[trunc_][sign_]{DN,UP,ZR,NE,NA}_correct[']` instances
  (stated as `def`s applying the generic theorems, as in Coq — hence the
  benign `defProp` linter warnings);
- `truncate_FIX` (+ `_correct`).

`cond_incr`, `round_N`, `round_sign_DN`, `round_sign_UP` are NOT
redefined: the computable kernel (LCC/Flocq/Round.lean) already hosts
them and the theorems here are about those very functions.  `round_UP`
and `round_ZR` (absent from the kernel) are defined here.  Coq
triple-`let` statements are equation-passing style
(`truncate t = (m', e', l') → P`).

### LCC/Flocq/Reals/CalcDiv.lean (237 ln) ← Calc/Div.v  *(fixed this session)*

**Complete** — all 5 declarations: `mag_div_F2R`, `Fdiv_core`,
`Fdiv_core_correct`, `Fdiv`, `Fdiv_correct`.  Prelude: `Raux.mag_div`
(dropped in wave 1 as "error-analysis only", needed by `mag_div_F2R`;
Raux.lean is frozen so it lives here).  Lean-only helper
`inbetween_int_div` factors the inline Euclidean-division step of Coq's
`Fdiv_core_correct` (quotient brackets the real quotient, location from
`new_location` on the remainder).

Deviations (documented in the file header): `Fdiv_core` builds `(m1', m2')`
with two `if`s on the same condition instead of Coq's single `if` on the
pair (branchwise definitionally equal; `split_ifs` reduces both at once);
Coq `Z.div_eucl` is `/`+`%` (`ediv`/`emod`, which agree with floored
division since the divisor is positive); `Fdiv_core_correct` keeps Coq's
unused `Hm1` hypothesis for signature fidelity (unused-binder warning
accepted).

### LCC/Flocq/Reals/CalcSqrt.lean (265 ln, new) ← Calc/Sqrt.v

**Complete** — all 5 declarations: `mag_sqrt_F2R`, `Fsqrt_core`,
`Fsqrt_core_correct`, `Fsqrt`, `Fsqrt_correct`.  Prelude (Coq home
Core/Raux.v, parked by wave 1 "port with `Real.sqrt` at that point"):
`Rcompare_sqr`, `mag_sqrt`.  Lean-only helpers: `Zsqrt_spec`
(Coq `Z.sqrtrem_spec` in bounds form: `Int.sqrt` of a nonnegative integer
is the floor square root, via `Nat.sqrt_le`/`Nat.lt_succ_sqrt`) and
`inbetween_int_sqrt` (the inline `Z.sqrtrem` step of Coq's
`Fsqrt_core_correct`, taking `m' = q * q + r` and `0 ≤ r ≤ 2 * q`).

Deviations (documented in the file header): Coq `Z.div2` is Lean's
floored `/ 2` (`Int.ediv`; `omega` reasons about it natively); Coq
`Z.sqrtrem m'` is `(Int.sqrt m', m' - q * q)`; Coq `Fsqrt_core`'s dead
`let d1 := Zdigits beta m1` (unused since Flocq 3.0) is dropped.

## 2. Required surface vs. what was ported

What IEEE754/BinarySingleNaN.v (and Binary.v) actually consume from
Div.v/Sqrt.v — the *required surface* — is exactly four names:

- `Fdiv_core_correct` + `mag_div_F2R` (in `Bdiv_correct_aux`, which
  unfolds `SFdiv_core_binary` and `Fdiv_core` directly);
- `Fsqrt_core_correct` + `mag_sqrt_F2R` (in `Bsqrt_correct_aux`,
  likewise).

The `Fdiv`/`Fdiv_correct` and `Fsqrt`/`Fsqrt_correct` wrappers are *not*
on the required surface (BinarySingleNaN builds its own exponent choice
inline), but they are small and were ported for completeness — nothing
from Div.v or Sqrt.v is left unported.

## 3. Mapping choices added by this wave

- **`Real.sqrt` enters here** (imports `Mathlib.Analysis.Real.Sqrt` and
  `Mathlib.Data.Int.Sqrt` on top of the CalcRound chain).  Key Mathlib
  workhorses: `Real.sqrt_mul_self`/`mul_self_sqrt`, `Real.sqrt_mul`,
  `Real.sqrt_lt_sqrt`, `Real.sqrt_le_sqrt`.
- **Midpoint comparisons reduce to integer comparisons**: the
  `loc_Inexact` direction of `inbetween_int_sqrt` chains
  `Rcompare_half_r` → `Rcompare_sqr` (via `← abs_of_nonneg`) →
  `Rcompare_IZR`, ending in `Zcompare (4 * m') ((2*q+1) * (2*q+1))`
  killed by `Zcompare_eq_lt/gt` + `nlinarith` (integers with a `q * q`
  atom: `omega` refuses nonlinear atoms, `linarith` needs the `(q+1)²`
  expansion supplied by `ring`; `nlinarith` handles it directly).
- **Equation-passing style throughout** for Coq's triple-`let`
  statements: `Fdiv_core … = (m, l) → inbetween_float …`,
  `Fdiv … = (m, e, l) → …`, and the sqrt analogues; consumers use
  `rcases hcore : Fdiv_core …`.
- **`rw [show e1 = …]` on a variable rewrites *every* occurrence**,
  including inside `e1 - e2 - e` on the other side — this is what pushed
  CalcDiv's `Hv` proofs into `ring_nf`-only territory.  CalcSqrt avoids
  the trap by proving the product identity `↑M * (bpow e * bpow e) =
  ↑m1 * bpow e1` as a standalone `have` (single `← bpow_plus` collapse +
  one exponent `show … by ring`) and rewriting with it backwards.

## 4. Notes for the B2R/BinarySingleNaN wave

1. **The kernel cores line up syntactically.**
   LCC/Flocq/Round.lean's `SFdiv_core_binary` computes
   `m' := if 0 < s then m1 * 2 ^ s.toNat else if s == 0 then m1 else 0`;
   under the always-true branch `e' ≤ e1 - e2` (from `min_le_right`,
   mirroring Coq's `Zle_bool_true … (Z.le_min_r …)`) this equals
   `Fdiv_core`'s `m1 * Zpower 2 (e1 - e2 - e')` because `s ≥ 0` — the
   `Z.shiftl`-vs-`Zpower` bridge Coq does with `Z.shiftl_mul_pow2` is a
   `2 ^ s.toNat` vs `Zpower 2 s` cast step here (`Zpower_of_nonneg`).
   Note the kernel's `e'` uses a *single* `fexp (d1 + e1 - (d2 + e2))`
   (stdlib SpecFloat), not Calc/Div's double `min` — that is faithful to
   Coq, whose `Bdiv_correct_aux` also works from `Fdiv_core_correct`
   directly, not from `Fdiv_correct`.
2. **`Zdigits2_Zdigits` (Digits.lean) is the digit bridge** — Coq's
   `rewrite 2!Zdigits2_Zdigits` step has a ready Lean counterpart, as does
   `Zdigits2_pos_digits2`.
3. **The kernel's 2-argument `new_location m2 r` is
   `Bracket.new_location m2 r .loc_Exact`** — bridge with
   `Bracket.new_location_of_loc_Exact` (this is exactly the `replace` step
   of Coq's `Bdiv_correct_aux`).
4. **Sqrt is even closer**: `SFsqrt_core_binary`'s
   `(m'.toNat.sqrt : Int)` is *definitionally* `Int.sqrt m'`
   (`Int.sqrt z := ↑(Nat.sqrt z.toNat)`), and its location `if` has the
   same shape as `Fsqrt_core`'s, so after settling the shift the two
   cores should be equal by `rfl`-adjacent rewriting.  The
   `2 * e' ≤ ex` side condition is `omega` from `min_le_right`
   (Coq's `Zdiv2_odd_eqn` dance is unnecessary — `omega` knows `/ 2`).
5. **`mag_div_F2R`/`mag_sqrt_F2R` statement shapes**: `mag_div_F2R` is a
   conjunction of the two bounds with Coq's statement-`let e := …`
   inlined; `mag_sqrt_F2R` is an equality with `Z.div2` rendered as
   `/ 2`.  `Bsqrt_correct_aux` rewrites with `mag_sqrt_F2R` inside
   `fexp (Z.div2 …)` — since our `Fsqrt` already uses `/ 2`, the rewrite
   is direct.
6. **Positivity plumbing**: both `_core_correct` theorems take
   `0 < m1` (`0 < m2`) as `Int` hypotheses; from `Zpos` mantissas in the
   B2R wave these are `by positivity`/`by omega`-level, and
   `gt_0_F2R`/`F2R_gt_0` (Float_prop.lean) convert to/from real-level
   positivity as done in `Fdiv_correct`/`Fsqrt_correct`.
