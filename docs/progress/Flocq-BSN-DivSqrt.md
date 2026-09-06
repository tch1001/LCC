# Flocq IEEE754/BinarySingleNaN — wave 2 (part): `Bdiv` / `Bsqrt` correctness

*Status date: 2026-09-04.  Continues docs/progress/Flocq-BSN.md §4
(frontier item "`Bdiv_correct_aux` / `Bdiv_correct` and `Bsqrt_correct_aux` /
`Bsqrt_correct`").  Sibling files of the same wave: `BSN_Arith.lean`,
`BSN_Compare.lean`, `Lib/IEEE754_extra_reals.lean` (other agents).*

New file: **`LCC/Flocq/Reals/BSN_DivSqrt.lean`** (520 lines, 13 theorems).
Build:

```
~/.elan/bin/lake build LCC.Flocq.Reals.BSN_DivSqrt
```

Green, with **no `sorry`, no `axiom`, no `native_decide`, no `bv_decide`,
no `TODO`** — nothing was dropped.

Import line for `LCC.lean` (NOT applied; add after
`import LCC.Flocq.Reals.BSN`):

```lean
import LCC.Flocq.Reals.BSN_DivSqrt
```

The file imports `LCC.Flocq.Reals.BSN`, `LCC.Flocq.Reals.CalcDiv` and
`LCC.Flocq.Reals.CalcSqrt` (BSN.lean itself only imports CalcRound).
Coq source of truth: `/home/degen2/lcc/flocq/IEEE754/BinarySingleNaN.v`.
The existing `BSN_DivSqrt.lean` header/import was updated when the relative
error helper was integrated.

The previously missing `Prop/Relative.v` helper
`relative_error_FLT_ex` is now available as
`LCC.Flocq.Reals.Relative.relative_error_FLT_ex`; `BSN_DivSqrt` imports that
module while retaining its sharper direct no-overflow bound in
`Bsqrt_correct_aux`.

## 1. What is proved (file order)

### §1 Transport through `SF2B`
| Lean | Coq | Notes |
|---|---|---|
| `BinaryFloat.B2R_of_is_nan` | (Lean-only) | any NaN has value 0 |
| `BinaryFloat.B2R_build_nan` | `Binary.B2R_build_nan` | |
| `BinaryFloat.B2SF_of_is_nan` | (Lean-only) | `B2SF` of a NaN is `S754_nan` |
| `BinaryFloat.is_finite_SF2B` | `BinarySingleNaN.is_finite_SF2B` | hypothesis = `valid_binary` check, as `B2R_SF2B` |
| `BinaryFloat.is_nan_SF2B` | `BinarySingleNaN.is_nan_SF2B` | idem |
| `BinaryFloat.Bsign_SF2B` | `BinarySingleNaN.Bsign_SF2B` | extra `x.is_nan = false` hypothesis (payload NaN has a sign, `S754_nan` does not) |
| `BinaryFloat.B2SF_SF2B` | `BinarySingleNaN.B2SF_SF2B` | |

(`is_finite_build_nan` / `is_nan_build_nan` already live in the kernel's
`LCC/Flocq/Binary.lean` and are used as-is.)

### §2 Division
| Lean | Coq | Notes |
|---|---|---|
| `SFdiv_core_binary_eq` | (Lean-only) | kernel core = `Fdiv_core radix2 … (min (fexp (d1+e1-(d2+e2))) (e1-e2))` |
| **`Bdiv_correct_aux`** | `Bdiv_correct_aux` (l.2209) | equation-passing `hcore : SFdiv_core_binary … = (mz, ez, lz)` |
| **`BinaryFloat.Bdiv_correct`** | `Bdiv_correct` (l.2322) | takes the NaN handler `div_nan`; overflow branch stated with `B2SF` |

### §3 Square root
| Lean | Coq | Notes |
|---|---|---|
| `SFsqrt_core_binary_eq` | (Lean-only) | kernel core = `Fsqrt_core radix2 … (min (fexp ((d+e+1)/2)) (e/2))` |
| **`Bsqrt_correct_aux`** | `Bsqrt_correct_aux` (l.2355) | no-overflow bound proved without `relative_error_FLT_ex` (see §2) |
| **`BinaryFloat.Bsqrt_correct`** | `Bsqrt_correct` (l.2477) | takes the NaN handler `sqrt_nan`; `is_finite` conjunct keeps Coq's `match` |

## 2. Verification of the Flocq-Calc.md §2/§4 claims

All four predicted consumers are used exactly as predicted, and every
bridge named there exists and does its job:

- `Fdiv_core_correct` + `mag_div_F2R` — consumed by `Bdiv_correct_aux`;
  `Fsqrt_core_correct` + `mag_sqrt_F2R` — consumed by `Bsqrt_correct_aux`.
- `Zpower_of_nonneg` (Zaux.lean) — the `Z.shiftl_mul_pow2` step, both cores.
- `Zdigits2_Zdigits` (Digits.lean) — the `rewrite 2!Zdigits2_Zdigits` step.
- `Bracket.new_location_of_loc_Exact` (Bracket.lean) — the `replace
  (SpecFloat.new_location …)` step.
- `(m'.toNat.sqrt : Int) = Int.sqrt m'` is indeed definitional: the final
  step of `SFsqrt_core_binary_eq` is `rfl` after `simp only [beq_iff_eq]`.
- `2 * e' ≤ ex` is `omega` from `hez : min … (ex / 2) = ez` (§4.4 ✓; no
  `Zdiv2_odd_eqn`).

**One gap found:** Coq's `Bsqrt_correct_aux` proves
`|round (sqrt x)| < bpow emax` with `relative_error_FLT_ex`
(`Prop/Relative.v`), which has **not** been ported (nothing in
`LCC/Flocq/Reals/` mentions `relative_error`).  Instead of porting
Relative.v, the bound is proved directly:
`round (sqrt x) ≤ bpow k` with `k = mag (sqrt x) = (Zdigits mx + ex + 1) / 2`
(`mag_sqrt_F2R`, `bpow_mag_gt`, `round_le_generic`, `generic_format_bpow`),
and `k < emax` because `bounded` gives `Zdigits mx + ex ≤ emax` and
`emax ≥ 2` (`PrecGt0` + `PrecLtEmax`); `fexp (k+1) ≤ k` and `k < emax` are
both `omega` after `unfold fexp emin`.  This is shorter than Coq's
argument and needs no new theory.

## 3. Proof notes / gotchas for the next agent

- **Name clash**: `BinaryFloat.is_finite_build_nan` already exists in
  `LCC/Flocq/Binary.lean` (kernel).  Don't re-prove it (the first build
  failed on "already been declared").
- **`Bdiv`/`Bsqrt` reduce definitionally** all the way down to `build_nan
  (div_nan x y)` in the NaN cases and to `B754_zero …`/`B754_infinity …` in
  the trivial cases, so `exact ⟨rfl, rfl, fun _ => rfl⟩` closes those
  branches; for the `is_nan = false → …` premise in NaN cases use
  `change (build_nan (…)).is_nan = false at h; rw [is_nan_build_nan] at h;
  exact Bool.noConfusion h` — `rw [show (Bdiv …).is_nan = false from h]`
  does *not* work because the goal already displays `build_nan`.
- **The `let (mz, ez, lz) := SF*_core_binary …` in `SFdiv`/`SFsqrt`** is a
  `match`; `rcases hcore : SFdiv_core_binary … with ⟨mz, ez, lz⟩` followed by
  `simp only [Bdiv, B2SF, SFdiv, hcore]` reduces it cleanly.
- **`SF*_core_binary_eq` pattern**: `unfold` both cores, `simp only
  [Zdigits2_Zdigits]`, `generalize hE : min … = e'`, prove the scaled
  mantissa `if` equals `m * Zpower radix2.val s` as a standalone `have hm'`
  (`split_ifs` + `beq_iff_eq` + `omega`), `rw [hm']`, then `rfl`.  In the
  sqrt lemma a bare `split_ifs` on the whole goal also splits the *location*
  `if`s (whose conditions differ syntactically between the two sides:
  `(r == 0) = true` vs `r = 0`, `.toNat.sqrt` vs `Int.sqrt`) and gets
  stuck — collapse the mantissa first.
- **Equation-passing consumers**: `Fdiv_core_correct … mz lz (Prod.ext hmz
  hlz)` after `simp only [Prod.mk.injEq] at hcore; obtain ⟨hmz, hez, hlz⟩;
  rw [hez] at hmz hlz` — `Prod.ext` rebuilds `Fdiv_core … = (mz, lz)` from
  the two projections.
- **Sign of the quotient**: after `rw [hxs, hys]` (`F2R_cond_Zopp`),
  `cases sx <;> cases sy` and a `show` per case (the `cond_Ropp false X`
  and `Bool.xor` reduce by defeq in `show`); the `-X / -Y` case needs
  `neg_div_neg_eq`.
- `hres` from `binary_round_aux_correct'` mentions `Rlt_bool (x / y) 0`
  three times; one `rw [hsign] at hres` rewrites all of them.
- `Monotone_exp.monotone_exp (fexp := fexp prec emax) _ _ h` is the way to
  call the class field (Coq `FLT_exp_monotone`).
- The `x / y` in `Bdiv_correct` is `x.B2R / y.B2R` with Lean's `/`
  (Coq unfolds `Rdiv` to `x * / y`; not needed here — `abs_div`,
  `div_ne_zero`, `div_pos`, `div_neg_of_*` do the work).

## 4. `#print axioms`

```
'LCC.Flocq.SFdiv_core_binary_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'LCC.Flocq.Bdiv_correct_aux' depends on axioms: [propext, Classical.choice, Quot.sound]
'LCC.Flocq.BinaryFloat.Bdiv_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'LCC.Flocq.SFsqrt_core_binary_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'LCC.Flocq.Bsqrt_correct_aux' depends on axioms: [propext, Classical.choice, Quot.sound]
'LCC.Flocq.BinaryFloat.Bsqrt_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'LCC.Flocq.BinaryFloat.is_finite_SF2B' depends on axioms: [propext]
'LCC.Flocq.BinaryFloat.Bsign_SF2B' depends on axioms: [propext]
'LCC.Flocq.BinaryFloat.B2SF_SF2B' depends on axioms: [propext]
```

## 5. Notes for siblings / the orchestrator

- The `SF2B` transport lemmas (`is_finite_SF2B`, `is_nan_SF2B`,
  `Bsign_SF2B`, `B2SF_SF2B`, `B2R_build_nan`, `B2R_of_is_nan`,
  `B2SF_of_is_nan`) are exactly what `Bmult_correct`/`Bplus_correct`/
  `Bfma_correct` will need at the payload level; if `BSN_Arith.lean` proved
  its own copies under the same names in `namespace LCC.Flocq.BinaryFloat`,
  importing both files into `LCC.lean` will clash — dedupe by keeping one
  (they are all 5-line `cases` proofs).
