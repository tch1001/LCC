# Flocq reals substrate — wave: Prop/Round_odd.v + IEEE754_extra round-to-odd

*Status date: 2026-09-05.  Continues docs/progress/Flocq-Ulp-RoundNE.md
(Ulp.v + Round_NE.v) and docs/progress/IEEE754_extra-reals2.md.  Strategy:
docs/flocq-strategy.md.*

Both modules build green with **no `sorry`, no `axiom`, no `native_decide`,
no `bv_decide`**, and no linter warnings of their own:

```
~/.elan/bin/lake build LCC.Flocq.Reals.Round_odd LCC.Lib.IEEE754_extra_odd
```

Import lines for `LCC.lean` (NOT applied; the files are not yet in the
umbrella module):

```lean
import LCC.Flocq.Reals.Round_odd        -- after `import LCC.Flocq.Reals.Round_NE` (LCC.lean:42)
import LCC.Lib.IEEE754_extra_odd        -- after `import LCC.Lib.IEEE754_extra_reals2` (LCC.lean:54)
```

`Round_odd.lean` imports only `LCC.Flocq.Reals.Round_NE`;
`IEEE754_extra_odd.lean` imports `Round_odd` and `LCC.Lib.IEEE754_extra_reals`.

## 0. Resumption note

The session that ported `Round_odd.lean` died after leaving
`IEEE754_extra_odd.lean` with four build errors and before writing this
file.  All four (plus three more that the first one masked) were
proof-script slips, not statement problems — see §3.

## 1. Coverage

### LCC/Flocq/Reals/Round_odd.lean (907 ln) ← Prop/Round_odd.v (Flocq 4.2.2)

**Complete: 40/40.**  `Round_odd.v` has 49 top-level commands of which 9
are `Notation`s (`bpow`, `format`, `canonical`, `cexp`, `round_flt`,
`cexp_flt`, `fexpe`, …); the remaining **40** definitions/instances/lemmas
are all ported, with the same names.  (The earlier "39/39" figure in the
session log was an undercount.)  The Lean file has 45 declarations: the 40
plus 5 Lean-only helpers.

| Coq (Round_odd.v)                          | Lean                          | Notes |
|--------------------------------------------|-------------------------------|-------|
| `Zrnd_odd` (:27)                           | `def Zrnd_odd`                | classical `if x = IZR (Zfloor x)` for `Req_EM_T` |
| `valid_rnd_odd` (:37)                      | `instance valid_rnd_odd`      | |
| `Zrnd_odd_Zodd` (:85)                      | `Zrnd_odd_Zodd`               | parity as `% 2` |
| `Zfloor_plus` / `Zceil_plus` (:103/:120)   | same                          | Mathlib `Int.floor/ceil_intCast_add` |
| `Zeven_abs` (:130)                         | `Zeven_abs`                   | |
| `Zrnd_odd_plus` (:139)                     | `Zrnd_odd_plus`               | |
| `Rnd_odd_pt` / `Rnd_odd` (:176/:181)       | `def` / `def`                 | |
| `Rnd_odd_pt_opp_inv` (:184)                | same                          | |
| `round_odd_opp` (:221)                     | same                          | |
| `round_odd_pt` (:266)                      | same                          | |
| `Rnd_odd_pt_unique` (:414)                 | same                          | |
| `Rnd_odd_pt_monotone` (:468)               | same                          | |
| `generic_format_fexpe_fexp` (:501)         | same                          | section hyp `fexpe_fexp` explicit |
| `exists_even_fexp_lt` (:512)               | same                          | |
| `d_eq` … `round_N_odd_pos` (:560–:911), 22 lemmas of section `Odd_prop_aux` | same names | section vars `x d u` + hyps `Hd Cd Hu Cu xPos` explicit; `m := (F2R d + F2R u)/2` inlined |
| `round_N_odd` (:1022)                      | `round_N_odd`                 | `Even_beta` is `beta.val % 2 = 0` |
| `Zrnd_odd_plus'` (:1074)                   | same                          | |
| `mag_round_odd` (:1096)                    | same                          | |
| `fexp_round_odd` (:1158)                   | same                          | |

Lean-only helpers (no Coq counterpart): `Zrnd_odd_int`, `Zrnd_odd_even`,
`Zrnd_odd_odd` (the three branches of the `if`), `Zrnd_odd_DN_or_UP`,
`Zrnd_odd_opp`.

Drops: **none**.

### LCC/Lib/IEEE754_extra_odd.lean (236 ln) ← lib/IEEE754_extra.v:490–640

**Complete: 4/4.**

| Coq (IEEE754_extra.v)      | Lean                                   | Notes |
|----------------------------|----------------------------------------|-------|
| `round_odd_flt` (:492)     | `round_odd_flt`                        | `prec' emin' : Int`; `prec > 1` explicit `1 < (prec : Int)` |
| `round_odd_fix` (:507)     | `round_odd_fix`                        | `p : Int`, `0 ≤ p` |
| `Zrnd_odd_int` (:546)      | **`Zrnd_odd_int'`**                    | renamed, see §3.1; `2^p` written `2 ^ p.toNat` (kernel spelling) |
| `BofZ_round_odd` (:610)    | `BinaryFloat.BofZ_round_odd`           | `p : Nat` with `p ≤ emax - prec`; stated against kernel `int_round_odd` |

Drops: **none**.  The remaining round-to-odd users in `IEEE754_extra.v`
(`ZofB_range`, `Bconv`, … ) are outside this wave.

## 2. `#print axioms`

```
'LCC.Flocq.round_odd_flt' depends on axioms: [propext, Classical.choice, Quot.sound]
'LCC.Flocq.round_odd_fix' depends on axioms: [propext, Classical.choice, Quot.sound]
'LCC.Flocq.Zrnd_odd_int'' depends on axioms: [propext, Classical.choice, Quot.sound]
'LCC.Flocq.BinaryFloat.BofZ_round_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 3. Gotchas (the seven errors fixed in `IEEE754_extra_odd.lean`)

1. **Name clash `Zrnd_odd_int`.**  Flocq's `Round_odd.lean` already declares
   `LCC.Flocq.Zrnd_odd_int : x = IZR (Zfloor x) → Zrnd_odd x = Zfloor x`
   (unfolding helper for the `left` branch of `Req_EM_T`).  CompCert's
   `IEEE754_extra.Zrnd_odd_int` is a different statement (`Zrnd_odd (n *
   bpow (-p)) * 2^p = int_round_odd n p`) in the same namespace, so the
   CompCert one is `Zrnd_odd_int'` here.  Documented in the file header and
   the docstring.  The "already declared" error had *masked* three further
   errors inside the theorem's own proof (items 2–3).
2. **`Int.emod_add_ediv` no longer exists** (Lean 4.32.1 core).  The
   `n = q * P + r` decomposition now uses `Int.emod_def : a % b = a - b * (a / b)`
   + `linarith`.
3. **`set P := 2 ^ p.toNat`** leaves a goal `2 ^ p.toNat = ↑P` after
   `simp [radix2]`; pass the `set` equation (`simp [radix2, hP]`).
4. **Divisibility of the negated bound.**  `simpa using DIV` normalises
   `-(a - b)` to `b - a`, which no longer matches `DIV : 2^p ∣ a - b`.  Use
   `dvd_neg.mpr DIV` and rewrite the kernel's `(p : Int).toNat` with
   `Int.toNat_natCast` first.
5. **`round_mode .mode_NE` vs `Znearest choice`.**  `BofZ_finite` states
   `B2R (BofZ n) = round … (round_mode .mode_NE) n`; `round_odd_fix` is
   stated for an arbitrary `Znearest choice`.  `round_mode .mode_NE`
   reduces to `ZnearestE`, an `abbrev` for `Znearest (fun m => !(m % 2 == 0))`,
   so a single `unfold round_mode` before the `exact` lets unification pick
   the choice function.
6. **Cast residue after `bpow2_natCast`.**  Rewriting `bpow radix2 ↑p` into
   `((2 ^ p : Int) : ℝ)` leaves `↑z * 2 ^ p = ↑z * ↑(2 ^ p)`; `norm_cast`
   closes it.
7. (Design, not an error.)  `BofZ_round_odd` takes `p : Nat` rather than
   Coq's `p : Z` with `0 ≤ p ≤ emax - prec`, so that `2 ^ (prec + p + 1)`
   is a plain `Int` power matching `int_round_odd_bits` in the Mathlib-free
   kernel; the bridge to the real-valued `bpow radix2 (prec + p + 1)` is
   the private `bpow2_natCast`.
