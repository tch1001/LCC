# CompCert `lib/Floats.v` — the real-valued theorems

*Status date: 2026-09-05.  Continues docs/progress/IEEE754_extra-reals.md
(wave 2) and docs/progress/IEEE754_extra-reals2.md (wave 3); the kernel
definitions and bit-level results of `Floats.v` live in `LCC/Lib/Floats.lean`
(Mathlib-free).  Sibling of the same wave (other agent):
`LCC/Flocq/Reals/Round_odd.lean` + `LCC/Lib/IEEE754_extra_odd.lean`.*

File: **`LCC/Lib/Floats_reals.lean`** (1018 lines; 53 public theorems,
18 private helpers, 5 `TODO(floats-wave4)` blocks).
Build:

```
~/.elan/bin/lake build LCC.Lib.Floats_reals
```

Green, **zero warnings**, with **no `sorry`, no `axiom`, no `native_decide`,
no `bv_decide`**.

Import line for `LCC.lean` (NOT applied; add after `import LCC.Lib.Floats`):

```lean
import LCC.Lib.Floats_reals
```

Imports: `LCC.Lib.Floats`, `LCC.Lib.IEEE754_extra_reals`,
`LCC.Lib.IEEE754_extra_reals2`, `LCC.Flocq.Reals.BSN_Arith`,
`LCC.Flocq.Reals.BSN_DivSqrt`, `LCC.Flocq.Reals.BSN_Compare`.
Coq source of truth: `/home/degen2/lcc/lib/Floats.v` (CompCert a354849).
**No other file was edited** (`IEEE754_extra_odd.lean` is deliberately not
imported — see §3).

## 0. The missing-list — what `Floats.lean` could not state

`grep "^\(Theorem\|Lemma\|Remark\)" lib/Floats.v` (65 entries) minus what
`LCC/Lib/Floats.lean` already has (`normalized_nan` l.107, `expand_nan_proof`
l.166, the seven `Float.cmp_*` l.396–433 and seven `Float32.cmp_*`
l.1151–1188, `of_to_bits`/`to_of_bits` l.442/451 and l.1204/1213 — 18
entries) is exactly the 47 real-valued statements below; 42 are proved
here, 5 are `TODO(floats-wave4)`.

| Coq (Floats.v) | line | Lean | status |
|---|---|---|---|
| `integer_representable_n` | 34 | `LCC.integer_representable_n` | proved |
| `cmp_of_comparison_swap` … `_lt_gt_false` | 61–99 | `LCC.cmp_of_comparison_*` (aliases of `cmpOfComparison_*`) | proved (7) |
| `quiet_nan_64_proof` / `quiet_nan_32_proof` | 127 / 139 | same names | proved |
| `Float.add_commut` / `mul_commut` | 356 / 363 | same | proved |
| `Float.mul2_add` | 372 | same | **proved (new)** |
| `Float.div_mul_inverse` | 385 | same | **proved (new)** |
| `Float.of_intu_of_int_1` | 467 | same | proved |
| `Float.of_intu_of_int_2` | 477 | same | **proved (new)** |
| `Float.of_intu_of_int_3` | 496 | same | **proved (new)** |
| `Float.to_intu_to_int_1` | 536 | same | proved |
| `Float.to_intu_to_int_2` | 566 | same | **proved (new)** |
| `Float.split_bits_or` / `from_words_value` / `from_words_eq` | 605 / 618 / 634 | same | proved |
| `Float.of_intu_from_words` | 647 | same | **proved (new)** |
| `Float.ox8000_0000_signed_unsigned` | 658 | same | proved (re-proved, see §4) |
| `Float.of_int_from_words` | 670 | same | **proved (new)** |
| `Float.split_bits_or'` / `from_words_value'` / `from_words_eq'` | 687 / 700 / 718 | same | proved |
| `Float.of_longu_from_words` | 734 | same | **proved (new)** |
| `Float.of_long_from_words` | 766 | same | **proved (new)** |
| `Float.of_longu_decomp` | 805 | same | **proved (new)** |
| `Float.of_long_decomp` | 828 | same | **proved (new)** |
| `Float.of_longu_of_long_1` | 855 | same | proved |
| `Float.of_longu_of_long_2` | 865 | — | TODO (needs `BofZ_round_odd`) |
| `Float.ZofB_range_widen` | 937 | same | proved |
| `Float.to_int_to_long` / `to_intu_to_longu` / `to_intu_to_long` | 950 / 961 / 972 | same | proved |
| `Float.of_int_of_long` / `of_intu_of_longu` / `of_intu_of_long` | 983 / 990 / 997 | same | proved |
| `Float32.add_commut` / `mul_commut` | 1111 / 1118 | `Float32'.…` | proved |
| `Float32.mul2_add` | 1127 | `Float32'.mul2_add` | **proved (new)** |
| `Float32.div_mul_inverse` | 1140 | `Float32'.div_mul_inverse` | **proved (new)** |
| `Float32.cmp_double` | 1194 | `Float32'.cmp_double` | **proved (new)** |
| `Float32.of_int_double` / `of_intu_double` | 1225 / 1232 | `Float32'.…` | proved |
| `Float32.to_int_double` / `to_intu_double` / `to_long_double` / `to_longu_double` | 1243–1273 | `Float32'.…` | proved |
| `Float32.int_round_odd_plus` | 1288 | — | TODO (odd) |
| `Float32.of_long_round_odd` | 1329 | — | TODO (needs `BofZ_round_odd`) |
| `Float32.of_longu_double_1` | 1350 | `Float32'.of_longu_double_1` | proved |
| `Float32.of_longu_double_2` | 1359 | — | TODO (needs `of_long_round_odd`) |
| `Float32.of_long_double_1` | 1397 | `Float32'.of_long_double_1` | proved |
| `Float32.of_long_double_2` | 1405 | — | TODO (needs `of_long_round_odd`) |

The `ox8000_0000`, `ox7FFF_FFFF`, `ox4330_0000`, `ox4530_0000` constants
(l.464–465, 603, 685) are defined here (they are not in `Floats.lean`), with
Coq's definitions.

## 1. This session

The file was handed over with five build errors; all are fixed, and every
`TODO(floats-wave4)` that only needed `IEEE754_extra_reals2.lean`
(now green) is closed — 14 new CompCert theorems.

### 1.1 Build-error fixes

- **`FF2B_eq_finite` (invalid `▸`).**  The cast `hff ▸ h` cannot find the
  motive (`valid_binary prec emax (F754_finite s m e)` is only *defeq* to
  `bounded prec emax m e`).  Restated as
  `∃ h', FF2B ff h = .B754_finite s m e h'` (`subst hff; exact ⟨h, rfl⟩`);
  the two callers in `from_words_value`/`from_words_value'` pass it straight
  to their `∃ h, from_words … = .B754_finite … h` goal.
- **`Option.noConfusion` on `Option.map I32.repr none = some n`** (7 sites)
  and on `none = some p` (1 site): the hypothesis is not syntactically a
  constructor clash, and the universe of `Option.noConfusion` does not
  unify; `simp at h` closes every one.
- **`ox8000_0000_signed_unsigned` — `(kernel) deep recursion detected`.**
  The proof went through `BitVec.toNat_add` (`(x.toNat + 2^31) % 2^32` on
  `Nat`) + `BitVec.toInt_eq_toNat_cond` + `split <;> omega`; the kernel
  blows up checking the resulting certificate (tested: all three variants
  with `BitVec.toNat_add` fail — `decide` vs `rfl` for the constant makes
  no difference — while the same `split <;> omega` after
  `I32.add_unsigned` + `I32.unsigned_repr_eq` (`Int`-level `% 4294967296`)
  is fine).  Re-proved that way.

### 1.2 Newly proved (all in file order; Coq line refs above)

- `Float.mul2_add` / `Float32'.mul2_add`: `Bmult2_Bplus` with
  `of_int (I32.repr 2)` unfolded via `I32.signed (I32.repr 2) = 2` (`decide`);
  the NaN-handler side condition `binop_nan x x = binop_nan x y` for `x` a
  NaN is `rfl` after `cases x` (x86's `choose_nan_*` takes the head of
  `cons_pl x _`, so Coq's `choose_nan_64_idem` is not even needed).
- `Float.div_mul_inverse` / `Float32'.div_mul_inverse`: `Bdiv_mult_inverse`,
  same NaN side condition.
- `Float.of_intu_of_int_2`: `BofZ_plus` with `integer_representable_n` /
  `integer_representable_2p 53 1024 31`; the integer identity via
  `I32.sub_signed` + `I32.signed_repr` after rewriting `signed x` with the
  private `signed_of_half_le` (`unsigned x ≥ 2^31` from the private
  `ltu_false`).
- `Float.of_intu_of_int_3`: `BofZ_minus`; Coq's `bit_solve` case analysis
  (`EITHER`) is replaced by two `toNat` identities —
  `(x &&& 0x7FFF_FFFF).toNat = x.toNat % 2^31`
  (`Nat.and_two_pow_sub_one_eq_mod`) and
  `(x &&& 0x8000_0000).toNat = if x.getLsbD 31 then 2^31 else 0`
  (`BitVec.and_twoPow` + `toNat_twoPow`, with `0x8000_0000 = twoPow 32 31`
  by `decide`) — then `Nat.testBit_eq_decide_div_mod_eq`,
  `BitVec.toInt_eq_toNat_cond` on both halves and `split_ifs <;> omega`.
- `Float.to_intu_to_int_2`: as `to_intu_to_int_1` for the setup; `B2R x ≥
  2^31` from `Bcompare_correct` + `generalize … = o; cases o`
  (`Rcompare_Eq_inv`/`Rcompare_Gt_inv`); then `ZofB_range_minus` at
  `q := 2147483648` (bounds `0 … 2q-1` and `-q … q-1` are `I32.max_unsigned`
  / `I32.min_signed … I32.max_signed` by `norm_num`), and the `Int32` side
  `I32.repr (p - 2^31) = I32.sub (I32.repr p) ox8000_0000` by
  `BitVec.ofInt_add` + `ofInt_neg`.
- `Float.of_intu_from_words`, `of_int_from_words`: `from_words_eq` twice,
  `BofZ_minus`, `congr 1; ring` (with `ox8000_0000_signed_unsigned` for the
  signed one).
- `Float.of_longu_from_words`, `of_long_from_words`: `from_words_eq` +
  `from_words_eq'` twice, `BofZ_minus` then `BofZ_plus` with the four
  `integer_representable_n2p`/`_n` side conditions of the Coq proof
  (`R1`–`R4`), the unsigned decomposition `I64.ofwords_add'` after
  `I64.ofwords_recompose`, resp. the private **`ofwords_add''`** (Coq
  `Int64.ofwords_add''`, absent from `Integers.lean`: proved from
  `I64.ofwords_add'` + `BitVec.toInt_eq_toNat_cond` on `l` and `hiword l`
  + `split <;> split <;> omega`).  `two_p 20` / `two_p 20 + two_p 31` are
  evaluated by `norm_num` before `decide`.
- `Float.of_longu_decomp`, `of_long_decomp`: `BofZ_mult` (with
  `integer_representable_2p 53 1024 32`) then `BofZ_plus`, then the same
  decompositions.
- `Float32'.cmp_double`: `congr 1; symm; exact Bcompare_Bconv_widen …`.

## 2. Dropped

Nothing that was attempted.  No theorem is "genuinely stuck".

## 3. Still TODO — all need `LCC/Lib/IEEE754_extra_odd.lean`

The sibling agent's `IEEE754_extra_odd.lean` is not imported (it was still
being fixed).  Each of these keeps its intended Lean statement and proof
sketch as a `-- TODO(floats-wave4)` comment at its place in the file:

- `Float.of_longu_of_long_2` (l.865) — `BofZ_round_odd (p := 1)`
  (`BofZ_mult_2p` is now available) + the `int_round_odd_bits` identity on
  `I64.or (I64.shru x 1) (I64.and x 1)`.
- `Float32.int_round_odd_plus` (l.1288) — pure `Int` bit identity; only
  client is `of_long_round_odd`, so left with it.
- `Float32.of_long_round_odd` (l.1329) — `BofZ_round_odd (p := 11)` +
  `int_round_odd_plus` + `Bconv_BofZ`.
- `Float32.of_longu_double_2` (l.1359), `Float32.of_long_double_2`
  (l.1405) — `of_long_round_odd` + the `Int64` mask identities.

## 4. Gotchas

- **Kernel deep recursion with `BitVec.toNat_add` + `omega`** (see §1.1).
  Prefer the `Int`-level `I32.add_unsigned`/`I32.unsigned_repr_eq` route, or
  `BitVec.toInt_eq_toNat_cond` alone (as `signed_of_half_le`,
  `ofwords_add''` do).  `BitVec.toNat_and` + `Nat.and_two_pow_sub_one_eq_mod`
  and `BitVec.and_twoPow` were fine.
- **Numerals.**  `I32.modulus`/`half_modulus`/`min_signed`/`max_signed`/
  `max_unsigned` are literal `Int` definitions; `simp only [I32.modulus]`
  exposes them for `omega`.  The `two_pow_52/53/32/84` private constants
  (Coq `compute_this`) are shared by both namespaces now (the `Float32'`
  duplicate was removed).  `Nat.reducePow` fires inside `simp only`, so a
  `2 ^ 31` in a rewrite rule and a `2147483648` in the goal do match after
  a `simp only [e31, e32]` pass — `of_intu_of_int_3` relies on that.
- **`Nat.and_two_pow` is Mathlib's** (`Mathlib.Data.Nat.Bitwise`) and is not
  transitively imported here; core's `BitVec.and_twoPow` does the job.
- **`decide` on `I32.repr (2 ^ 20)`.**  Evaluate the `Int` power with
  `norm_num` first (`rw [show (2 : Int) ^ 20 = 1048576 by norm_num]; decide`);
  `decide` alone would have to unfold `Monoid.npow`.
- **`I32.ltu … = false`.**  `BitVec.ult_eq_decide` + `decide_eq_false_iff_not`
  + `not_lt` (private `ltu_false`); `I32.ltu_inv` only covers `= true`.
- **Option goals.**  `Option.noConfusion` on `Option.map f none = some n`
  does not elaborate; `simp at h` does.

## 5. `#print axioms`

Every one of the 53 public theorems of the file
(`#print axioms` over the full list, via a scratch file with
`lake env lean`, deleted afterwards):

```
40 × [propext, Classical.choice, Quot.sound]
 6 × [propext, Quot.sound]        (of_intu_of_int_1, ox8000_0000_signed_unsigned,
                                   of_longu_of_long_1, of_int_of_long,
                                   of_intu_of_longu, of_intu_of_long)
 7 × [propext]                    (the cmp_of_comparison_* aliases)
```

No `sorryAx`, nothing beyond `[propext, Classical.choice, Quot.sound]`.
