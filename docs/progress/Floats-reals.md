# CompCert `lib/Floats.v` — the real-valued theorems

*Status date: 2026-09-05 (session B).  Continues docs/progress/IEEE754_extra-reals.md
(wave 2) and docs/progress/IEEE754_extra-reals2.md (wave 3); the kernel
definitions and bit-level results of `Floats.v` live in `LCC/Lib/Floats.lean`
(Mathlib-free).  Sibling of the same wave, now consumed here:
`LCC/Flocq/Reals/Round_odd.lean` + `LCC/Lib/IEEE754_extra_odd.lean`
(docs/progress/Flocq-Round_odd.md).*

File: **`LCC/Lib/Floats_reals.lean`** (1270 lines; 58 public theorems,
24 private helpers, **no `TODO(floats-wave4)` markers left**).
Build:

```
~/.elan/bin/lake build LCC.Lib.Floats_reals
```

Green, **zero warnings**, with **no `sorry`, no `axiom`, no `native_decide`,
no `bv_decide`**.

Import line for `LCC.lean` (NOT applied; add after `import LCC.Lib.Floats`,
and only once `LCC.Flocq.Reals.Round_odd` / `LCC.Lib.IEEE754_extra_odd` are
in the umbrella too — see docs/progress/Flocq-Round_odd.md):

```lean
import LCC.Lib.Floats_reals
```

Imports: `LCC.Lib.Floats`, `LCC.Lib.IEEE754_extra_reals`,
`LCC.Lib.IEEE754_extra_reals2`, **`LCC.Lib.IEEE754_extra_odd`** (wave 4),
**`Mathlib.Data.Int.Bitwise`** (for Coq's `Z.land`/`Z.lor`, see §1.3),
`LCC.Flocq.Reals.BSN_Arith`, `LCC.Flocq.Reals.BSN_DivSqrt`,
`LCC.Flocq.Reals.BSN_Compare`.
Coq source of truth: `/home/degen2/lcc/lib/Floats.v` (CompCert a354849).
**No other file was edited.**

## 0. The missing-list — what `Floats.lean` could not state

`grep "^\(Theorem\|Lemma\|Remark\)" lib/Floats.v` (65 entries) minus what
`LCC/Lib/Floats.lean` already has (`normalized_nan` l.107, `expand_nan_proof`
l.166, the seven `Float.cmp_*` l.396–433 and seven `Float32.cmp_*`
l.1151–1188, `of_to_bits`/`to_of_bits` l.442/451 and l.1204/1213 — 18
entries) is exactly the 47 real-valued statements below; **all 47 are
proved** (42 in the previous session, the 5 round-to-odd ones in §1.3).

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
| `Float.of_longu_of_long_2` | 865 | same | **proved (wave 4)** |
| `Float.ZofB_range_widen` | 937 | same | proved |
| `Float.to_int_to_long` / `to_intu_to_longu` / `to_intu_to_long` | 950 / 961 / 972 | same | proved |
| `Float.of_int_of_long` / `of_intu_of_longu` / `of_intu_of_long` | 983 / 990 / 997 | same | proved |
| `Float32.add_commut` / `mul_commut` | 1111 / 1118 | `Float32'.…` | proved |
| `Float32.mul2_add` | 1127 | `Float32'.mul2_add` | **proved (new)** |
| `Float32.div_mul_inverse` | 1140 | `Float32'.div_mul_inverse` | **proved (new)** |
| `Float32.cmp_double` | 1194 | `Float32'.cmp_double` | **proved (new)** |
| `Float32.of_int_double` / `of_intu_double` | 1225 / 1232 | `Float32'.…` | proved |
| `Float32.to_int_double` / `to_intu_double` / `to_long_double` / `to_longu_double` | 1243–1273 | `Float32'.…` | proved |
| `Float32.int_round_odd_plus` | 1288 | `Float32'.int_round_odd_plus` | **proved (wave 4)** |
| `Float32.of_long_round_odd` | 1329 | `Float32'.of_long_round_odd` | **proved (wave 4)** |
| `Float32.of_longu_double_1` | 1350 | `Float32'.of_longu_double_1` | proved |
| `Float32.of_longu_double_2` | 1359 | `Float32'.of_longu_double_2` | **proved (wave 4)** |
| `Float32.of_long_double_1` | 1397 | `Float32'.of_long_double_1` | proved |
| `Float32.of_long_double_2` | 1405 | `Float32'.of_long_double_2` | **proved (wave 4)** |

The `ox8000_0000`, `ox7FFF_FFFF`, `ox4330_0000`, `ox4530_0000` constants
(l.464–465, 603, 685) are defined here (they are not in `Floats.lean`), with
Coq's definitions.

## 1. Sessions

Session A (previous): the file was handed over with five build errors; all
were fixed, and every `TODO(floats-wave4)` that only needed
`IEEE754_extra_reals2.lean` was closed — 14 new CompCert theorems (§1.1,
§1.2).  Session B (2026-09-05, this one): `IEEE754_extra_odd.lean` imported
and the five remaining round-to-odd theorems proved (§1.3).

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

### 1.3 Round-to-odd — the five wave-4 theorems (session B)

All follow the Coq proofs; the kernel's `int_round_odd`/`int_round_odd_bits`/
`int_round_odd_exact`/`int_round_odd_le` are `LCC/Lib/IEEE754_extra.lean`'s,
`BofZ_round_odd`/`BofZ_mult_2p` come from `IEEE754_extra_odd.lean` /
`IEEE754_extra_reals2.lean`.

- `Float.of_longu_of_long_2` (Floats.v:865).  Coq's bit-level `NB`/`NB2`
  are replaced by a *value* computation: with `n := x >>> 1 ||| x &&& 1`,
  `n.toNat = if x.toNat % 2 = 0 then x.toNat/2 else (x.toNat/2) ||| 1`
  (`BitVec.toNat_or/and/ushiftRight`, `BitVec.ushiftRight_eq'`,
  `Nat.and_one_is_mod`) and the private `lor_one_eq : q ||| 1 = if q % 2 = 1
  then q else q + 1` (by `Nat.eq_of_testBit_eq`).  Then Coq's `EQ`
  (`signed n * 2 = int_round_odd (unsigned x) 1`) is `unfold int_round_odd;
  split_ifs <;> omega` after `BitVec.toInt_eq_toNat_of_lt` (`n.toNat < 2^63`
  since `x.toNat ≥ 2^63`).  Finish: `BofZ_mult_2p binop_nan _ 1` with
  `of_int (I32.repr 2)` rewritten to `BofZ (2^1)` (`decide`), then
  `BofZ_round_odd (unsigned x) 1`.
- `Float32'.int_round_odd_plus` (Floats.v:1288).  Statement with Mathlib's
  `Int.land`/`Int.lor` for Coq's `Z.land`/`Z.lor` (core Lean 4.32.1 has no
  bitwise `Int` operations at all; `Mathlib.Data.Int.Bitwise` provides
  `Int.land/lor` and `Int.testBit_land/lor`, with `Int.testBit` from
  Batteries).  Proof by `int_round_odd_bits` exactly as Coq, with three private
  bridges: `Ztestbit_eq_testBit : Zbits.Ztestbit x i = Int.testBit x i`
  (cases on `x`; the `negSucc` case is `Int.negSucc m >>> i = negSucc (m >>> i)`
  by `rfl` + parity `omega`), `testBit_neg_two_pow : Int.testBit (-(2^p)) i
  = decide (p ≤ i)` (`-(2^p) = negSucc (2^p - 1)` + `Nat.testBit_two_pow_sub_one`)
  and `land_two_pow_sub_one : Int.land n (2^p - 1) = n % 2^p` (Coq
  `Z.land_ones`; `ofNat` case by `Nat.and_two_pow_sub_one_eq_mod`, `negSucc`
  case: `Int.land (negSucc m) (ofNat j) = Nat.ldiff j m` is `rfl`, and
  `Nat.ldiff (2^p - 1) m = 2^p - (m % 2^p + 1)` by `Nat.testBit_ldiff` +
  `Nat.testBit_two_pow_sub_succ` + `Nat.testBit_mod_two_pow`; the modulus
  side is `Int.add_mul_emod_self_left` + `Int.emod_eq_of_lt`).  Coq's `C`/`D`/`E`
  are on the *natural* `r + (2^p - 1)` with `r := (n % 2^p).toNat`
  (`Nat.testBit_eq_decide_div_mod_eq`, `Nat.div_eq_of_lt_le (k := 1)`,
  `Nat.testBit_lt_two_pow`).
- `Float32'.of_long_round_odd` (Floats.v:1329).  `int_round_odd_plus 11`
  with the numerals `2^11 - 1 = 2047`, `-(2^11) = -2048` normalised; the
  `±2^64` bounds by `int_round_odd_exact` + `int_round_odd_le`; `Bconv_BofZ`
  with `integer_representable_n2p_wide 53 1024 q 11` (after `generalize` of
  the `if` quotient, `norm_num at` + `omega`); then `BofZ_round_odd n 11`.
- `Float32'.of_longu_double_2` / `of_long_double_2` (Floats.v:1359/1405).
  Coq's `Int64.bit_solve` block is the private **`unsigned_round_odd_mask`**:
  `unsigned ((n ||| (n &&& 2047 + 2047)) &&& repr (-2048)) = int_round_odd
  (unsigned n) 11`, by `int_round_odd_bits` with `Zbits.Ztestbit (unsigned y)
  i = y.getLsbD i` (`Ztestbit_natCast`), `BitVec.getLsbD_and/or/not/ofNat`
  (`repr (-2048) = ~~~ (2047#64)` by `decide`), and the low word's value
  `n.toNat % 2048 + 2047` (`BitVec.toNat_add_of_lt` — no `toNat_add`, see §4).
  `of_longu_double_2` is then `of_long_round_odd` + `congr 2` +
  `int_round_odd_plus`.  `of_long_double_2` additionally needs Coq's
  `eqmod_divides` step — `int_round_odd` commutes with `- 2^64` — which is
  `BitVec.toInt_eq_toNat_cond` on both words, `unfold int_round_odd`,
  `norm_num` to literals and `split_ifs at hm ⊢ <;> omega`.

## 2. Dropped

Nothing that was attempted.  No theorem is "genuinely stuck".

## 3. Still TODO

Nothing.  Every real-valued theorem of `Floats.v` is proved (§0), and the
`TODO(floats-wave4)` markers are gone from the file.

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

- **`norm_num` does not evaluate `2 ^ 1024`** (exponentiation threshold
  256): `2^64 ≤ 2^1024 - 2^(1024-53)` (the `hx` of `BofZ_round_odd`/
  `BofZ_mult_2p` at binary64) needs `set_option exponentiation.threshold 2048
  in norm_num`.  (`2^128` is under the threshold.)
- **No bitwise `Int` in core.**  `a &&& b` on `Int` does not even elaborate
  (`HAnd ℤ ℤ ?`); Mathlib's `Int.land`/`Int.lor` (`Mathlib.Data.Int.Bitwise`)
  are plain functions with `Int.testBit_land/lor` simp lemmas.
  `Int.land (negSucc m) (ofNat j) = Nat.ldiff j m` and
  `Int.testBit (negSucc m) i = !m.testBit i` are `rfl`.
- **`Int.shiftRight_negSucc` is Mathlib's `Int`-shift version** (`>>> (n : ℤ)`);
  for the core `HShiftRight Int Nat Int` used by `Zbits.Ztestbit`,
  `Int.negSucc m >>> i = Int.negSucc (m >>> i)` is `rfl`.
- **`simp` normalises `2 ^ 11` to `2048`** (`Nat.reducePow`/`Int.reducePow`),
  so side facts fed to `simp` must be stated with the literal.
- **`Nat.div_eq_of_lt_le`** needs `(k := 1)` explicitly, otherwise the
  `by omega` arguments run with a metavariable.
- `linear_combination` is not imported here; `linarith [h]` handles the
  product-of-atoms identities fine.
- **`BitVec.toNat_add_of_lt`** (`x.toNat + y.toNat < 2^w → (x + y).toNat = …`)
  avoids `BitVec.toNat_add`'s `% 2^64` entirely.

## 5. `#print axioms`

Every one of the 58 public theorems of the file
(`#print axioms` via a scratch file with `lake env lean`, deleted afterwards):

```
45 × [propext, Classical.choice, Quot.sound]
 6 × [propext, Quot.sound]        (of_intu_of_int_1, ox8000_0000_signed_unsigned,
                                   of_longu_of_long_1, of_int_of_long,
                                   of_intu_of_longu, of_intu_of_long)
 7 × [propext]                    (the cmp_of_comparison_* aliases)
```

The five wave-4 theorems (session B):

```
'LCC.Float.of_longu_of_long_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'LCC.Float32'.int_round_odd_plus' depends on axioms: [propext, Classical.choice, Quot.sound]
'LCC.Float32'.of_long_round_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
'LCC.Float32'.of_longu_double_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'LCC.Float32'.of_long_double_2' depends on axioms: [propext, Classical.choice, Quot.sound]
```

No `sorryAx`, nothing beyond `[propext, Classical.choice, Quot.sound]`.

The signed 64-bit word reconstruction bridge is now shared with the integer
port as `I64.ofwords_add''`; `Floats_reals.lean` consumes that theorem instead
of carrying a private duplicate proof.
