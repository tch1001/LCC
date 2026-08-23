# Constpropproof de-axiomatization + new LCC/Lib/IEEE754_extra.lean

Agent wave 2026-08-23. Files touched: `LCC/Backend/Constpropproof.lean` (one
proof step), `LCC/Lib/IEEE754_extra.lean` (new). `LCC.lean` was **not** edited
— see "Integration" below.

## Task 1 — the `native_decide` in `transf_ros_correct` is gone

`LCC/Backend/Constpropproof.lean:276` proved the side condition
`POfs.eq POfs.zero POfs.zero = true` by `native_decide`, which pulled
`Lean.ofReduceBool` into the trusted base of every theorem downstream of
`transf_ros_correct` (and hence of `LCC.Compiler.transf_c_program_correct`).

`POfs.eq`/`POfs.zero` are `I64.eq`/`I64.zero` (Values.lean), and
`LCC/Lib/Integers.lean:2716` already has `I64.eq_true (x) : eq x x = true`
(proved by `simp [eq]`, i.e. `beq_self_eq_true`). The whole fix is:

```lean
have heqzero : POfs.eq POfs.zero POfs.zero = true :=
  I64.eq_true POfs.zero
```

This mirrors Coq, where `Constpropproof.transf_ros_correct` discharges the
same guard with `Ptrofs.eq_true` (a functor-instantiated `dec_eq_true`) — no
computation escape.

Verification (`lake env lean` on a scratch file):

```
'LCC.Constpropproof.transf_ros_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`~/.elan/bin/lake build LCC.Backend.Constpropproof` is green. `Constpropproof`
now contains no `native_decide`/`bv_decide`/`sorry`/`axiom` at all.

Note for the orchestrator: `transf_ros_correct` is clean, but the *module's*
other proofs still route through `LCC/X86/ConstpropOpproof.lean` and
`LCC/Common/Globalenvs.lean`, which were assigned to other agents in this wave.

## Task 2 — `LCC/Lib/IEEE754_extra.lean` (new, 674 lines, builds green)

`lib/IEEE754_extra.v` has 77 declarations. Almost all its *theorems* are stated
with Flocq's `B2R : binary_float → R`, `round`, `generic_format` or `Ztrunc`;
LCC has no real-number layer and no Mathlib (docs/flocq-strategy.md §2), so
those statements cannot even be written, let alone proved. This port therefore
covers the **real-free fragment**, fully proved, and lists every dropped
declaration as an explicit `-- TODO(flocq-reals)` comment in the file.

Axiom check: every new theorem depends only on
`[propext, Classical.choice, Quot.sound]` (most on a subset).

### Ported and proved here (21 CompCert declarations + helpers)

| CompCert name | Notes |
|---|---|
| `is_finite_not_is_nan`, `is_finite_strict_finite` | structural |
| `is_finite_pos0` | + new helper `is_finite_of_is_finite_pos0` |
| `Beq_dec` | alias of the `DecidableEq` instance in `LCC/Flocq/Binary.lean` |
| `int_upper_bound_eq` | `Nat` exponents, hypothesis `prec ≤ emax` |
| `int_round_odd` | `p.toNat` shift; Lean's Euclidean `/`,`%` match Coq's `Z.div`/`Z.modulo` for the positive divisor `2^p` |
| `int_round_odd_exact` | |
| `int_round_odd_le` | Coq goes through `Zrnd_le`/`Zrnd_odd` (reals); reproved directly on quotients/remainders |
| `int_round_odd_shifts` | `Z.lor _ 1` has no core-Lean counterpart; written with `Zlor_one n := if n % 2 = 1 then n else n + 1`, which is exactly the identity Coq's own proof asserts |
| `int_round_odd_bits` | needed `Z.bits_inj'`; proved as a private `Ztestbit_ext` from `Zbits.eqmod_same_bits` (+ `Ztestbit_shift`, `Ztestbit_mul_pow2_low/high`, Coq's `Z.shiftl_spec_low/high`) |
| `ZofB_range_inversion` | + `ZofB_range_intro`, the real-free half of `ZofB_range_correct` |
| `Bplus_commut`, `Bmult_commut` | Coq's proofs are structural; needed new `SFadd_comm`/`SFmul_comm`/`Fplus_naive_comm` on `LCC/Flocq/Round.lean`'s `SpecFloat` pipeline |
| `Bexact_inverse_mantissa` (+`_value`, `_digits2_pos`) | `Pos.shiftl_nat .xH (prec-1)`; helpers `toNat_shiftl_nat`, `digits2_shiftl_nat` (the private ones in `LCC/Flocq/FloatConv.lean`, re-proved public) |
| `bounded_Bexact_inverse` | iff, as in Coq |
| `Bexact_inverse` | re-checks the decidable `bounded` instead of Coq's `Program` obligation; `Bexact_inverse_total` proves the check never fails, i.e. that this agrees with Coq's definition |
| `pos_pow`, `pos_pow_spec` | deviation: computed as `Pos.ofNat2 (x.toNat ^ y.toNat)` instead of Russian-peasant exponentiation (same positive, by `pos_pow_spec`) |
| `Bparse` | full three-branch definition, incl. the `SFdiv` round-to-odd branch via a local `BSN2B'`; needs `Zlog2`/`Zlog2_up` (Coq stdlib), also defined here |

Partial: `Bexact_inverse_correct` — the `is_finite_strict`/`Bsign` conjuncts are
proved as `Bexact_inverse_correct_finite_sign`; the `B2R f' = / B2R f` and
`B2R f ≠ 0` conjuncts are dropped (reals).

The definitions `BofZ`, `ZofB`, `ZofB_range`, `Bconv` were **already** ported in
`LCC/Flocq/Round.lean` (same `LCC.Flocq.BinaryFloat` namespace) and are not
duplicated.

### Validation

`Bparse` is the only new nontrivial computation, and it drives the whole
`SFdiv`/`binary_round` pipeline. A `#guard` block at the end of the file checks
it against x86-64 hardware doubles: `3e0`, `125e-3`, `1e-1` (0x3FB999999999999A),
`123456789e-5` (0x40934A4584F4C6E7), `1e400` (+∞), `1e-400` (+0.0), plus four
`int_round_odd` cases. All pass; whole-file elaboration is ~3 s.

### Dropped, with reason (all `TODO(flocq-reals)` in-file)

Everything below is stated in Coq over ℝ (`B2R`, `round`, `generic_format`,
`Ztrunc`, `bpow`, `Rlt_bool`, `IZR`) and is unreachable without a Mathlib-grade
real-analysis layer:

* `Bsign_pos0`, `B2R_inj_pos0`;
* `integer_representable` (its second conjunct *is* `generic_format`) and
  `integer_representable_{n2p,2p,opp,n2p_wide,n}`, `round_int_no_overflow`;
* `BofZ_{correct,finite,representable,exact,finite_pos0,finite_equal,plus,
  minus,mult,mult_2p,round_odd}`, `round_odd_flt`, `round_odd_fix`,
  `Zrnd_odd_int`;
* `ZofB_correct`, `Ztrunc_range_{pos,zero}`,
  `ZofB_range_{pos,neg,zero,nonneg,correct,minus}`, `ZofBofZ_exact`,
  `Zfloor_minus`, `ZofB_minus`;
* `Bmult2_Bplus`, `Bdiv_mult_inverse`;
* `Bparse_correct` and its auxiliaries `Zpower_log`, `bpow_log_pos`,
  `bpow_log_neg`, `round_integer_overflow`, `round_NE_underflows`,
  `round_integer_underflow`;
* `Bconv_correct`, `Bconv_widen_exact`, `Bconv_BofZ`, `ZofB_Bconv`,
  `ZofB_range_Bconv`, `Bcompare_Bconv_widen`, `Bconv_narrow_widen` — note that
  the two instances the x86 selection proof actually needs are already proved
  constructively at binary32/binary64 in `LCC/Flocq/FloatConv.lean`.

That is 25/77 declarations covered (21 here + 4 already in `Round.lean`) plus
one partial; the remaining 51 are the real-valued theorem surface, i.e. exactly
Stage 2 of docs/flocq-strategy.md §3.

## Integration (orchestrator action needed)

* Add `import LCC.Lib.IEEE754_extra` to `LCC.lean` — it fits right after
  `import LCC.Flocq.Round` (line 32), before `import LCC.Lib.Floats`; the module
  imports only `LCC.Flocq.Round` and `LCC.Lib.Zbits`, and co-imports cleanly
  with `LCC.Lib.Floats` and `LCC.Flocq.FloatConv` (checked: no name clashes).
* `LCC/Lib/Floats.lean`'s two remaining TODOs (`from_parsed`, `exact_inverse`,
  lines 519 and 735) can now be closed: they are
  `BinaryFloat.Bparse` and `BinaryFloat.Bexact_inverse` at
  `(53,1024)`/`(24,128)`. Floats.lean was not edited (another agent owns it).
* `LCC/X86/SelectDiv.lean:291` has a `private def exact_inverse` that is
  *verbatim* this file's `Bexact_inverse`; it can be replaced by it once
  Floats.lean exports `Float.exact_inverse`.

## Gotchas for the next agent on these files

* No Mathlib tactics: `by_contra`, `set … with`, `positivity`, `tauto`, `ring`
  are all unavailable. Use `Classical.byContradiction`, plain `have`, explicit
  `Int.*` lemmas.
* Core Lean has **no** `Int.testBit`, no `Int.lor`, no `Int` bitwise anything.
  `LCC/Lib/Zbits.lean`'s `Ztestbit`/`eqmod_same_bits` are the substitute; this
  file adds `Ztestbit_ext` (bit extensionality) on top of them.
* `omega` atomizes nonlinear subterms such as `d * (x / d)`, so
  `Int.mul_ediv_add_emod x d` + `omega` handles most div/mod reasoning — but
  `a * d ≤ b * d` must be closed with `Int.mul_le_mul_of_nonneg_right`.
* `simp only [SFadd]`-style case bashes over `SpecFloat` need
  `first | rfl | (rename_i a b; cases a <;> cases b <;> rfl) | simp only [comm lemmas]`;
  the overlapping `| .S754_nan, _ | _, .S754_nan =>` patterns do not reduce with
  `rfl` alone in the sign-dependent branches.
* `#guard` blocks are kernel-evaluated on every build; the six `Bparse` checks
  cost well under a second, but do not add large-mantissa cases here (put those
  in `LCC/Flocq/Tests.lean`, which is standalone).
