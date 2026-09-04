# Flocq IEEE754/BinarySingleNaN — wave 2a (shr_limit, Bmult, Bplus, Bminus)

*Status date: 2026-09-04.  Continues docs/progress/Flocq-BSN.md §4
("Frontier for wave 2").  Strategy: docs/flocq-strategy.md.*

New file: **`LCC/Flocq/Reals/BSN_Arith.lean`** (956 lines, 43 declarations).
Build:

```
~/.elan/bin/lake build LCC.Flocq.Reals.BSN_Arith
```

Green, with **no `sorry`, no `axiom`, no `native_decide`, no `bv_decide`,
no TODOs** — every item of the assignment is fully proved.

Import line for `LCC.lean` (NOT applied; add after
`import LCC.Flocq.Reals.BSN`):

```lean
import LCC.Flocq.Reals.BSN_Arith
```

The file imports `LCC.Flocq.Reals.BSN` and `LCC.Flocq.Reals.Operations`
(the latter for `Operations.F2R_mult`; it is *not* in BSN's transitive
closure).  **No existing file was edited.**

Coq sources of truth: `/home/degen2/lcc/flocq/IEEE754/BinarySingleNaN.v`,
`/home/degen2/lcc/flocq/IEEE754/Binary.v` (payload-carrying statements),
`/home/degen2/lcc/lib/IEEE754_extra.v` (commutativity laws).

## 1. What is proved (file order, with Coq line refs)

### §1 `shr_limit`
- `Nat_repeat_succ_inner` (Lean-only: `Nat.repeat f (n+1) a = Nat.repeat f n (f a)`),
- `shr_limit_aux` (Lean-only: the inner `induction (nat_of_P p)` of Coq's proof),
- **`shr_limit`** — BinarySingleNaN.v:1000.

### §2 `SF2B` transport lemmas (Coq: BinarySingleNaN.v:106–410)
`BinaryFloat.valid_binary_B2SF` (l.113), `is_nan_SF2B` (l.410),
`is_finite_SF2B` (l.364), `Bsign_SF2B` (l.343), `B2SF_SF2B` (l.106), plus
Lean-only `B2SF_of_is_nan`, `is_nan_eq_false_of_is_finite`.
(`B2R_SF2B` already exists in BSN.lean.)

### §3 Multiplication
Lean-only helpers `cond_Zopp_true/false`, `F2R_cond_Zopp_true/false`,
`abs_F2R_cond_Zopp`, `Rlt_bool_F2R_cond_Zopp`; then
- **`Bmult_correct_aux`** — BinarySingleNaN.v:1526,
- **`SFmul_correct`** — BinarySingleNaN.v:1595 (`Bmult_correct`, SF level),
- `BinaryFloat.B2R_of_is_nan` (Lean-only),
- **`BinaryFloat.Bmult_correct`** — Binary.v:950 (payload level).

### §4 Addition
- **`Fplus_naive_correct`** — BinarySingleNaN.v:1840,
- **`sign_plus_overflow`** — BinarySingleNaN.v:1864,
- Lean-only `generic_format_SF2R_finite`, `abs_SF2R_finite_lt_emax`,
  `Rcompare_F2R_cond_Zopp_false/true`, `@[simp] SpecFloat.sign_zero/infinity/finite`,
- **`SFadd_correct`** — BinarySingleNaN.v:1957 (`Bplus_correct`, SF level),
- **`BinaryFloat.Bplus_correct`** — Binary.v:1052 (payload level).

### §5 Subtraction
- `SpecFloat.opp` — BinarySingleNaN.v:445 (`Bopp`, SF level) with
  `SF2R_opp` (l.460), `is_finite_opp` (l.477), `sign_opp`, `valid_binary_opp`,
- `SFsub_eq_SFadd_opp` (Lean-only; `cases x <;> cases y <;> rfl`),
- **`SFsub_correct`** — BinarySingleNaN.v:2060 (`Bminus_correct`, SF level),
- **`BinaryFloat.Bminus_correct`** — Binary.v:1089 (payload level).

### §6 Commutativity (CompCert `lib/IEEE754_extra.v`)
`SFadd_comm`, `SFmul_comm` (Lean-only, structural), then
**`BinaryFloat.Bplus_commut`** (l.888) and **`BinaryFloat.Bmult_commut`**
(l.904), with CompCert's hypothesis `plus_nan x y = plus_nan y x`.

## 2. `#print axioms` (acceptance test, run on a scratch file, since deleted)

```
'LCC.Flocq.shr_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'LCC.Flocq.Bmult_correct_aux' depends on axioms: [propext, Classical.choice, Quot.sound]
'LCC.Flocq.SFmul_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'LCC.Flocq.BinaryFloat.Bmult_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'LCC.Flocq.Fplus_naive_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'LCC.Flocq.sign_plus_overflow' depends on axioms: [propext, Classical.choice, Quot.sound]
'LCC.Flocq.SFadd_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'LCC.Flocq.BinaryFloat.Bplus_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'LCC.Flocq.SFsub_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'LCC.Flocq.BinaryFloat.Bminus_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'LCC.Flocq.BinaryFloat.Bplus_commut' depends on axioms: [propext, Quot.sound]
'LCC.Flocq.BinaryFloat.Bmult_commut' depends on axioms: [propext, Quot.sound]
```

## 3. Adaptations (continuing Flocq-BSN.md §2)

- **Two-level statements.**  Each Coq `BinarySingleNaN.Bop_correct` is
  stated at the `SpecFloat` level (`SFmul_correct`/`SFadd_correct`/
  `SFsub_correct`: Coq's `B2R`/`is_finite`/`Bsign` are `SF2R`/
  `SpecFloat.is_finite`/`SpecFloat.sign`; the validity of the arguments that
  Coq's `binary_float` carries implicitly is an explicit hypothesis
  `valid_binary … = true`, and the validity of the result is an explicit
  first conjunct), and then at the payload level (`BinaryFloat.Bmult_correct`
  etc., Coq `Binary.v`) by transporting through `SF2B` with the §2 lemmas —
  the same pattern as BSN.lean's `binary_normalize_correct`.  The payload
  theorems take the NaN handler (`mult_nan`/`plus_nan`/`minus_nan`) exactly
  as `Binary.v` does.
- **Overflow branch with `B2SF`** instead of Coq's `B2FF` (as in
  `BofZ_correct`).
- **`Bmult`'s mantissa** is the kernel's `(mx.toNat : Int) * (my.toNat : Int)`
  (Coq: `Zpos (mx * my)`); `Bmult_correct_aux` is stated that way.
- **`szero`** is the kernel's `(m == .mode_DN)`; Coq's
  `match m with mode_DN => orb … | _ => andb … end` in the sign clause of
  `Bplus_correct` is kept as a Lean `match` (closed by `cases m <;> rfl`).
- **`Bminus` via `opp`.**  The kernel has no `SpecFloat` opposite, so
  `SpecFloat.opp` (Coq `BinarySingleNaN.Bopp`) is introduced here;
  `SFsub_eq_SFadd_opp` is `rfl` case-by-case and `SFsub_correct` is then
  `SFadd_correct` rewritten with `SF2R_opp`/`sign_opp`/`sub_eq_add_neg` —
  exactly Coq's `Bminus_correct` proof.
- **`shr_limit`**: Coq's `radix2 ^ (n - 1)` (`Z.pow`, `0` for negative
  exponents) is `Zpower radix2.val (n - 1)` (same convention).  The nested
  `Pos.iter`/`Z.of_nat` dance collapses because the kernel's `shr` is already
  `Nat.repeat shr_1 n.toNat`; the induction is on `k` with `n.toNat = k + 1`.
  `Nat_repeat_succ_inner` provides Coq's `iter_nat (S n) x = iter_nat n (f x)`
  orientation (Lean's `Nat.repeat` unfolds from the outside).
- **`Bplus_commut`/`Bmult_commut`** need no `B2SF_inj` (Coq's route): the
  kernel's `Bplus` is literally `SF2B (plus_nan x y) (SFadd … x.B2SF y.B2SF)`,
  so `rw [NAN, SFadd_comm]` closes it.

## 4. Proof notes / gotchas for the next agent

- **`shr_limit` is *not* used by `Bplus_correct`** in this Flocq version
  (`Bplus` goes through `binary_normalize`, so `binary_normalize_correct`
  suffices).  Its only Coq client is `Bfma_correct`
  (BinarySingleNaN.v:2545).  It is ported anyway, as assigned.
- **`Ordering` constructors are `lt, eq, gt`** (Coq `comparison` is
  `Eq, Lt, Gt`).  `cases h : Rcompare x 0` therefore yields the `lt` goal
  first — a transcription of Coq's `case Rcompare_spec` bullets in Coq order
  puts the `eq` reasoning under the wrong goal.
- **Don't `simp only [SpecFloat.sign]`** on a goal that still mentions
  `(binary_normalize …).sign`: it unfolds *that* occurrence into a `match`
  too, and the `rw [h.2.2]` from `binary_normalize_correct` no longer
  matches.  Use the constructor-level `@[simp]` lemmas
  `SpecFloat.sign_zero/infinity/finite` instead.
- **Don't `simp only [SFadd, …, SF2R_finite]` on a conjunction** whose
  second conjunct becomes `a = a`: simp closes it to `True` and shifts the
  `refine ⟨_, rfl, rfl, _⟩` shape.  For the zero-plus-finite cases,
  `SFadd … (S754_zero _) (S754_finite …)` is *definitionally* the finite
  operand, so `refine ⟨hy, rfl, rfl, ?_⟩` works with no unfolding at all.
- **Explicit arguments to `round_ge_generic`/`round_le_generic`**: with
  `_ _` for `x y` and a `by linarith` side proof, elaboration picks the
  metavariables from the side goal and produces nonsense (`round (|round …|)`).
  `generalize F2R … = X at *` first, then pass `(-Y) (X + -Y)` explicitly.
- `cond_Zopp` should *not* be unfolded with `simp only [cond_Zopp]` — it
  leaves `if false = true then …`; use `cond_Zopp_true/false` (`rfl` lemmas
  added here) or `F2R_cond_Zopp_true/false`.
- `Operations.F2R_mult` lives in namespace `LCC.Flocq.Operations` and
  `Operations.lean` is not imported by `BSN.lean` — import it explicitly.
- `Rcompare` on a signed kernel float: `Rcompare_F2R_cond_Zopp_false = .gt`,
  `…_true = .lt` — both `rw`-friendly on the discriminant of a `match`.
- `generalize … at *` (Lean core) is fine here; `set` was not needed.

## 5. Frontier after this wave

Untouched from Flocq-BSN.md §4: `Bdiv_correct_aux`/`Bdiv_correct`,
`Bsqrt_correct_aux`/`Bsqrt_correct`, `Bfma_correct` (needs `shr_limit`,
now available), `Bcompare_correct`/`Beqb`/`Bltb`/`Bleb`, `erase_correct`,
the rest of CompCert `IEEE754_extra` (`ZofB_correct`, `Bconv_correct`,
`Bmult2_Bplus`, …).  The two-level (`SF*_correct` → `BinaryFloat.*_correct`)
pattern and the §2 `SF2B` transport lemmas are meant to be reused verbatim.
