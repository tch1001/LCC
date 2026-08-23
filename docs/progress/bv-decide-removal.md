# Removing `bv_decide` from the x86 proof modules

Status: **done** — all 9 `bv_decide` call sites in the four target modules are
gone and replaced by ordinary kernel-checked proofs. No `sorry`, no `axiom`, no
`native_decide`, no `decide` on large bitvector terms. No theorem statement was
weakened.

## Why

`bv_decide` discharges bitvector goals with an external SAT solver and records
the result through `Lean.ofReduceBool` / the native-evaluation axiom
(`_native.bv_decide.ax`), which puts the SAT solver and Lean's compiler into the
trusted base. Three of the nine sites were reachable from
`LCC.Compiler.transf_c_program_correct`.

## Sites repaired

| File | Declaration(s) |
| --- | --- |
| `LCC/X86/SelectOpproof.lean` | `one_bits_decomp_local` |
| `LCC/X86/SelectLongproof.lean` | `one_bits64_decomp` |
| `LCC/X86/SelectDivproof.lean` | `one_bits64_decomp` |
| `LCC/X86/SplitLongproof.lean` | `high64_mul_high64`, `high64_mul_low64`, `low64_mul_high64`, `ofwords_sum`, `add_high_words`, `decompose_cmp` |

## How

### One-bits decomposition (`SelectOpproof`, `SelectLongproof`, `SelectDivproof`)

CompCert (`Integers.v`) proves `Int.one_bits_decomp` through the `Z_one_bits`
summation theory. The Lean `one_bits` is
`((List.range w).filter (x.getLsbD ·)).map (repr ·)`, so the same fact is proved
here by a direct induction on the prefix length `k`:

```
((List.range k).filter (fun j => x.getLsbD j)).foldr (fun j acc => g j + acc) 0#w
  = BitVec.ofNat w (x.toNat % 2 ^ k)      -- for any g with g j = 1#w <<< j (j < w)
```

Supporting lemmas added privately to each of the three files:

* `foldr_bits_init` — pulls the accumulator out of a `+`-fold;
* `one_shiftLeft_eq` — `1#w <<< k = BitVec.ofNat w (2 ^ k)`;
* `foldr_bits_gen` — the induction above (`List.range_succ` + `Nat.mod_pow_succ`
  + `Nat.testBit_eq_decide_div_mod_eq`);
* `foldr_bits_all` — the `k = w` instance, which is exactly `x` because
  `x.toNat < 2 ^ w`.

The `g`-parameterisation is what lets the same lemma serve the 32-bit shape
(`I32.shl I32.one (I32.repr j)`) and the 64-bit shape
(`I64.shl' I64.one (I32.repr j)`): the side condition `g j = 1#w <<< j` for
`j < w` is discharged by `(I32.repr j).toNat = j` for `j < 64 < 2 ^ 32`.

### `SplitLongproof` word arithmetic

Two `toNat` bridges do all the work:

* `toNat_low64 : (low64 x).toNat = x.toNat`
* `toNat_high64 : (high64 x).toNat = x.toNat * 2 ^ 32`  (no wraparound, since
  `x.toNat < 2 ^ 32`)

With them the three product lemmas are `Nat` facts
(`Nat.mul_mul_mul_comm`, `Nat.mul_mod_left`, `Nat.mul_mod_mul_right`),
`ofwords_sum` follows from the existing `I64.ofwords_add'`, and `add_high_words`
follows from the new `high64_add` (additivity of `high64`),
`I64.ofwords_recompose`, and a small `add_shuffle` AC step.

### `decompose_cmp`

New private lemmas:

* `toNat_append32 : (hi ++ lo).toNat = hi.toNat * 2 ^ 32 + lo.toNat`
* `toInt_append32 : (hi ++ lo).toInt = hi.toInt * 2 ^ 32 + lo.toNat`
  (via `BitVec.toInt_eq_msb_cond` + `BitVec.msb_append`)
* `append_eq_iff`, `slt_append` (signed on the high half, unsigned on the low
  half), `not_slt_swap`

Each comparison case then reduces to linear integer arithmetic over
`hi.toInt`/`lo.toNat` and is closed by `omega`, after `by_cases` on
`hi₁ = hi₂`.

## Verification

`~/.elan/bin/lake build` is green (142 jobs). `#print axioms` on the repaired
declarations (run on verbatim copies of the four files with `#print axioms`
appended, so private names resolve):

```
'_private._stdin.0.LCC.SelectOpproof.one_bits_decomp_local' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.LCC.SelectOpproof.foldr_bits_all' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.LCC.SelectLongproof.one_bits64_decomp' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.LCC.SelectDivproof.one_bits64_decomp' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.LCC.SplitLongproof.high64_mul_high64' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.LCC.SplitLongproof.high64_mul_low64' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.LCC.SplitLongproof.low64_mul_high64' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.LCC.SplitLongproof.ofwords_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.LCC.SplitLongproof.add_high_words' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.LCC.SplitLongproof.decompose_cmp' depends on axioms: [propext, Classical.choice, Quot.sound]
```

And the top-level theorem:

```
'LCC.Compiler.transf_c_program_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`grep -rn bv_decide LCC/` is now empty.

## Follow-up for the `LCC/Lib/Integers.lean` owner (not done here — that file
was off-limits for this task)

The generic bit-decomposition lemmas (`foldr_bits_init`, `one_shiftLeft_eq`,
`foldr_bits_gen`, `foldr_bits_all`) are currently duplicated privately in
`SelectOpproof.lean`, `SelectLongproof.lean` and `SelectDivproof.lean`. They
belong in `LCC/Lib/Integers.lean`, where they would also let the
`-- TODO: one_bits_decomp` comment (line ~1586, next to `I32.one_bits_range`)
be discharged as the real CompCert `Int.one_bits_decomp` /
`Int64.one_bits_decomp`. Suggested shared statement:

```lean
theorem foldr_bits_all {w : Nat} (g : Nat → BitVec w) (x : BitVec w)
    (hg : ∀ j, j < w → g j = (1#w) <<< j) :
    ((List.range w).filter (fun j => x.getLsbD j)).foldr
      (fun j acc => g j + acc) 0#w = x
```

Once that lands, the three private copies should be deleted and the three
`one_bits*_decomp` proofs reduced to a single `exact` each.
