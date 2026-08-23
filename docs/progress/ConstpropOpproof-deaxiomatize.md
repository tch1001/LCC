# `LCC/X86/ConstpropOpproof.lean` — removing all 10 `native_decide` uses

Status: **done**. The file contains no `native_decide`, `bv_decide`, `sorry`,
or `axiom`. `~/.elan/bin/lake build LCC.X86.ConstpropOpproof` is green, and

    #print axioms LCC.ConstpropOpproof.make_mulfimm_correct_2
    #print axioms LCC.ConstpropOpproof.make_mulfsimm_correct_2
    #print axioms LCC.ConstpropOpproof.make_mulfimm_correct
    #print axioms LCC.ConstpropOpproof.make_mulfsimm_correct
    #print axioms LCC.Float.mul2_add
    #print axioms LCC.Float32'.mul2_add

each report exactly `[propext, Classical.choice, Quot.sound]`.

No theorem statement was weakened. Only the *private* helper `two` (a local
copy of the `Floats.v` constant `2.0`) changed its definitional shape; it is
still pinned to the right value by the unchanged private lemma
`of_int_two : of_int (I32.repr 2) = two`.

## What the 10 sites were, and what replaced them

| # | Site (old) | Replacement |
|---|---|---|
| 1,2 | `Float.two` / `Float32'.two`: `bounded prec emax (Pos.ofNat2 (2^k)) e = true` by `native_decide` | new private lemma `two_bounded` (pure `digits2` arithmetic + `omega`) |
| 3,4 | `Float.of_int_two` / `Float32'.of_int_two` by `native_decide` | structured unfolding of `BofZ`/`binary_normalize`/`binary_round` + new `binary_round_aux_exact` |
| 5,6 | `(Pos.ofNat2 4503599627370496).toNat = …` / `(Pos.ofNat2 8388608).toNat = …` | eliminated: mantissa is now a shift, `pos_shift_toNat` does the work |
| 7,8 | `(2:Int)^51 = 2251799813685248` / `(2:Int)^22 = 4194304` | eliminated for the same reason (no decimal literal appears any more) |
| 9,10 | `(Float.of_int (I32.repr 2)).is_nan = false` (in `make_mulfimm_correct_2` / `make_mulfsimm_correct_2`) | `rw [Float.of_int_two]; rfl` |

## Why `native_decide` was there, and the key idea

`Pos.ofNat2 : Nat → Pos` (LCC/Flocq/Bits.lean) is defined by **well-founded**
recursion on `n/2`. Its equation compiles to `WellFounded.fix`, so the *kernel*
cannot reduce `Pos.ofNat2 (2^52)` — whnf gets stuck on the opaque `Acc.rec`.
Plain `decide` therefore fails (it does not merely get slow), which is why the
original author reached for `native_decide`, whose compiled evaluator has no
such problem.

The fix is to never ask the kernel to evaluate `Pos.ofNat2` on a literal:

* Represent the mantissa of `2.0` as a **shift** instead:
  `private def twoMant : Pos := (Pos.xO Pos.xH).shiftl_nat 51` (and `22` for
  binary32). `Pos.shiftl_nat` is structural, so it reduces cheaply, and the
  file's existing `pos_shift_toNat` / `pos_shift_digits` lemmas give its
  `toNat` and `digits2` symbolically (`2·m·2^k`, `digits2 m + k`) — no big
  decimal literal ever enters a proof term.
* Where `Pos.ofNat2` genuinely appears in the *definitions* being unfolded
  (`Flocq.binary_normalize` calls `Pos.ofNat2 mz.toNat`, `binary_round_aux`
  calls `Pos.ofNat2 mrs''.shr_m.toNat`), rewrite it away with the existing
  `Pos.ofNat2_toNat : Pos.ofNat2 p.toNat = p` rather than computing it.

## New private lemmas added to the file

* `shr_fexp_exact` — on a `bounded` mantissa/exponent pair the alignment shift
  is by zero (this is the real-number-free half of Coq's
  `binary_round_aux_correct'`).
* `binary_round_aux_exact` — hence `binary_round_aux prec emax mode_NE s
  (m.toNat) e loc_Exact = .S754_finite s m e` for `bounded prec emax m e`.
  (Both are transcriptions of the same-named private lemmas in
  `LCC/Flocq/FloatConv.lean`; they had to be duplicated because those are
  `private` there and this task was scoped to a single file. If someone later
  de-privatises the FloatConv copies, delete these two.)
* `two_bounded {prec emax} (k e)` — `bounded prec emax ((Pos.xO Pos.xH).shiftl_nat k) e`
  whenever `e = -k`, `prec = k+2` and `e ≤ emax - prec`: i.e. `2.0` is a
  canonical, in-range datum in any such format. Instantiated at
  `(k,e,prec,emax) = (51,-51,53,1024)` and `(22,-22,24,128)`.

## Shape of the `of_int_two` proof (both formats)

    of_int (I32.repr 2)
      = BofZ (I32.signed (I32.repr 2))         -- definition
      = BofZ 2                                 -- `by decide` on a 32-bit literal
      = binary_normalize mode_NE 2 0 false     -- definition
      -- Flocq.binary_normalize: 2 ≠ 0, 0 < 2, and `Pos.ofNat2 (2:Int).toNat = xO xH`
      = binary_round prec emax mode_NE false (xO xH) 0
      -- `shl_align_fexp prec emax (xO xH) 0 = (twoMant, -k)`  (`by decide`, see below)
      = binary_round_aux prec emax mode_NE false twoMant.toNat (-k) loc_Exact
      = .S754_finite false twoMant (-k)        -- `binary_round_aux_exact`
    then the `binary_normalize` wrapper's `dif_pos` closes by `rfl`.

## About the remaining `decide`s (all kernel-cheap)

Five small `decide`s remain per format, all on closed literal arithmetic:
`(2:Int) ≠ 0`, `0 < (2:Int)`, `I32.signed (I32.repr 2) = 2`, the three side
conditions of `two_bounded`, and
`shl_align_fexp 53 1024 (Pos.xO Pos.xH) 0 = (twoMant, -51)`. The last one is
the only non-trivial one: it builds a 52-constructor `Pos` by structural
recursion and compares it with `DecidableEq Pos` — a few hundred kernel steps.
Measured cost: the whole float prelude of the file (through `end Float32'`,
341 lines) elaborates **and kernel-checks in 0.6 s**; the full 2576-line file
in 15 s.

Do **not** replace these with `decide` on anything mentioning `Pos.ofNat2` — see
the well-founded-recursion note above; it will fail (or, worse, blow up) rather
than just being slow.

## Gotchas for the next agent on this file

* `Float`/`Float32'` here are `Flocq.Binary64`/`Binary32`, i.e. the
  payload-carrying `BinaryFloat prec emax`. The `bounded … = true` field is a
  `Prop`, so proof irrelevance makes any two `two`-like constants with equal
  mantissa/exponent definitionally equal — you never need to match the exact
  proof term.
* `Pos.ofNat2` is kernel-opaque (WF recursion). `Pos.shiftl_nat`,
  `Pos.digits2`, `Pos.toNat` are structural and reduce fine.
* The four `mul2_add_*` case lemmas rely on `SFmul` producing the mantissa
  product `(mx.toNat : Int) * (my.toNat : Int)`; changing `two`'s definition
  changes the right-hand factor, which is why `hmant` is stated in terms of
  `twoMant.toNat` now.
* `LCC/Flocq/FloatConv.lean` has private lemmas (`binary_round_aux_exact`,
  `binary_normalize64_of_small`, …) that overlap with the helpers here; the
  clean long-term fix is to export them from the Flocq layer and drop the
  duplicates.
