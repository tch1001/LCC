# IEEE754_extra — the real-valued half (`LCC/Lib/IEEE754_extra_reals.lean`)

*Wave 2026-09-04. The agent that wrote the file died on a session limit
after its last fix; the orchestrator verified the result and wrote this note
from the file's own header and declaration list.*

Source: `/home/degen2/lcc/lib/IEEE754_extra.v`. Companion of the Mathlib-free
kernel half `LCC/Lib/IEEE754_extra.lean`, whose nine `TODO(flocq-reals)`
blocks this file discharges (except the items listed under "left" below).

Build: `~/.elan/bin/lake build LCC.Lib.IEEE754_extra_reals` — green,
1,110 lines, 38 declarations, no `sorry`/`axiom`/`native_decide`/`bv_decide`.
Imports: `LCC.Lib.IEEE754_extra`, `LCC.Flocq.Reals.BSN`, `Round_NE`, `CalcDiv`.
Import line for `LCC.lean` (applied): `import LCC.Lib.IEEE754_extra_reals`.

## Proved
- `Bsign_pos0`, `B2R_inj_pos0`.
- `integer_representable` (def) + `integer_representable_n2p`, `_2p`, `_opp`,
  `_n2p_wide`, `_n`, `round_int_no_overflow`.
- `BofZ_finite`, `BofZ_representable`, `BofZ_exact`, `BofZ_finite_pos0`,
  `BofZ_finite_equal` (`BofZ_correct` itself is BSN.lean §11).
- `ZofB_correct`, `Ztrunc_range_pos`, `Ztrunc_range_zero`, `ZofB_range_pos`,
  `ZofB_range_neg`, `ZofB_range_zero`, `ZofB_range_nonneg`, `ZofBofZ_exact`,
  `Zfloor_minus`, `ZofB_range_correct`.
- `Bexact_inverse_correct` (full statement incl. the `B2R` conjuncts).
- The source-backed `Bexact_inverse_result_shape` invariant in the kernel
  half, characterizing every successful inverse result as a finite float with
  the expected mantissa and reciprocal exponent.
- `Bconv_correct`, `Bconv_widen_exact`, `Bconv_BofZ`, `ZofB_Bconv`,
  `ZofB_range_Bconv`, `Bconv_narrow_widen`.
- `Zpower_log`, `bpow_log_pos`, `bpow_log_neg`, `round_integer_overflow`,
  `round_NE_underflows`, `round_integer_underflow`, `Bparse_correct`
  (via a private `SFdiv_core_round_correct` built from `Fdiv_core_correct` +
  `binary_round_aux_correct'`, so the file does not depend on the wave-2
  `BSN_DivSqrt`).

`#print axioms` (orchestrator, on `Bparse_correct`, `Bconv_correct`,
`ZofB_range_correct`, `ZofB_correct`, `Bexact_inverse_correct`, `BofZ_exact`,
`Bconv_narrow_widen`, `Bsign_pos0`): `[propext, Classical.choice, Quot.sound]`.

## Adaptations
See the file header: Nat `prec`/`emax` with `PrecGt0`/`PrecLtEmax`;
`2^emax - 2^(emax-prec)` with Nat subtraction in the exponent (agrees because
`prec < emax`); `Zpos m = ((m.toNat : Nat) : Int)`; `IZR n = (n : ℝ)`;
overflow branches via `B2SF`; `Bparse_correct`'s overflow branch stated as
`Bparse b m e = B754_infinity false` (stronger than Coq's `B2FF` form);
`Z.log2`/`Z.log2_up` are the kernel's `Zlog2`/`Zlog2_up`, specified from
core `Nat.log2` lemmas.

## Left (with the file's TODO markers)
- The former `TODO(flocq-reals-wave3)` group is now proved in
  `LCC/Lib/IEEE754_extra_reals2.lean`: `BofZ_plus`, `BofZ_minus`,
  `BofZ_mult`, `BofZ_mult_2p`, `ZofB_minus`, `ZofB_range_minus`,
  `Bmult2_Bplus`, `Bdiv_mult_inverse`, and `Bcompare_Bconv_widen`.
- `TODO(flocq-reals)`: `round_odd_flt`, `round_odd_fix`, `Zrnd_odd_int`,
  `BofZ_round_odd` — need `Prop/Round_odd.v`; being ported in
  `LCC/Flocq/Reals/Round_odd.lean` + `LCC/Lib/IEEE754_extra_odd.lean`.
