/-
  LCC — Lean C Compiler
  Port of Flocq's computable IEEE-754 rounding and arithmetic pipeline
  (DEFINITIONS only; `*_correct` theorems come with the Stage-2 proof effort,
  see docs/flocq-strategy.md §3).

  Sources of truth, per definition (cited in each doc comment):
    Coq stdlib `Floats/SpecFloat.v`                  — the proof-free computable pipeline
      (`shr_record`, `shr_1`, `shr`, `shl_align`, `binary_round`, `binary_normalize`,
       `SFdiv_core_binary`, `SFsqrt_core_binary`, `new_location*`, and the `SF*` ops;
       SpecFloat hard-codes round-to-nearest-even).
    /home/degen2/lcc/flocq/IEEE754/BinarySingleNaN.v (Flocq 4.2.2) — the same pipeline
      *parameterized by a rounding mode* (`mode`, `choice_mode`, `overflow_to_inf`,
      `binary_overflow`, `binary_fit_aux`, `binary_round_aux`, and the mode-taking
      `Bplus`/`Bminus`/`Bmult`/`Bdiv`/`Bsqrt`/`Bfma`).  We port the mode-parameterized
      versions; stdlib's `SFadd` etc. are our `SFadd _ _ .mode_NE` etc.
    /home/degen2/lcc/flocq/Calc/Round.v              — `cond_incr`, `round_N`,
      `round_sign_DN`, `round_sign_UP` (the `choice_mode` building blocks).
    /home/degen2/lcc/flocq/Calc/Operations.v         — `Falign`, `Fplus`, `Fmult`
      (exact float arithmetic used by `Bfma`).
    /home/degen2/lcc/flocq/IEEE754/Binary.v          — the payload-carrying operations
      (`Bplus plus_nan m x y := BSN2B (plus_nan x y) (Bplus m (B2BSN x) (B2BSN y))`, …).
    /home/degen2/lcc/lib/IEEE754_extra.v (CompCert)  — `BofZ`, `ZofB`, `ZofB_range`, `Bconv`.

  Global conventions and deviations (see also LCC/Flocq/Binary.lean):
  - Coq `Z` is Lean `Int`, `positive` is `LCC.Pos`, `comparison` is `Ordering`.
  - Where Coq case-splits on the constructors `Z0`/`Zpos`/`Zneg` of `Z`, we test the
    sign and convert magnitudes with `Pos.ofNat2`/`Int.natAbs` (Lean's `Int` is not a
    binary representation).  Likewise `Z.shiftl m s` (for `s ≥ 0`) is written
    `m * 2 ^ s.toNat` (Coq `Z.shiftl_mul_pow2`), `Zpos (Pos.mul mx my)` is written as
    multiplication of the `Int` images, and `Z.sqrtrem` is `Nat.sqrt` + a subtraction.
  - Flocq builds well-formed results via `..._correct` proofs (`SF2B _ (proj1 …)`).
    This file proves the integer-only validity projections for overflow, fitting,
    rounding, and normalization and exposes proof-carrying materializers.  The
    legacy total interfaces still accept unconstrained format parameters or an
    arbitrary `SpecFloat`; those boundaries necessarily retain their checks for
    invalid inputs (the Flocq section hypotheses are not present in their types).
-/

import LCC.Flocq.Binary
import LCC.Flocq.Bits

namespace LCC

/-! ## Additions to `Pos` needed by the rounding pipeline -/

namespace Pos

/-- Coq stdlib `Pos.div2` (`BinPosDef`): halve, sending `1` to `1`. -/
def div2 : Pos → Pos
  | .xH => .xH
  | .xO p => p
  | .xI p => p

/-- Coq stdlib `Pos.shiftl_nat`: left shift, `nat_rect _ p (fun _ => xO)`. -/
def shiftl_nat (p : Pos) : Nat → Pos
  | 0 => p
  | n + 1 => .xO (shiftl_nat p n)

/-- Coq stdlib `Pos.shiftr_nat`: right shift, `nat_rect _ p (fun _ => div2)`
    (right shift of `1` stays at `1`). -/
def shiftr_nat (p : Pos) : Nat → Pos
  | 0 => p
  | n + 1 => div2 (shiftr_nat p n)

/-- Coq stdlib `Pos.lor` (`BinPosDef`): bitwise or. -/
def lor : Pos → Pos → Pos
  | .xH, .xO q => .xI q
  | .xH, q => q
  | .xO p, .xH => .xI p
  | .xI p, .xH => .xI p
  | .xO p, .xO q => .xO (lor p q)
  | .xO p, .xI q => .xI (lor p q)
  | .xI p, .xO q => .xI (lor p q)
  | .xI p, .xI q => .xI (lor p q)

end Pos

namespace Flocq

/-! ## Misc `Z` helpers -/

/-- Coq `Zaux.cond_Zopp`: negate when the boolean (a sign) is set. -/
def cond_Zopp (b : Bool) (m : Int) : Int := if b then -m else m

/-- Coq `SpecFloat.Zdigits2` (= Flocq `Digits.Zdigits radix2`): number of binary
    digits of `|n|`, `0` for `0`.  Deviation: Coq matches the `Z` constructors and
    applies `digits2_pos` to the mantissa; we go through `Int.natAbs` and
    `Pos.ofNat2` (LCC/Flocq/Bits.lean) to reach the same `digits2_pos`. -/
def Zdigits2 (n : Int) : Int :=
  if n = 0 then 0 else ((Pos.ofNat2 n.natAbs).digits2.toNat : Int)

/-! ## The proof-free float shape used by the pipeline

    Coq stdlib `SpecFloat.spec_float`, which is also exactly Flocq's
    `BinarySingleNaN.binary_float` with the `bounded` proof erased.
    (Not the same as `FullFloat` from Binary.lean: NaNs carry no payload here —
    payloads re-enter through the NaN handlers of the `Binary.v`-level ops.) -/

/-- `(p <<< n).toNat = p.toNat * 2 ^ n`.

    Shared home for a fact both `LCC/Lib/IEEE754_extra.lean` and
    `LCC/Flocq/Reals/BSN.lean` needed: each had proved its own copy, and the
    two collided in the root import closure once BSN was wired in. It lives
    here because `Pos.shiftl_nat` is defined in this file. -/
theorem toNat_shiftl_nat (p : Pos) (n : Nat) :
    (p.shiftl_nat n).toNat = p.toNat * 2 ^ n := by
  induction n with
  | zero => simp [Pos.shiftl_nat]
  | succ n ih =>
    -- `ring` is unavailable here: this file is core-Lean only (no Mathlib).
    simp only [Pos.shiftl_nat, Pos.toNat, ih, Nat.pow_succ]
    simp only [Nat.mul_assoc, Nat.mul_comm]

/-- Coq stdlib `SpecFloat.spec_float`. -/
inductive SpecFloat : Type where
  | S754_zero (s : Bool)
  | S754_infinity (s : Bool)
  | S754_nan
  | S754_finite (s : Bool) (m : Pos) (e : Int)
  deriving DecidableEq, Repr

namespace SpecFloat

/-- Coq stdlib `SpecFloat.valid_binary` (on `spec_float`). -/
def valid_binary (prec emax : Nat) : SpecFloat → Bool
  | .S754_finite _ m e => bounded prec emax m e
  | _ => true

/-- Coq stdlib `SpecFloat.is_nan_SF` / Flocq `BinarySingleNaN.is_nan_SF`. -/
def is_nan : SpecFloat → Bool
  | .S754_nan => true
  | _ => false

/-- Coq stdlib `SpecFloat.sign_SF` / Flocq `BinarySingleNaN.sign_SF`
    (`S754_nan` has no sign; Coq returns `false` there too). -/
def sign : SpecFloat → Bool
  | .S754_zero s => s
  | .S754_infinity s => s
  | .S754_nan => false
  | .S754_finite s _ _ => s

end SpecFloat

/-! ## Shift-right with round/sticky bits — Coq stdlib `SpecFloat`, section `Rounding`
    (Flocq's Calc-layer `Bracket.location` / `Round.shr_record` machinery). -/

/-- Coq stdlib `SpecFloat.location` (= Flocq `Calc/Bracket.v` `location`): where the
    exact value sits relative to the two representable neighbors — exactly on the
    lower one (`loc_Exact`) or in the open interval, below/at/above its midpoint. -/
inductive Location : Type where
  | loc_Exact
  | loc_Inexact (o : Ordering)
  deriving DecidableEq, Repr

/-- Coq stdlib `SpecFloat.shr_record`: mantissa plus round (`shr_r`) and
    sticky (`shr_s`) bits accumulated while shifting right. -/
structure ShrRecord : Type where
  shr_m : Int
  shr_r : Bool
  shr_s : Bool
  deriving DecidableEq, Repr

/-- Coq stdlib `SpecFloat.shr_1`: shift right by one, pushing the dropped bit
    into `shr_r` and folding the old `shr_r` into the sticky bit.
    Deviation: Coq matches the binary structure of `Z`; truncated division
    `Int.tdiv`/`Int.tmod` computes the same (`Zpos (xO p) ↦ Zpos p`,
    `Zneg (xI p) ↦ Zneg p` with dropped-bit `1`, …). -/
def shr_1 (mrs : ShrRecord) : ShrRecord :=
  { shr_m := mrs.shr_m.tdiv 2,
    shr_r := mrs.shr_m.tmod 2 != 0,
    shr_s := mrs.shr_r || mrs.shr_s }

/-- Coq stdlib `SpecFloat.loc_of_shr_record`. -/
def loc_of_shr_record (mrs : ShrRecord) : Location :=
  match mrs.shr_r, mrs.shr_s with
  | false, false => .loc_Exact
  | false, true => .loc_Inexact .lt
  | true, false => .loc_Inexact .eq
  | true, true => .loc_Inexact .gt

/-- Coq stdlib `SpecFloat.shr_record_of_loc`. -/
def shr_record_of_loc (m : Int) : Location → ShrRecord
  | .loc_Exact => ⟨m, false, false⟩
  | .loc_Inexact .lt => ⟨m, false, true⟩
  | .loc_Inexact .eq => ⟨m, true, false⟩
  | .loc_Inexact .gt => ⟨m, true, true⟩

/-- Coq stdlib `SpecFloat.shr`: shift right `n` places (no-op for `n ≤ 0`),
    adjusting the exponent.  Coq iterates with `iter_pos`; `Nat.repeat` applies
    `shr_1` the same `n` times. -/
def shr (mrs : ShrRecord) (e n : Int) : ShrRecord × Int :=
  if 0 < n then (Nat.repeat shr_1 n.toNat mrs, e + n) else (mrs, e)

/-- Coq stdlib `SpecFloat.shr_fexp`: shift so that the exponent becomes
    `fexp (Zdigits2 m + e)`, i.e. align to the format's canonical exponent. -/
def shr_fexp (prec emax : Nat) (m e : Int) (l : Location) : ShrRecord × Int :=
  shr (shr_record_of_loc m l) e (fexp prec emax (Zdigits2 m + e) - e)

/-! ## Rounding modes — Flocq `BinarySingleNaN.mode` and `choice_mode`
    (the real-valued `round_mode : mode → R → Z` is Stage-2 material). -/

/-- Flocq `BinarySingleNaN.mode`: the five IEEE-754 rounding directions. -/
inductive Mode : Type where
  | mode_NE | mode_ZR | mode_DN | mode_UP | mode_NA
  deriving DecidableEq, Repr, BEq

/-- Coq `Calc/Round.v` `cond_incr`: conditionally increment. -/
def cond_incr (b : Bool) (m : Int) : Int := if b then m + 1 else m

/-- Coq `Calc/Round.v` `round_N`: round-to-nearest decision, `p` breaks ties. -/
def round_N (p : Bool) : Location → Bool
  | .loc_Exact => false
  | .loc_Inexact .lt => false
  | .loc_Inexact .eq => p
  | .loc_Inexact .gt => true

/-- Coq `Calc/Round.v` `round_sign_DN`: round-down decision on `|x|` given the sign. -/
def round_sign_DN (s : Bool) : Location → Bool
  | .loc_Exact => false
  | _ => s

/-- Coq `Calc/Round.v` `round_sign_UP`. -/
def round_sign_UP (s : Bool) : Location → Bool
  | .loc_Exact => false
  | _ => !s

/-- Flocq `BinarySingleNaN.choice_mode`: the rounded magnitude-mantissa
    (`Z.even mx` is `mx % 2 == 0`; `%` on `Int` is `emod`, which agrees with
    Coq `Z.even` for all signs). -/
def choice_mode (m : Mode) (sx : Bool) (mx : Int) (lx : Location) : Int :=
  match m with
  | .mode_NE => cond_incr (round_N (!(mx % 2 == 0)) lx) mx
  | .mode_ZR => mx
  | .mode_DN => cond_incr (round_sign_DN sx lx) mx
  | .mode_UP => cond_incr (round_sign_UP sx lx) mx
  | .mode_NA => cond_incr (round_N true lx) mx

/-! The next bound is the arithmetic invariant consumed by the later
    `binary_round_aux` correctness proof: rounding can only retain the
    truncated mantissa or increment it once. -/

/-- Coq `Calc/Round.le_cond_incr_le`: `cond_incr` changes an integer by at
    most one, independently of the rounding mode or location. -/
theorem cond_incr_bounds (b : Bool) (m : Int) :
    m ≤ cond_incr b m ∧ cond_incr b m ≤ m + 1 := by
  cases b <;> simp [cond_incr] <;> omega

/-- Coq `BinarySingleNaN.le_choice_mode_le`: every mode's rounded mantissa
    is either the input mantissa or its successor.  This is a structural
    invariant of the payload-free rounding pipeline and uses no real-valued
    correctness assumptions. -/
theorem choice_mode_bounds (m : Mode) (sx : Bool) (mx : Int) (lx : Location) :
    mx ≤ choice_mode m sx mx lx ∧ choice_mode m sx mx lx ≤ mx + 1 := by
  cases m <;> simp only [choice_mode]
  · exact cond_incr_bounds _ _
  · exact ⟨Int.le_refl _, by omega⟩
  · exact cond_incr_bounds _ _
  · exact cond_incr_bounds _ _
  · exact cond_incr_bounds _ _

/-- Flocq `BinarySingleNaN.overflow_to_inf`: does overflow produce an infinity
    (rather than the largest finite float) in mode `m` at sign `s`? -/
def overflow_to_inf (m : Mode) (s : Bool) : Bool :=
  match m with
  | .mode_NE => true
  | .mode_NA => true
  | .mode_ZR => false
  | .mode_UP => !s
  | .mode_DN => s

/-- Flocq `BinarySingleNaN.binary_overflow`.  Deviation: Coq writes the maximal
    mantissa as `Z.to_pos (2^prec - 1)`; `Pos.ofNat2` computes the same positive. -/
def binary_overflow (prec emax : Nat) (m : Mode) (s : Bool) : SpecFloat :=
  if overflow_to_inf m s then .S754_infinity s
  else .S754_finite s (Pos.ofNat2 (2 ^ prec - 1)) ((emax : Int) - (prec : Int))

/-- Coq `BinarySingleNaN.is_nan_binary_overflow`: overflow classification
    produces either an infinity or a finite value, never a NaN. -/
theorem binary_overflow_not_nan (prec emax : Nat) (m : Mode) (s : Bool) :
    (binary_overflow prec emax m s).is_nan = false := by
  unfold binary_overflow
  cases h : overflow_to_inf m s <;> rfl

/-- The overflow classifier preserves the requested sign in both its infinity
    and largest-finite branches.  This is the real-free sign component used by
    `BinarySingleNaN.binary_fit_aux_correct`. -/
theorem binary_overflow_sign (prec emax : Nat) (m : Mode) (s : Bool) :
    (binary_overflow prec emax m s).sign = s := by
  unfold binary_overflow
  cases h : overflow_to_inf m s <;> rfl

/-! ### Structural validity of the overflow result

    `binary_overflow` is also used as the finite-valued branch of
    `binary_fit_aux`.  Its constructor is proof-erased at this layer, so the
    payload-level materializer must re-check `bounded`.  The following small
    arithmetic lemma supplies exactly the validity fact that Coq obtains from
    `BinarySingleNaN.binary_overflow_correct`. -/

/-- The largest finite result selected by overflow is a bounded float.
    The hypotheses are the format side conditions used by Flocq's
    `binary_overflow_correct`: positive precision and a strictly larger
    maximum exponent. -/
theorem binary_overflow_valid_binary (prec emax : Nat)
    (hprec : 0 < prec) (hmax : prec < emax) (m : Mode) (s : Bool) :
    SpecFloat.valid_binary prec emax (binary_overflow prec emax m s) = true := by
  by_cases hi : overflow_to_inf m s = true
  · simp [binary_overflow, hi, SpecFloat.valid_binary]
  · have hi' : overflow_to_inf m s = false := by
      cases h : overflow_to_inf m s <;> simp_all
    simp only [binary_overflow, hi', SpecFloat.valid_binary]
    let q : Nat := 2 ^ prec - 1
    have hqpos : 0 < q := by
      dsimp [q]
      have hp : 0 < 2 ^ prec := Nat.pow_pos (by decide)
      have hp2 : 2 ≤ 2 ^ prec := by
        have h := Nat.pow_le_pow_right (n := 2) (by decide) hprec
        simpa using h
      omega
    have hq_lt : q < 2 ^ prec := by
      dsimp [q]
      omega
    have hq_prev : 2 ^ (prec - 1) ≤ q := by
      dsimp [q]
      have hp : 0 < 2 ^ (prec - 1) := Nat.pow_pos (by decide)
      have hs : prec - 1 + 1 = prec := Nat.sub_add_cancel hprec
      have hpow : 2 ^ (prec - 1) * 2 = 2 ^ prec := by
        calc
          2 ^ (prec - 1) * 2 = 2 ^ (prec - 1 + 1) := by rw [Nat.pow_succ]
          _ = 2 ^ prec := by rw [hs]
      omega
    have hto : (Pos.ofNat2 q).toNat = q := Pos.toNat_ofNat2 q hqpos
    have hdigit : (Pos.ofNat2 q).digits2.toNat = prec := by
      have hd := Pos.digits2_eq (p := Pos.ofNat2 q) (k := prec - 1)
        (by rw [hto]; exact hq_prev)
        (by rw [hto, Nat.sub_add_cancel hprec]; exact hq_lt)
      rw [Nat.sub_add_cancel hprec] at hd
      exact hd
    have hcanon :
        canonical_mantissa prec emax (Pos.ofNat2 q)
          ((emax : Int) - (prec : Int)) = true := by
      unfold canonical_mantissa
      rw [decide_eq_true_eq]
      simp only [hdigit]
      simp only [fexp, emin]
      have hfirst :
          (prec : Int) + ((emax : Int) - (prec : Int)) - (prec : Int)
            = (emax : Int) - (prec : Int) := by
        omega
      rw [hfirst]
      apply Int.max_eq_left
      omega
    dsimp [q] at hto hcanon
    simp [bounded, hcanon]

/-- Flocq `BinarySingleNaN.binary_fit_aux`: accept a canonical mantissa/exponent
    pair or overflow. -/
def binary_fit_aux (prec emax : Nat) (m : Mode) (sx : Bool) (mx : Pos) (ex : Int) :
    SpecFloat :=
  if ex ≤ (emax : Int) - (prec : Int) then .S754_finite sx mx ex
  else binary_overflow prec emax m sx

/-! `binary_fit_aux` has only two result-producing branches: a finite value
    whose exponent is explicitly below the overflow threshold, or
    `binary_overflow`.  Consequently its validity can be discharged without
    any real-valued rounding theorem once its input is known canonical. -/

/-- A canonical input to `binary_fit_aux` always yields a valid `SpecFloat`.
    This is the validity half of Flocq's `binary_fit_aux_correct`, isolated
    from its real-number value equation. -/
theorem binary_fit_aux_valid_binary (prec emax : Nat)
    (hprec : 0 < prec) (hmax : prec < emax) (m : Mode) (sx : Bool)
    (mx : Pos) (ex : Int)
    (hcanon : canonical_mantissa prec emax mx ex = true) :
    SpecFloat.valid_binary prec emax
        (binary_fit_aux prec emax m sx mx ex) = true := by
  unfold binary_fit_aux
  by_cases hb : ex ≤ (emax : Int) - (prec : Int)
  · simp [SpecFloat.valid_binary, bounded, hcanon, hb]
  · rw [if_neg hb]
    exact binary_overflow_valid_binary prec emax hprec hmax m sx

/-- The fitting step has the same non-NaN classification as overflow:
    it returns either a finite canonical value or `binary_overflow`. -/
theorem binary_fit_aux_not_nan (prec emax : Nat) (m : Mode) (sx : Bool)
    (mx : Pos) (ex : Int) :
    (binary_fit_aux prec emax m sx mx ex).is_nan = false := by
  unfold binary_fit_aux
  by_cases h : ex ≤ (emax : Int) - (prec : Int)
  · simp [h, SpecFloat.is_nan]
  · rw [if_neg h]
    exact binary_overflow_not_nan prec emax m sx

/-- Fitting a mantissa or classifying it as overflow never changes
    its sign.  This isolates the computable sign conjunct of Flocq's
    `binary_fit_aux_correct` from that theorem's real-valued equation. -/
theorem binary_fit_aux_sign (prec emax : Nat) (m : Mode) (sx : Bool)
    (mx : Pos) (ex : Int) :
    (binary_fit_aux prec emax m sx mx ex).sign = sx := by
  unfold binary_fit_aux
  by_cases h : ex ≤ (emax : Int) - (prec : Int)
  · simp [h, SpecFloat.sign]
  · rw [if_neg h]
    exact binary_overflow_sign prec emax m sx

/-- Flocq `BinarySingleNaN.binary_round_aux` (stdlib `SpecFloat.binary_round_aux`
    is the `mode_NE` case): align to `fexp`, apply the mode's rounding choice,
    re-align (the increment may carry into one more digit), classify.
    The `Zneg` branch is the same unreachable `S754_nan` as in Coq. -/
def binary_round_aux (prec emax : Nat) (m : Mode) (sx : Bool) (mx ex : Int)
    (lx : Location) : SpecFloat :=
  let (mrs', e') := shr_fexp prec emax mx ex lx
  let (mrs'', e'') :=
    shr_fexp prec emax (choice_mode m sx mrs'.shr_m (loc_of_shr_record mrs')) e'
      .loc_Exact
  if mrs''.shr_m = 0 then .S754_zero sx
  else if 0 < mrs''.shr_m then
    binary_fit_aux prec emax m sx (Pos.ofNat2 mrs''.shr_m.toNat) e''
  else .S754_nan  -- Coq's `Zneg` branch; unreachable (mantissas stay nonnegative)

/-! ### Nonnegative-mantissa invariants

    The executable definition above retains Coq's totalized negative-mantissa
    branch.  The branch is unreachable for the inputs produced by the IEEE-754
    pipeline: `shr_1` divides a nonnegative mantissa by two, and the rounding
    choice can only leave it unchanged or add one.  The following lemmas make
    that invariant explicit without using any real-valued correctness theorem.
-/

/-- One right shift preserves a nonnegative mantissa. -/
theorem shr_1_nonneg (mrs : ShrRecord) (h : 0 ≤ mrs.shr_m) :
    0 ≤ (shr_1 mrs).shr_m := by
  unfold shr_1
  exact Int.tdiv_nonneg h (by omega)

/-- Repeated right shifts preserve a nonnegative mantissa. -/
theorem repeat_shr_1_nonneg : ∀ (n : Nat) (mrs : ShrRecord),
    0 ≤ mrs.shr_m → 0 ≤ (Nat.repeat shr_1 n mrs).shr_m := by
  intro n
  induction n with
  | zero =>
    intro mrs h
    simpa only [Nat.repeat] using h
  | succ n ih =>
    intro mrs h
    rw [show Nat.repeat shr_1 (n + 1) mrs =
      shr_1 (Nat.repeat shr_1 n mrs) from rfl]
    exact shr_1_nonneg _ (ih mrs h)

/-- Repeated right shifts leave a zero mantissa at zero. -/
theorem repeat_shr_1_mantissa_zero : ∀ (n : Nat) (mrs : ShrRecord),
    mrs.shr_m = 0 → (Nat.repeat shr_1 n mrs).shr_m = 0 := by
  intro n
  induction n with
  | zero => intro mrs h; exact h
  | succ n ih =>
    intro mrs h
    rw [show Nat.repeat shr_1 (n + 1) mrs =
      shr_1 (Nat.repeat shr_1 n mrs) from rfl]
    simp [shr_1, ih mrs h]

/-- The `shr` operation preserves a nonnegative mantissa. -/
theorem shr_nonneg (mrs : ShrRecord) (e n : Int) (h : 0 ≤ mrs.shr_m) :
    0 ≤ (shr mrs e n).1.shr_m := by
  unfold shr
  by_cases hn : 0 < n
  · rw [if_pos hn]
    exact repeat_shr_1_nonneg n.toNat mrs h
  · rw [if_neg hn]
    exact h

/-- Alignment to `fexp` preserves a nonnegative mantissa. -/
theorem shr_fexp_nonneg (prec emax : Nat) (m e : Int) (l : Location)
    (h : 0 ≤ m) :
    0 ≤ (shr_fexp prec emax m e l).1.shr_m := by
  apply shr_nonneg (shr_record_of_loc m l) e _
  cases l with
  | loc_Exact => exact h
  | loc_Inexact o => cases o <;> exact h

/-- Alignment cannot turn a zero mantissa into a nonzero one. -/
theorem shr_fexp_mantissa_zero (prec emax : Nat) (e : Int) (l : Location) :
    (shr_fexp prec emax 0 e l).1.shr_m = 0 := by
  unfold shr_fexp shr
  by_cases h : 0 < fexp prec emax (Zdigits2 0 + e) - e
  · rw [if_pos h]
    apply repeat_shr_1_mantissa_zero
    cases l with
    | loc_Exact => rfl
    | loc_Inexact o => cases o <;> rfl
  · rw [if_neg h]
    cases l with
    | loc_Exact => rfl
    | loc_Inexact o => cases o <;> rfl

/-- One right shift brackets its input between the two adjacent multiples of
    the shifted mantissa.  This is the arithmetic part of Flocq
    `BinarySingleNaN.le_shr1_le`, kept in the computable layer so validity of
    rounding results does not depend on the real-valued development. -/
theorem shr_1_bounds (mrs : ShrRecord) (h : 0 ≤ mrs.shr_m) :
    2 * (shr_1 mrs).shr_m ≤ mrs.shr_m ∧
      mrs.shr_m < 2 * ((shr_1 mrs).shr_m + 1) := by
  obtain ⟨m, r, s⟩ := mrs
  simp only at h
  have hd : m.tdiv 2 = m / 2 := Int.tdiv_eq_ediv_of_nonneg h
  simp only [shr_1, hd]
  omega

/-- Repeating `shr_1` brackets the original mantissa by the corresponding
    power-of-two multiples of the final mantissa. -/
theorem repeat_shr_1_bounds : ∀ (n : Nat) (mrs : ShrRecord),
    0 ≤ mrs.shr_m →
      2 ^ n * (Nat.repeat shr_1 n mrs).shr_m ≤ mrs.shr_m ∧
        mrs.shr_m < 2 ^ n * ((Nat.repeat shr_1 n mrs).shr_m + 1) := by
  intro n
  induction n with
  | zero =>
    intro mrs h
    simp only [Nat.repeat, Int.pow_zero, Int.one_mul]
    exact ⟨Int.le_refl _, by omega⟩
  | succ n ih =>
    intro mrs h
    have hnonneg := repeat_shr_1_nonneg n mrs h
    have hi := ih mrs h
    have hs := shr_1_bounds (Nat.repeat shr_1 n mrs) hnonneg
    have hp : (0 : Int) ≤ 2 ^ n :=
      Int.le_of_lt (Int.pow_pos (n := (2 : Int)) (by omega))
    have hlo : 2 ^ n * (2 * (shr_1 (Nat.repeat shr_1 n mrs)).shr_m) ≤
        2 ^ n * (Nat.repeat shr_1 n mrs).shr_m :=
      Int.mul_le_mul_of_nonneg_left hs.1 hp
    have hhi : 2 ^ n * ((Nat.repeat shr_1 n mrs).shr_m + 1) ≤
        2 ^ n * (2 * ((shr_1 (Nat.repeat shr_1 n mrs)).shr_m + 1)) :=
      Int.mul_le_mul_of_nonneg_left (by omega) hp
    rw [show Nat.repeat shr_1 (n + 1) mrs =
      shr_1 (Nat.repeat shr_1 n mrs) from rfl]
    rw [Int.pow_succ]
    constructor
    · rw [Int.mul_assoc]
      exact Int.le_trans hlo hi.1
    · rw [Int.mul_assoc]
      exact Int.lt_of_lt_of_le hi.2 hhi

/-- On a positive integer, `Zdigits2` is the digit count of the positive
    obtained from its natural magnitude. -/
theorem Zdigits2_eq_of_pos (m : Int) (h : 0 < m) :
    Zdigits2 m = ((Pos.ofNat2 m.toNat).digits2.toNat : Int) := by
  have hn : m.natAbs = m.toNat := by
    apply Int.natCast_inj.mp
    rw [Int.natAbs_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
  simp [Zdigits2, show m ≠ 0 by omega, hn]

/-- `Zdigits2` of the `Int` image of a `Pos` is its stored digit count. -/
theorem Zdigits2_pos_toNat_round (p : Pos) :
    Zdigits2 (p.toNat : Int) = (p.digits2.toNat : Int) := by
  have hp : (0 : Int) < (p.toNat : Int) := by
    exact Int.ofNat_lt.mpr (Pos.toNat_pos p)
  rw [Zdigits2_eq_of_pos _ hp]
  have hnat : ((p.toNat : Int).toNat) = p.toNat := by
    apply Int.natCast_inj.mp
    rw [Int.toNat_of_nonneg (by omega)]
  rw [hnat, Pos.ofNat2_toNat]

/-- The power-of-two interval characterized by `Zdigits2`, specialized to a
    positive `Int` and stated over `Int` for the exponent arithmetic below. -/
theorem pow_Zdigits2_bounds (m : Int) (h : 0 < m) :
    let d := (Pos.ofNat2 m.toNat).digits2.toNat
    (2 : Int) ^ (d - 1) ≤ m ∧ m < (2 : Int) ^ d := by
  let p := Pos.ofNat2 m.toNat
  let d := p.digits2.toNat
  have hmcast : (m.toNat : Int) = m := Int.toNat_of_nonneg (by omega)
  have hmn : 0 < m.toNat := by
    apply Int.ofNat_lt.mp
    simpa [hmcast] using h
  have hto : p.toNat = m.toNat := Pos.toNat_ofNat2 _ hmn
  have hs := Pos.digits2_spec p
  have hdpos : 0 < d := Pos.toNat_pos p.digits2
  have hpows : 2 ^ (d - 1) * 2 = 2 ^ d := by
    rw [← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hdpos]
  have hlo : 2 ^ (d - 1) ≤ m.toNat := by
    have hslo := hs.1
    rw [← hpows, hto] at hslo
    omega
  have hhi : m.toNat < 2 ^ d := by
    rw [← hto]
    exact hs.2
  change (2 : Int) ^ (d - 1) ≤ m ∧ m < (2 : Int) ^ d
  constructor
  · calc
      (2 : Int) ^ (d - 1) = ((2 ^ (d - 1) : Nat) : Int) := by
        simp [Int.natCast_pow]
      _ ≤ (m.toNat : Int) := Int.ofNat_le.mpr hlo
      _ = m := hmcast
  · calc
      m = (m.toNat : Int) := hmcast.symm
      _ < ((2 ^ d : Nat) : Int) := Int.ofNat_lt.mpr hhi
      _ = (2 : Int) ^ d := Int.natCast_pow 2 d

/-- The binary exponent function is monotone. -/
theorem fexp_mono (prec emax : Nat) {a b : Int} (h : a ≤ b) :
    fexp prec emax a ≤ fexp prec emax b := by
  unfold fexp
  rw [Int.max_le]
  exact ⟨Int.le_trans (by omega) (Int.le_max_left _ _), Int.le_max_right _ _⟩

/-- Binary digit count is monotone on positive integers. -/
theorem Zdigits2_mono_pos {a b : Int} (ha : 0 < a) (hab : a ≤ b) :
    Zdigits2 a ≤ Zdigits2 b := by
  have hb : 0 < b := Int.lt_of_lt_of_le ha hab
  let pa := Pos.ofNat2 a.toNat
  let pb := Pos.ofNat2 b.toNat
  have hacast : (a.toNat : Int) = a := Int.toNat_of_nonneg (by omega)
  have hbcast : (b.toNat : Int) = b := Int.toNat_of_nonneg (by omega)
  have han : 0 < a.toNat := by
    apply Int.ofNat_lt.mp
    simpa [hacast] using ha
  have hbn : 0 < b.toNat := by
    apply Int.ofNat_lt.mp
    simpa [hbcast] using hb
  have htoa : pa.toNat = a.toNat := Pos.toNat_ofNat2 _ han
  have htob : pb.toNat = b.toNat := Pos.toNat_ofNat2 _ hbn
  have habn : a.toNat ≤ b.toNat := by
    apply Int.ofNat_le.mp
    simpa [hacast, hbcast] using hab
  have hfit : pa.toNat < 2 ^ pb.digits2.toNat := by
    have hs := (Pos.digits2_spec pb).2
    rw [htob] at hs
    rw [htoa]
    omega
  rw [Zdigits2_eq_of_pos a ha, Zdigits2_eq_of_pos b hb]
  exact Int.ofNat_le.mpr (Pos.digits2_le_iff.mpr hfit)

/-- If `shr_fexp` starts from a positive mantissa at or below its target
    exponent, every positive result is canonical.  This is the integer-only
    validity component of Flocq's `truncate_correct_format`. -/
theorem shr_fexp_canonical_of_pos (prec emax : Nat) (hprec : 0 < prec)
    (m e : Int) (l : Location) (hm : 0 < m)
    (he : e ≤ fexp prec emax (Zdigits2 m + e))
    (mrs : ShrRecord) (e' : Int)
    (hs : shr_fexp prec emax m e l = (mrs, e'))
    (hmrs : 0 < mrs.shr_m) :
    canonical_mantissa prec emax (Pos.ofNat2 mrs.shr_m.toNat) e' = true := by
  let p := Pos.ofNat2 m.toNat
  let d := p.digits2.toNat
  let target := fexp prec emax ((d : Int) + e)
  have hzd : Zdigits2 m = (d : Int) := by
    dsimp [d, p]
    exact Zdigits2_eq_of_pos m hm
  have he' : e ≤ target := by
    dsimp [target]
    rwa [hzd] at he
  have htdef : target =
      max ((d : Int) + e - (prec : Int)) (emin prec emax) := rfl
  have htleft : (d : Int) + e - (prec : Int) ≤ target := by
    rw [htdef]
    exact Int.le_max_left _ _
  have htemin : emin prec emax ≤ target := by
    rw [htdef]
    exact Int.le_max_right _ _
  have hbase : (shr_record_of_loc m l).shr_m = m := by
    cases l with
    | loc_Exact => rfl
    | loc_Inexact o => cases o <;> rfl
  unfold shr_fexp at hs
  rw [hzd] at hs
  change shr (shr_record_of_loc m l) e (target - e) = (mrs, e') at hs
  unfold shr at hs
  by_cases hn : 0 < target - e
  · rw [if_pos hn] at hs
    simp only [Prod.mk.injEq] at hs
    let n := (target - e).toNat
    have hncast : (n : Int) = target - e :=
      Int.toNat_of_nonneg (by omega)
    have hb := repeat_shr_1_bounds n (shr_record_of_loc m l) (by rw [hbase]; omega)
    rw [hs.1, hbase] at hb
    have hpows := pow_Zdigits2_bounds m hm
    change (2 : Int) ^ (d - 1) ≤ m ∧ m < (2 : Int) ^ d at hpows
    have hdleI : (d : Int) ≤ (n : Int) + (prec : Int) := by
      rw [hncast]
      omega
    have hdle : d ≤ n + prec := by
      apply Int.ofNat_le.mp
      rw [Int.natCast_add]
      exact hdleI
    have hpownat : 2 ^ d ≤ 2 ^ (n + prec) :=
      Nat.pow_le_pow_right (n := 2) (by omega) hdle
    have hpow : (2 : Int) ^ d ≤ (2 : Int) ^ (n + prec) := by
      calc
        (2 : Int) ^ d = ((2 ^ d : Nat) : Int) := by simp [Int.natCast_pow]
        _ ≤ ((2 ^ (n + prec) : Nat) : Int) := Int.ofNat_le.mpr hpownat
        _ = (2 : Int) ^ (n + prec) := Int.natCast_pow 2 (n + prec)
    have hmupper : m < (2 : Int) ^ n * (2 : Int) ^ prec := by
      rw [← Int.pow_add]
      exact Int.lt_of_lt_of_le hpows.2 hpow
    have hprod : (2 : Int) ^ n * mrs.shr_m <
        (2 : Int) ^ n * (2 : Int) ^ prec :=
      Int.lt_of_le_of_lt hb.1 hmupper
    have hpowpos : (0 : Int) < 2 ^ n := Int.pow_pos (by omega)
    have hmrsupperI : mrs.shr_m < (2 : Int) ^ prec :=
      (Int.mul_lt_mul_left hpowpos).mp hprod
    have hmrsCast : (mrs.shr_m.toNat : Int) = mrs.shr_m :=
      Int.toNat_of_nonneg (by omega)
    have hmrsNatPos : 0 < mrs.shr_m.toNat := by
      apply Int.ofNat_lt.mp
      simpa [hmrsCast] using hmrs
    have hmrsupper : mrs.shr_m.toNat < 2 ^ prec := by
      apply Int.ofNat_lt.mp
      calc
        (mrs.shr_m.toNat : Int) = mrs.shr_m := hmrsCast
        _ < (2 : Int) ^ prec := hmrsupperI
        _ = ((2 ^ prec : Nat) : Int) := by simp [Int.natCast_pow]
    have hmrsTo : (Pos.ofNat2 mrs.shr_m.toNat).toNat = mrs.shr_m.toNat :=
      Pos.toNat_ofNat2 _ hmrsNatPos
    have hdleprec : (Pos.ofNat2 mrs.shr_m.toNat).digits2.toNat ≤ prec :=
      Pos.digits2_le_iff.mpr (by rw [hmrsTo]; exact hmrsupper)
    rw [← hs.2]
    have hout : e + (target - e) = target := by omega
    rw [hout]
    by_cases hsub : target = emin prec emax
    · unfold canonical_mantissa
      rw [decide_eq_true_eq, hsub]
      unfold fexp
      apply Int.max_eq_right
      have hdleprecI :
          ((Pos.ofNat2 mrs.shr_m.toNat).digits2.toNat : Int) ≤ (prec : Int) :=
        Int.ofNat_le.mpr hdleprec
      omega
    · have hnormal : emin prec emax ≤ (d : Int) + e - (prec : Int) := by
        by_cases hle : emin prec emax ≤ (d : Int) + e - (prec : Int)
        · exact hle
        · have hmaxeq : max ((d : Int) + e - (prec : Int)) (emin prec emax) =
              emin prec emax := Int.max_eq_right (by omega)
          exact (hsub (by rw [htdef, hmaxeq])).elim
      have htarget : target = (d : Int) + e - (prec : Int) := by
        rw [htdef, Int.max_eq_left hnormal]
      have hnEqI : (n : Int) = (d : Int) - (prec : Int) := by
        rw [hncast, htarget]
        omega
      have hprecd : prec < d := by
        apply Int.ofNat_lt.mp
        omega
      have hnEq : n = d - prec := by
        apply Int.natCast_inj.mp
        rw [Int.natCast_sub (Nat.le_of_lt hprecd)]
        exact hnEqI
      have hdEq : d - 1 = n + (prec - 1) := by omega
      have hlowerProd : (2 : Int) ^ n * (2 : Int) ^ (prec - 1) ≤ m := by
        rw [← Int.pow_add, ← hdEq]
        exact hpows.1
      have hlowerMul : (2 : Int) ^ n * (2 : Int) ^ (prec - 1) <
          (2 : Int) ^ n * (mrs.shr_m + 1) :=
        Int.lt_of_le_of_lt hlowerProd hb.2
      have hlowerI : (2 : Int) ^ (prec - 1) ≤ mrs.shr_m := by
        have hlt := (Int.mul_lt_mul_left hpowpos).mp hlowerMul
        omega
      have hlower : 2 ^ (prec - 1) ≤ mrs.shr_m.toNat := by
        apply Int.ofNat_le.mp
        calc
          ((2 ^ (prec - 1) : Nat) : Int) = (2 : Int) ^ (prec - 1) :=
            Int.natCast_pow 2 (prec - 1)
          _ ≤ mrs.shr_m := hlowerI
          _ = (mrs.shr_m.toNat : Int) := hmrsCast.symm
      have hdigit := Pos.digits2_eq (p := Pos.ofNat2 mrs.shr_m.toNat)
        (k := prec - 1)
        (by rw [hmrsTo]; exact hlower)
        (by rw [hmrsTo, Nat.sub_add_cancel hprec]; exact hmrsupper)
      rw [Nat.sub_add_cancel hprec] at hdigit
      unfold canonical_mantissa
      rw [decide_eq_true_eq, hdigit]
      unfold fexp
      have hcalc : (prec : Int) + target - (prec : Int) = target := by omega
      rw [hcalc]
      exact Int.max_eq_left (by omega)
  · rw [if_neg hn] at hs
    simp only [Prod.mk.injEq] at hs
    have htarget : target = e := by omega
    rw [← hs.1, ← hs.2, hbase]
    unfold canonical_mantissa
    rw [decide_eq_true_eq, ← Zdigits2_eq_of_pos m hm]
    rw [hzd]
    change target = e
    exact htarget

/-- Under the same alignment precondition, a positive mantissa can be shifted
    all the way to zero only at the minimum exponent.  This is the zero case
    paired with `shr_fexp_canonical_of_pos`. -/
theorem shr_fexp_zero_exponent_of_pos (prec emax : Nat) (hprec : 0 < prec)
    (m e : Int) (l : Location) (hm : 0 < m)
    (he : e ≤ fexp prec emax (Zdigits2 m + e))
    (mrs : ShrRecord) (e' : Int)
    (hs : shr_fexp prec emax m e l = (mrs, e'))
    (hz : mrs.shr_m = 0) :
    e' = emin prec emax := by
  let p := Pos.ofNat2 m.toNat
  let d := p.digits2.toNat
  let target := fexp prec emax ((d : Int) + e)
  have hzd : Zdigits2 m = (d : Int) := by
    dsimp [d, p]
    exact Zdigits2_eq_of_pos m hm
  have he' : e ≤ target := by
    dsimp [target]
    rwa [hzd] at he
  have htdef : target =
      max ((d : Int) + e - (prec : Int)) (emin prec emax) := rfl
  have hbase : (shr_record_of_loc m l).shr_m = m := by
    cases l with
    | loc_Exact => rfl
    | loc_Inexact o => cases o <;> rfl
  unfold shr_fexp at hs
  rw [hzd] at hs
  change shr (shr_record_of_loc m l) e (target - e) = (mrs, e') at hs
  unfold shr at hs
  by_cases hn : 0 < target - e
  · rw [if_pos hn] at hs
    simp only [Prod.mk.injEq] at hs
    let n := (target - e).toNat
    have hncast : (n : Int) = target - e :=
      Int.toNat_of_nonneg (by omega)
    rw [← hs.2]
    have hout : e + (target - e) = target := by omega
    rw [hout]
    by_cases hsub : target = emin prec emax
    · exact hsub
    · have hnormal : emin prec emax ≤ (d : Int) + e - (prec : Int) := by
        by_cases hle : emin prec emax ≤ (d : Int) + e - (prec : Int)
        · exact hle
        · have hmaxeq : max ((d : Int) + e - (prec : Int)) (emin prec emax) =
              emin prec emax := Int.max_eq_right (by omega)
          exact (hsub (by rw [htdef, hmaxeq])).elim
      have htarget : target = (d : Int) + e - (prec : Int) := by
        rw [htdef, Int.max_eq_left hnormal]
      have hnEqI : (n : Int) = (d : Int) - (prec : Int) := by
        rw [hncast, htarget]
        omega
      have hprecd : prec < d := by
        apply Int.ofNat_lt.mp
        omega
      have hnEq : n = d - prec := by
        apply Int.natCast_inj.mp
        rw [Int.natCast_sub (Nat.le_of_lt hprecd)]
        exact hnEqI
      have hdEq : d - 1 = n + (prec - 1) := by omega
      have hb := repeat_shr_1_bounds n (shr_record_of_loc m l) (by rw [hbase]; omega)
      rw [hs.1, hbase, hz] at hb
      have hpows := pow_Zdigits2_bounds m hm
      change (2 : Int) ^ (d - 1) ≤ m ∧ m < (2 : Int) ^ d at hpows
      have hlowerProd : (2 : Int) ^ n * (2 : Int) ^ (prec - 1) ≤ m := by
        rw [← Int.pow_add, ← hdEq]
        exact hpows.1
      have hpowNonneg : (0 : Int) ≤ 2 ^ n :=
        Int.le_of_lt (Int.pow_pos (n := (2 : Int)) (by omega))
      have hfactor : (1 : Int) ≤ 2 ^ (prec - 1) := by
        have hp : (0 : Int) < 2 ^ (prec - 1) := Int.pow_pos (by omega)
        omega
      have hmul : (2 : Int) ^ n ≤ (2 : Int) ^ n * (2 : Int) ^ (prec - 1) := by
        calc
          (2 : Int) ^ n = (2 : Int) ^ n * 1 := by simp
          _ ≤ (2 : Int) ^ n * (2 : Int) ^ (prec - 1) :=
            Int.mul_le_mul_of_nonneg_left hfactor hpowNonneg
      have : (2 : Int) ^ n < (2 : Int) ^ n :=
        Int.lt_of_le_of_lt (Int.le_trans hmul hlowerProd) (by simpa using hb.2)
      exact (Int.lt_irrefl _ this).elim
  · rw [if_neg hn] at hs
    simp only [Prod.mk.injEq] at hs
    have hmrsEq : mrs.shr_m = m := by rw [← hs.1, hbase]
    omega

/-- A positive input satisfying Flocq's exponent precondition makes
    `binary_round_aux` return a valid `SpecFloat`.  This is the validity
    projection of `BinarySingleNaN.binary_round_aux_correct`, proved without
    the real-valued rounding equation. -/
theorem binary_round_aux_valid_binary (prec emax : Nat)
    (hprec : 0 < prec) (hmax : prec < emax) (m : Mode) (sx : Bool)
    (mx ex : Int) (lx : Location) (hmx : 0 < mx)
    (hex : ex ≤ fexp prec emax (Zdigits2 mx + ex)) :
    SpecFloat.valid_binary prec emax
      (binary_round_aux prec emax m sx mx ex lx) = true := by
  rcases hfirst : shr_fexp prec emax mx ex lx with ⟨mrs1, e1⟩
  let mc := choice_mode m sx mrs1.shr_m (loc_of_shr_record mrs1)
  have hmrs1nonneg : 0 ≤ mrs1.shr_m := by
    have h := shr_fexp_nonneg prec emax mx ex lx (by omega)
    rw [hfirst] at h
    exact h
  have hmcbounds : mrs1.shr_m ≤ mc ∧ mc ≤ mrs1.shr_m + 1 := by
    dsimp [mc]
    exact choice_mode_bounds m sx mrs1.shr_m (loc_of_shr_record mrs1)
  have hmcNonneg : 0 ≤ mc := Int.le_trans hmrs1nonneg hmcbounds.1
  rcases hsecond : shr_fexp prec emax mc e1 .loc_Exact with ⟨mrs2, e2⟩
  have hmrs2nonneg : 0 ≤ mrs2.shr_m := by
    have h := shr_fexp_nonneg prec emax mc e1 .loc_Exact hmcNonneg
    rw [hsecond] at h
    exact h
  have hresult : binary_round_aux prec emax m sx mx ex lx =
      (if mrs2.shr_m = 0 then .S754_zero sx
       else if 0 < mrs2.shr_m then
         binary_fit_aux prec emax m sx (Pos.ofNat2 mrs2.shr_m.toNat) e2
       else .S754_nan) := by
    simp [binary_round_aux, hfirst, mc, hsecond]
  by_cases hmcz : mc = 0
  · have hmrs2z : mrs2.shr_m = 0 := by
      calc
        mrs2.shr_m = (shr_fexp prec emax mc e1 .loc_Exact).1.shr_m := by
          rw [hsecond]
        _ = (shr_fexp prec emax 0 e1 .loc_Exact).1.shr_m := by rw [hmcz]
        _ = 0 := shr_fexp_mantissa_zero prec emax e1 .loc_Exact
    rw [hresult]
    simp [hmrs2z, SpecFloat.valid_binary]
  · have hmcpos : 0 < mc := by omega
    have hmcExp : e1 ≤ fexp prec emax (Zdigits2 mc + e1) := by
      by_cases hmrs1z : mrs1.shr_m = 0
      · have hemin := shr_fexp_zero_exponent_of_pos prec emax hprec mx ex lx hmx
          hex mrs1 e1 hfirst hmrs1z
        have hmcOne : mc = 1 := by omega
        rw [hemin, hmcOne]
        unfold fexp
        exact Int.le_max_right _ _
      · have hmrs1pos : 0 < mrs1.shr_m := by omega
        have hcan1 := shr_fexp_canonical_of_pos prec emax hprec mx ex lx hmx
          hex mrs1 e1 hfirst hmrs1pos
        have heq1 : fexp prec emax (Zdigits2 mrs1.shr_m + e1) = e1 := by
          simp only [canonical_mantissa, decide_eq_true_eq] at hcan1
          rwa [← Zdigits2_eq_of_pos mrs1.shr_m hmrs1pos] at hcan1
        have hdigit := Zdigits2_mono_pos hmrs1pos hmcbounds.1
        have hmono := fexp_mono prec emax (show
          Zdigits2 mrs1.shr_m + e1 ≤ Zdigits2 mc + e1 by omega)
        rwa [heq1] at hmono
    rw [hresult]
    by_cases hmrs2z : mrs2.shr_m = 0
    · simp [hmrs2z, SpecFloat.valid_binary]
    · have hmrs2pos : 0 < mrs2.shr_m := by omega
      have hcan2 := shr_fexp_canonical_of_pos prec emax hprec mc e1 .loc_Exact
        hmcpos hmcExp mrs2 e2 hsecond hmrs2pos
      simp only [if_neg hmrs2z, if_pos hmrs2pos]
      exact binary_fit_aux_valid_binary prec emax hprec hmax m sx
        (Pos.ofNat2 mrs2.shr_m.toNat) e2 hcan2

/-- Nonnegative inputs at or below their canonical exponent produce valid
    rounding results.  The positive case is the main rounding theorem; the
    zero case necessarily aligns to `emin`, where its rounding choice is zero
    or one and both outcomes are valid. -/
theorem binary_round_aux_valid_binary_of_nonneg (prec emax : Nat)
    (hprec : 0 < prec) (hmax : prec < emax) (m : Mode) (sx : Bool)
    (mx ex : Int) (lx : Location) (hmx : 0 ≤ mx)
    (hex : ex ≤ fexp prec emax (Zdigits2 mx + ex)) :
    SpecFloat.valid_binary prec emax
      (binary_round_aux prec emax m sx mx ex lx) = true := by
  by_cases hm : mx = 0
  · subst mx
    have htarget : fexp prec emax (Zdigits2 0 + ex) = emin prec emax := by
      rw [show Zdigits2 0 = 0 from rfl, Int.zero_add] at hex ⊢
      unfold fexp at hex ⊢
      by_cases hle : ex - (prec : Int) ≤ emin prec emax
      · exact Int.max_eq_right hle
      · have hm := Int.max_eq_left (by omega : emin prec emax ≤ ex - (prec : Int))
        rw [hm] at hex
        omega
    have he : ex ≤ emin prec emax := by rwa [htarget] at hex
    have hzero : fexp prec emax (Zdigits2 0 + emin prec emax) = emin prec emax := by
      rw [show Zdigits2 0 = 0 from rfl, Int.zero_add]
      unfold fexp
      apply Int.max_eq_right
      omega
    have hzdigits1 : Zdigits2 1 = 1 := by
      have h := Zdigits2_pos_toNat_round .xH
      change Zdigits2 1 = 1 at h
      exact h
    have hone : fexp prec emax (Zdigits2 1 + emin prec emax) = emin prec emax := by
      rw [hzdigits1]
      unfold fexp
      apply Int.max_eq_right
      omega
    have hshr0 : shr_fexp prec emax 0 (emin prec emax) .loc_Exact =
        (⟨0, false, false⟩, emin prec emax) := by
      unfold shr_fexp
      rw [hzero]
      simp [shr, shr_record_of_loc]
    have hshr1 : shr_fexp prec emax 1 (emin prec emax) .loc_Exact =
        (⟨1, false, false⟩, emin prec emax) := by
      unfold shr_fexp
      rw [hone]
      simp [shr, shr_record_of_loc]
    have hcanon : canonical_mantissa prec emax .xH (emin prec emax) = true := by
      unfold canonical_mantissa
      rw [decide_eq_true_eq]
      change fexp prec emax (1 + emin prec emax) = emin prec emax
      simpa only [hzdigits1] using hone
    have hofNat1 : Pos.ofNat2 1 = .xH := by
      simpa only [Pos.toNat] using (Pos.ofNat2_toNat .xH)
    rcases hfirst : shr_fexp prec emax 0 ex lx with ⟨mrs, e'⟩
    have hmrs : mrs.shr_m = 0 := by
      have hz := shr_fexp_mantissa_zero prec emax ex lx
      rw [hfirst] at hz
      exact hz
    have he' : e' = emin prec emax := by
      unfold shr_fexp at hfirst
      rw [htarget] at hfirst
      unfold shr at hfirst
      by_cases hs : 0 < emin prec emax - ex
      · rw [if_pos hs] at hfirst
        simp only [Prod.mk.injEq] at hfirst
        omega
      · rw [if_neg hs] at hfirst
        simp only [Prod.mk.injEq] at hfirst
        omega
    have hchoice : choice_mode m sx 0 (loc_of_shr_record mrs) = 0 ∨
        choice_mode m sx 0 (loc_of_shr_record mrs) = 1 := by
      have hb := choice_mode_bounds m sx 0 (loc_of_shr_record mrs)
      omega
    rcases hchoice with hc | hc
    · unfold binary_round_aux
      rw [hfirst]
      simp only
      rw [hmrs, he', hc, hshr0]
      rfl
    · unfold binary_round_aux
      rw [hfirst]
      simp only
      rw [hmrs, he', hc, hshr1]
      rw [if_neg (by decide : (1 : Int) ≠ 0), if_pos (by decide : (0 : Int) < 1)]
      rw [show (1 : Int).toNat = 1 from rfl, hofNat1]
      exact
        binary_fit_aux_valid_binary prec emax hprec hmax m sx .xH
          (emin prec emax) hcanon
  · exact binary_round_aux_valid_binary prec emax hprec hmax m sx mx ex lx
      (by omega) hex

/-- Rounding an intended nonnegative mantissa never enters the totalized NaN
    branch of `binary_round_aux`. -/
theorem binary_round_aux_not_nan (prec emax : Nat) (m : Mode) (sx : Bool)
    (mx ex : Int) (lx : Location) (h : 0 ≤ mx) :
    (binary_round_aux prec emax m sx mx ex lx).is_nan = false := by
  have hfirst : 0 ≤ (shr_fexp prec emax mx ex lx).1.shr_m :=
    shr_fexp_nonneg prec emax mx ex lx h
  have hchoice :
      0 ≤ choice_mode m sx (shr_fexp prec emax mx ex lx).1.shr_m
        (loc_of_shr_record (shr_fexp prec emax mx ex lx).1) := by
    have hb := choice_mode_bounds m sx
      (shr_fexp prec emax mx ex lx).1.shr_m
      (loc_of_shr_record (shr_fexp prec emax mx ex lx).1)
    omega
  have hsecond :
      0 ≤ (shr_fexp prec emax
        (choice_mode m sx (shr_fexp prec emax mx ex lx).1.shr_m
          (loc_of_shr_record (shr_fexp prec emax mx ex lx).1))
        (shr_fexp prec emax mx ex lx).2 .loc_Exact).1.shr_m :=
    shr_fexp_nonneg prec emax _ _ .loc_Exact hchoice
  unfold binary_round_aux
  dsimp only
  by_cases hz :
      (shr_fexp prec emax
        (choice_mode m sx (shr_fexp prec emax mx ex lx).1.shr_m
          (loc_of_shr_record (shr_fexp prec emax mx ex lx).1))
        (shr_fexp prec emax mx ex lx).2 .loc_Exact).1.shr_m = 0
  · simp [hz, SpecFloat.is_nan]
  · have hpos : 0 <
        (shr_fexp prec emax
          (choice_mode m sx (shr_fexp prec emax mx ex lx).1.shr_m
            (loc_of_shr_record (shr_fexp prec emax mx ex lx).1))
          (shr_fexp prec emax mx ex lx).2 .loc_Exact).1.shr_m := by
      omega
    simp only [if_neg hz, if_pos hpos]
    exact binary_fit_aux_not_nan prec emax m sx _ _

/-- For the nonnegative mantissas admitted by the rounding pipeline,
    `binary_round_aux` preserves the requested sign through zero, finite, and
    overflow results.  The unreachable negative-mantissa branch is discharged
    by the same structural bound as `binary_round_aux_not_nan`. -/
theorem binary_round_aux_sign (prec emax : Nat) (m : Mode) (sx : Bool)
    (mx ex : Int) (lx : Location) (h : 0 ≤ mx) :
    (binary_round_aux prec emax m sx mx ex lx).sign = sx := by
  have hfirst : 0 ≤ (shr_fexp prec emax mx ex lx).1.shr_m :=
    shr_fexp_nonneg prec emax mx ex lx h
  have hchoice :
      0 ≤ choice_mode m sx (shr_fexp prec emax mx ex lx).1.shr_m
        (loc_of_shr_record (shr_fexp prec emax mx ex lx).1) := by
    have hb := choice_mode_bounds m sx
      (shr_fexp prec emax mx ex lx).1.shr_m
      (loc_of_shr_record (shr_fexp prec emax mx ex lx).1)
    omega
  have hsecond :
      0 ≤ (shr_fexp prec emax
        (choice_mode m sx (shr_fexp prec emax mx ex lx).1.shr_m
          (loc_of_shr_record (shr_fexp prec emax mx ex lx).1))
        (shr_fexp prec emax mx ex lx).2 .loc_Exact).1.shr_m :=
    shr_fexp_nonneg prec emax _ _ .loc_Exact hchoice
  unfold binary_round_aux
  dsimp only
  by_cases hz :
      (shr_fexp prec emax
        (choice_mode m sx (shr_fexp prec emax mx ex lx).1.shr_m
          (loc_of_shr_record (shr_fexp prec emax mx ex lx).1))
        (shr_fexp prec emax mx ex lx).2 .loc_Exact).1.shr_m = 0
  · simp [hz, SpecFloat.sign]
  · have hpos : 0 <
        (shr_fexp prec emax
          (choice_mode m sx (shr_fexp prec emax mx ex lx).1.shr_m
            (loc_of_shr_record (shr_fexp prec emax mx ex lx).1))
          (shr_fexp prec emax mx ex lx).2 .loc_Exact).1.shr_m := by
      omega
    simp only [if_neg hz, if_pos hpos]
    exact binary_fit_aux_sign prec emax m sx _ _

/-- Coq stdlib `SpecFloat.shl_align`: shift the mantissa left so the exponent
    drops to `ex'` (no-op when `ex ≤ ex'`).
    Coq: `match ex' - ex with Zneg d => (Pos.iter xO mx d, ex') | _ => (mx, ex)`. -/
def shl_align (mx : Pos) (ex ex' : Int) : Pos × Int :=
  if ex' < ex then (Pos.shiftl_nat mx (ex - ex').toNat, ex') else (mx, ex)

/-- Left-shifting a positive by `n` adds exactly `n` binary digits. -/
theorem digits2_shiftl_nat_round (p : Pos) (n : Nat) :
    (p.shiftl_nat n).digits2.toNat = p.digits2.toNat + n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Pos.shiftl_nat, Pos.digits2, Pos.toNat_succ, ih]
    omega

/-- If the requested exponent is not higher than the source exponent, alignment
    always exposes that requested exponent.  In the strict case this is the
    shifted branch; at equality the no-op branch has the same projection. -/
theorem shl_align_snd_of_le (mx : Pos) (ex ex' : Int) (h : ex' ≤ ex) :
    (shl_align mx ex ex').2 = ex' := by
  by_cases hlt : ex' < ex
  · simp [shl_align, hlt]
  · have heq : ex' = ex := Int.le_antisymm h (Int.le_of_not_gt hlt)
    subst ex'
    simp [shl_align]

/-- When the target exponent is not lower, `shl_align` is a genuine no-op. -/
theorem shl_align_eq_self_of_not_lt (mx : Pos) (ex ex' : Int) (h : ¬ ex' < ex) :
    shl_align mx ex ex' = (mx, ex) := by
  simp [shl_align, h]

/-- Flocq `BinarySingleNaN.shl_align_fexp` (stdlib inlines this in
    `binary_round`): align the mantissa to the format's canonical exponent. -/
def shl_align_fexp (prec emax : Nat) (mx : Pos) (ex : Int) : Pos × Int :=
  shl_align mx ex (fexp prec emax ((mx.digits2.toNat : Int) + ex))

/-- `shl_align_fexp` establishes the exponent precondition consumed by
    `binary_round_aux_valid_binary`.  This is the integer component of Flocq
    `BinarySingleNaN.shl_align_fexp_correct`. -/
theorem shl_align_fexp_exponent_le (prec emax : Nat) (mx : Pos) (ex : Int)
    (mx' : Pos) (ex' : Int)
    (hs : shl_align_fexp prec emax mx ex = (mx', ex')) :
    ex' ≤ fexp prec emax ((mx'.digits2.toNat : Int) + ex') := by
  let d := mx.digits2.toNat
  let target := fexp prec emax ((d : Int) + ex)
  unfold shl_align_fexp at hs
  change shl_align mx ex target = (mx', ex') at hs
  unfold shl_align at hs
  by_cases hlt : target < ex
  · rw [if_pos hlt] at hs
    simp only [Prod.mk.injEq] at hs
    rw [← hs.1, ← hs.2, digits2_shiftl_nat_round]
    let n := (ex - target).toNat
    have hncast : (n : Int) = ex - target :=
      Int.toNat_of_nonneg (by omega)
    change target ≤ fexp prec emax (((d + n : Nat) : Int) + target)
    rw [Int.natCast_add, hncast]
    have harg : (d : Int) + (ex - target) + target = (d : Int) + ex := by omega
    rw [harg]
    change target ≤ target
    exact Int.le_refl target
  · rw [if_neg hlt] at hs
    simp only [Prod.mk.injEq] at hs
    rw [← hs.1, ← hs.2]
    change ex ≤ target
    omega

/-- Flocq `BinarySingleNaN.binary_round` (stdlib `SpecFloat.binary_round` at
    `mode_NE`): round an exact `±mx·2^ex`. -/
def binary_round (prec emax : Nat) (m : Mode) (sx : Bool) (mx : Pos) (ex : Int) :
    SpecFloat :=
  let (mz, ez) := shl_align_fexp prec emax mx ex
  binary_round_aux prec emax m sx (mz.toNat : Int) ez .loc_Exact

/-- Flocq `BinarySingleNaN.binary_normalize` (SF-valued, as in stdlib
    `SpecFloat.binary_normalize`; Flocq's `Binary.v` version wraps it into a
    `binary_float` — see `BinaryFloat.binary_normalize` below): round an exact
    `m·2^e`, with `szero` the sign to give a zero result. -/
def binary_normalize (prec emax : Nat) (m : Mode) (mz e : Int) (szero : Bool) :
    SpecFloat :=
  if mz = 0 then .S754_zero szero
  else if 0 < mz then binary_round prec emax m false (Pos.ofNat2 mz.toNat) e
  else binary_round prec emax m true (Pos.ofNat2 (-mz).toNat) e

/-- Rounding a positive mantissa produces a valid `SpecFloat` under Flocq's
    format side conditions.  This is the validity projection of
    `BinarySingleNaN.binary_round_correct`. -/
theorem binary_round_valid_binary (prec emax : Nat)
    (hprec : 0 < prec) (hmax : prec < emax) (m : Mode) (sx : Bool)
    (mx : Pos) (ex : Int) :
    SpecFloat.valid_binary prec emax (binary_round prec emax m sx mx ex) = true := by
  rcases hsa : shl_align_fexp prec emax mx ex with ⟨mz, ez⟩
  have hpre := shl_align_fexp_exponent_le prec emax mx ex mz ez hsa
  have hmz : (0 : Int) < (mz.toNat : Int) :=
    Int.ofNat_lt.mpr (Pos.toNat_pos mz)
  unfold binary_round
  rw [hsa]
  apply binary_round_aux_valid_binary prec emax hprec hmax m sx
    (mz.toNat : Int) ez .loc_Exact hmz
  rwa [Zdigits2_pos_toNat_round]

/-- Normalization produces a valid `SpecFloat` under Flocq's format side
    conditions.  Both nonzero branches reduce to `binary_round`; zero is valid
    by construction. -/
theorem binary_normalize_valid_binary (prec emax : Nat)
    (hprec : 0 < prec) (hmax : prec < emax) (m : Mode)
    (mz e : Int) (szero : Bool) :
    SpecFloat.valid_binary prec emax
      (binary_normalize prec emax m mz e szero) = true := by
  unfold binary_normalize
  by_cases hz : mz = 0
  · simp [hz, SpecFloat.valid_binary]
  · rw [if_neg hz]
    by_cases hp : 0 < mz
    · rw [if_pos hp]
      exact binary_round_valid_binary prec emax hprec hmax m false
        (Pos.ofNat2 mz.toNat) e
    · rw [if_neg hp]
      exact binary_round_valid_binary prec emax hprec hmax m true
        (Pos.ofNat2 (-mz).toNat) e

/-- An exact positive/negative mantissa passed through `binary_round` cannot
    produce NaN; its mantissa conversion is positive by construction. -/
theorem binary_round_not_nan (prec emax : Nat) (m : Mode) (sx : Bool)
    (mx : Pos) (ex : Int) :
    (binary_round prec emax m sx mx ex).is_nan = false := by
  unfold binary_round
  apply binary_round_aux_not_nan
  exact Int.natCast_nonneg _

/-- Rounding an exact positive mantissa preserves its supplied sign. -/
theorem binary_round_sign (prec emax : Nat) (m : Mode) (sx : Bool)
    (mx : Pos) (ex : Int) :
    (binary_round prec emax m sx mx ex).sign = sx := by
  unfold binary_round
  apply binary_round_aux_sign
  exact Int.natCast_nonneg _

/-- The normalizer never produces a NaN: both nonzero branches feed
    `binary_round` a positive `Pos` mantissa, and the zero branch is explicit. -/
theorem binary_normalize_not_nan (prec emax : Nat) (m : Mode)
    (mz e : Int) (szero : Bool) :
    (binary_normalize prec emax m mz e szero).is_nan = false := by
  unfold binary_normalize
  by_cases hz : mz = 0
  · simp [hz, SpecFloat.is_nan]
  · rw [if_neg hz]
    by_cases hp : 0 < mz
    · rw [if_pos hp]
      exact binary_round_not_nan prec emax m false (Pos.ofNat2 mz.toNat) e
    · rw [if_neg hp]
      exact binary_round_not_nan prec emax m true (Pos.ofNat2 (-mz).toNat) e

/-- The sign selected by normalization is the explicit zero sign for a zero
    mantissa and otherwise the sign of the exact integer mantissa.  This is the
    real-free counterpart of the sign clause in `binary_normalize_correct`. -/
theorem binary_normalize_sign (prec emax : Nat) (m : Mode)
    (mz e : Int) (szero : Bool) :
    (binary_normalize prec emax m mz e szero).sign =
      if mz = 0 then szero else decide (mz < 0) := by
  unfold binary_normalize
  by_cases hz : mz = 0
  · simp [hz, SpecFloat.sign]
  · rw [if_neg hz]
    by_cases hp : 0 < mz
    · rw [if_pos hp, binary_round_sign]
      simp [hz, show ¬mz < 0 by omega]
    · have hn : mz < 0 := by omega
      rw [if_neg hp, binary_round_sign]
      simp [hz, hn]

/-! ## Mode-parameterized arithmetic on `SpecFloat`
    Bodies are Flocq `BinarySingleNaN.Bplus`/`Bminus`/`Bmult`/`Bdiv`/`Bsqrt`/`Bfma`
    verbatim (constructors renamed `B754_* ↦ S754_*`, proofs erased); Coq stdlib's
    `SFadd`/`SFsub`/`SFmul`/`SFdiv`/`SFsqrt` are the `mode_NE` instances. -/

/-- Flocq `BinarySingleNaN.Fplus_naive`: exact sum of two finite floats after
    aligning both to the common exponent `ez`. -/
def Fplus_naive (sx : Bool) (mx : Pos) (ex : Int) (sy : Bool) (my : Pos) (ey ez : Int) :
    Int :=
  cond_Zopp sx (((shl_align mx ex ez).1.toNat : Int)) +
  cond_Zopp sy (((shl_align my ey ez).1.toNat : Int))

/-- Flocq `BinarySingleNaN.Bplus` on `SpecFloat` (stdlib `SFadd` at `mode_NE`). -/
def SFadd (prec emax : Nat) (m : Mode) (x y : SpecFloat) : SpecFloat :=
  match x, y with
  | .S754_nan, _ | _, .S754_nan => .S754_nan
  | .S754_infinity sx, .S754_infinity sy => if sx == sy then x else .S754_nan
  | .S754_infinity _, _ => x
  | _, .S754_infinity _ => y
  | .S754_zero sx, .S754_zero sy =>
    if sx == sy then x else .S754_zero (m == .mode_DN)
  | .S754_zero _, _ => y
  | _, .S754_zero _ => x
  | .S754_finite sx mx ex, .S754_finite sy my ey =>
    let ez := min ex ey
    binary_normalize prec emax m (Fplus_naive sx mx ex sy my ey ez) ez
      (m == .mode_DN)

/-- Valid inputs give a valid addition result.  All genuinely arithmetic
    finite cases go through `binary_normalize_valid_binary`; the remaining
    branches preserve an input or return a trivially valid class. -/
theorem SFadd_valid_binary (prec emax : Nat)
    (hprec : 0 < prec) (hmax : prec < emax) (m : Mode) (x y : SpecFloat)
    (hx : SpecFloat.valid_binary prec emax x = true)
    (hy : SpecFloat.valid_binary prec emax y = true) :
    SpecFloat.valid_binary prec emax (SFadd prec emax m x y) = true := by
  cases x <;> cases y <;>
    simp_all [SFadd, SpecFloat.valid_binary]
  all_goals try
    rename_i sx sy
    by_cases h : sx = sy <;> simp [h]
  exact binary_normalize_valid_binary prec emax hprec hmax _ _ _ _

/-- Flocq `BinarySingleNaN.Bminus` on `SpecFloat` (stdlib `SFsub` at `mode_NE`). -/
def SFsub (prec emax : Nat) (m : Mode) (x y : SpecFloat) : SpecFloat :=
  match x, y with
  | .S754_nan, _ | _, .S754_nan => .S754_nan
  | .S754_infinity sx, .S754_infinity sy => if sx == !sy then x else .S754_nan
  | .S754_infinity _, _ => x
  | _, .S754_infinity sy => .S754_infinity (!sy)
  | .S754_zero sx, .S754_zero sy =>
    if sx == !sy then x else .S754_zero (m == .mode_DN)
  | .S754_zero _, .S754_finite sy my ey => .S754_finite (!sy) my ey
  | _, .S754_zero _ => x
  | .S754_finite sx mx ex, .S754_finite sy my ey =>
    let ez := min ex ey
    binary_normalize prec emax m (Fplus_naive sx mx ex (!sy) my ey ez) ez
      (m == .mode_DN)

/-- Valid inputs give a valid subtraction result. -/
theorem SFsub_valid_binary (prec emax : Nat)
    (hprec : 0 < prec) (hmax : prec < emax) (m : Mode) (x y : SpecFloat)
    (hx : SpecFloat.valid_binary prec emax x = true)
    (hy : SpecFloat.valid_binary prec emax y = true) :
    SpecFloat.valid_binary prec emax (SFsub prec emax m x y) = true := by
  cases x <;> cases y <;>
    simp_all [SFsub, SpecFloat.valid_binary]
  all_goals try
    rename_i sx sy
    by_cases h : sx = !sy <;> simp [h]
  exact binary_normalize_valid_binary prec emax hprec hmax _ _ _ _

/-- Flocq `BinarySingleNaN.Bmult` on `SpecFloat` (stdlib `SFmul` at `mode_NE`).
    Deviation: Coq's finite case passes `Zpos (mx * my)`; we multiply the `Int`
    images (same integer). -/
def SFmul (prec emax : Nat) (m : Mode) (x y : SpecFloat) : SpecFloat :=
  match x, y with
  | .S754_nan, _ | _, .S754_nan => .S754_nan
  | .S754_infinity sx, .S754_infinity sy => .S754_infinity (Bool.xor sx sy)
  | .S754_infinity sx, .S754_finite sy _ _ => .S754_infinity (Bool.xor sx sy)
  | .S754_finite sx _ _, .S754_infinity sy => .S754_infinity (Bool.xor sx sy)
  | .S754_infinity _, .S754_zero _ => .S754_nan
  | .S754_zero _, .S754_infinity _ => .S754_nan
  | .S754_finite sx _ _, .S754_zero sy => .S754_zero (Bool.xor sx sy)
  | .S754_zero sx, .S754_finite sy _ _ => .S754_zero (Bool.xor sx sy)
  | .S754_zero sx, .S754_zero sy => .S754_zero (Bool.xor sx sy)
  | .S754_finite sx mx ex, .S754_finite sy my ey =>
    binary_round_aux prec emax m (Bool.xor sx sy)
      ((mx.toNat : Int) * (my.toNat : Int)) (ex + ey) .loc_Exact

/-- The radix-2 digit count of a positive product loses at most one digit
    from the sum of the operand digit counts.  This is the integer-only
    specialization of Flocq `Digits.Zdigits_mult_ge` used by multiplication. -/
theorem Zdigits2_mul_ge (a b : Int) (ha : 0 < a) (hb : 0 < b) :
    Zdigits2 a + Zdigits2 b - 1 ≤ Zdigits2 (a * b) := by
  let pa := Pos.ofNat2 a.toNat
  let pb := Pos.ofNat2 b.toNat
  let pc := Pos.ofNat2 (a * b).toNat
  let da := pa.digits2.toNat
  let db := pb.digits2.toNat
  let dc := pc.digits2.toNat
  have haCast : (a.toNat : Int) = a := Int.toNat_of_nonneg (by omega)
  have hbCast : (b.toNat : Int) = b := Int.toNat_of_nonneg (by omega)
  have hab : 0 < a * b := Int.mul_pos ha hb
  have habCast : ((a * b).toNat : Int) = a * b :=
    Int.toNat_of_nonneg (by omega)
  have haNat : 0 < a.toNat := by
    apply Int.ofNat_lt.mp
    simpa [haCast] using ha
  have hbNat : 0 < b.toNat := by
    apply Int.ofNat_lt.mp
    simpa [hbCast] using hb
  have habNat : 0 < (a * b).toNat := by
    apply Int.ofNat_lt.mp
    simpa [habCast] using hab
  have hpa : pa.toNat = a.toNat := Pos.toNat_ofNat2 _ haNat
  have hpb : pb.toNat = b.toNat := Pos.toNat_ofNat2 _ hbNat
  have hpc : pc.toNat = (a * b).toNat := Pos.toNat_ofNat2 _ habNat
  have hmulNat : (a * b).toNat = a.toNat * b.toNat := by
    apply Int.natCast_inj.mp
    rw [habCast, Int.natCast_mul, haCast, hbCast]
  have hda : 0 < da := Pos.toNat_pos pa.digits2
  have hdb : 0 < db := Pos.toNat_pos pb.digits2
  have hlowA : 2 ^ (da - 1) ≤ a.toNat := by
    have hs := (Pos.digits2_spec pa).1
    have hp : 2 ^ (da - 1) * 2 = 2 ^ da := by
      rw [← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hda]
    rw [← hp, hpa] at hs
    omega
  have hlowB : 2 ^ (db - 1) ≤ b.toNat := by
    have hs := (Pos.digits2_spec pb).1
    have hp : 2 ^ (db - 1) * 2 = 2 ^ db := by
      rw [← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hdb]
    rw [← hp, hpb] at hs
    omega
  have hlow : 2 ^ ((da - 1) + (db - 1)) ≤ (a * b).toNat := by
    rw [Nat.pow_add, hmulNat]
    exact Nat.mul_le_mul hlowA hlowB
  have hupper : (a * b).toNat < 2 ^ dc := by
    have hs := (Pos.digits2_spec pc).2
    rwa [hpc] at hs
  have hdigitsNat : da + db - 1 ≤ dc := by
    have hk : da + db - 1 = (da - 1) + (db - 1) + 1 := by omega
    rw [hk]
    by_cases hg : (da - 1) + (db - 1) + 1 ≤ dc
    · exact hg
    · have hdc : dc ≤ (da - 1) + (db - 1) := by omega
      have hp := Nat.pow_le_pow_right (n := 2) (by decide) hdc
      omega
  rw [Zdigits2_eq_of_pos a ha, Zdigits2_eq_of_pos b hb,
    Zdigits2_eq_of_pos (a * b) hab]
  change (da : Int) + (db : Int) - 1 ≤ (dc : Int)
  have hi := Int.ofNat_le.mpr hdigitsNat
  omega

/-- A bounded finite mantissa is either subnormal (its exponent is `emin`) or
    has exactly `prec` digits.  This is the discrete case split hidden in the
    equation defining `canonical_mantissa`. -/
theorem bounded_exponent_eq_emin_or_digits_eq (prec emax : Nat)
    (mx : Pos) (ex : Int) (h : bounded prec emax mx ex = true) :
    ex = emin prec emax ∨ mx.digits2.toNat = prec := by
  simp only [bounded, canonical_mantissa, fexp, Bool.and_eq_true,
    decide_eq_true_eq] at h
  rcases h with ⟨hcan, _⟩
  by_cases hle : (mx.digits2.toNat : Int) + ex - (prec : Int) ≤ emin prec emax
  · left
    have hm := Int.max_eq_right hle
    omega
  · right
    have hm := Int.max_eq_left (by omega : emin prec emax ≤
      (mx.digits2.toNat : Int) + ex - (prec : Int))
    have hd : (mx.digits2.toNat : Int) = (prec : Int) := by omega
    exact Int.ofNat_inj.mp hd

/-- The exact product exponent is at or below its canonical exponent.  This
    is the arithmetic precondition consumed by `binary_round_aux_valid_binary`
    in the finite multiplication branch. -/
theorem SFmul_round_exponent_le (prec emax : Nat)
    (hprec : 0 < prec) (hmax : prec < emax)
    (mx my : Pos) (ex ey : Int)
    (hx : bounded prec emax mx ex = true)
    (hy : bounded prec emax my ey = true) :
    ex + ey ≤ fexp prec emax
      (Zdigits2 ((mx.toNat : Int) * (my.toNat : Int)) + (ex + ey)) := by
  have hmx : (0 : Int) < (mx.toNat : Int) := Int.ofNat_lt.mpr (Pos.toNat_pos mx)
  have hmy : (0 : Int) < (my.toNat : Int) := Int.ofNat_lt.mpr (Pos.toNat_pos my)
  have hxy := Zdigits2_mul_ge (mx.toNat : Int) (my.toNat : Int) hmx hmy
  have hdxEq : Zdigits2 (mx.toNat : Int) = (mx.digits2.toNat : Int) :=
    Zdigits2_pos_toNat_round mx
  have hdyEq : Zdigits2 (my.toNat : Int) = (my.digits2.toNat : Int) :=
    Zdigits2_pos_toNat_round my
  rw [hdxEq, hdyEq] at hxy
  have hdx : (0 : Int) < Zdigits2 (mx.toNat : Int) := by
    rw [hdxEq]
    exact Int.ofNat_lt.mpr (Pos.toNat_pos mx.digits2)
  have hdy : (0 : Int) < Zdigits2 (my.toNat : Int) := by
    rw [hdyEq]
    exact Int.ofNat_lt.mpr (Pos.toNat_pos my.digits2)
  have hem : emin prec emax ≤ 0 := by
    unfold emin
    omega
  rcases bounded_exponent_eq_emin_or_digits_eq prec emax mx ex hx with
      hex | hdxprec <;>
    rcases bounded_exponent_eq_emin_or_digits_eq prec emax my ey hy with
      hey | hdyprec
  · rw [hex, hey]
    unfold fexp
    exact Int.le_trans (by omega) (Int.le_max_right _ _)
  · have hprod : (prec : Int) ≤
        Zdigits2 ((mx.toNat : Int) * (my.toNat : Int)) := by
      have : Zdigits2 (my.toNat : Int) = (prec : Int) := by
        rw [hdyEq, hdyprec]
      omega
    unfold fexp
    exact Int.le_trans (by omega) (Int.le_max_left _ _)
  · have hprod : (prec : Int) ≤
        Zdigits2 ((mx.toNat : Int) * (my.toNat : Int)) := by
      have : Zdigits2 (mx.toNat : Int) = (prec : Int) := by
        rw [hdxEq, hdxprec]
      omega
    unfold fexp
    exact Int.le_trans (by omega) (Int.le_max_left _ _)
  · have hprod : (prec : Int) ≤
        Zdigits2 ((mx.toNat : Int) * (my.toNat : Int)) := by
      have hxprec : Zdigits2 (mx.toNat : Int) = (prec : Int) := by
        rw [hdxEq, hdxprec]
      have hyprec : Zdigits2 (my.toNat : Int) = (prec : Int) := by
        rw [hdyEq, hdyprec]
      omega
    unfold fexp
    exact Int.le_trans (by omega) (Int.le_max_left _ _)

/-- Valid payload-free operands give a valid multiplication result. -/
theorem SFmul_valid_binary (prec emax : Nat)
    (hprec : 0 < prec) (hmax : prec < emax) (m : Mode) (x y : SpecFloat)
    (hx : SpecFloat.valid_binary prec emax x = true)
    (hy : SpecFloat.valid_binary prec emax y = true) :
    SpecFloat.valid_binary prec emax (SFmul prec emax m x y) = true := by
  cases x <;> cases y <;>
    simp_all [SFmul, SpecFloat.valid_binary]
  rename_i sx mx ex sy my ey
  apply binary_round_aux_valid_binary prec emax hprec hmax m (Bool.xor sx sy)
  · exact Int.mul_pos
      (Int.ofNat_lt.mpr (Pos.toNat_pos mx))
      (Int.ofNat_lt.mpr (Pos.toNat_pos my))
  · exact SFmul_round_exponent_le prec emax hprec hmax mx my ex ey hx hy

/-- Coq stdlib `SpecFloat.new_location_even` (= Flocq `Calc/Bracket.v`
    `new_location_even` with inner location `loc_Exact`). -/
def new_location_even (nb_steps k : Int) : Location :=
  if k == 0 then .loc_Exact else .loc_Inexact (Zcompare (2 * k) nb_steps)

/-- Coq stdlib `SpecFloat.new_location_odd`. -/
def new_location_odd (nb_steps k : Int) : Location :=
  if k == 0 then .loc_Exact
  else
    .loc_Inexact
      (match Zcompare (2 * k + 1) nb_steps with
       | .lt => .lt
       | .eq => .lt
       | .gt => .gt)

/-- Coq stdlib `SpecFloat.new_location`: position of a value known to be `k`
    steps (plus the fraction described by the location) into an interval cut
    into `nb_steps` pieces. -/
def new_location (nb_steps k : Int) : Location :=
  if nb_steps % 2 == 0 then new_location_even nb_steps k
  else new_location_odd nb_steps k

/-- Coq stdlib `SpecFloat.SFdiv_core_binary` (= Flocq `BinarySingleNaN.Fdiv_core_binary`):
    scale the dividend so the quotient has at least `prec` digits, divide with
    remainder, and turn the remainder into a location.
    Deviations: `Z.shiftl m1 s` is `m1 * 2 ^ s.toNat`; `Z.div_eucl` is `/`+`%`
    (`ediv`/`emod`, which agree with Coq's floored `Z.div_eucl` since `m2 > 0`). -/
def SFdiv_core_binary (prec emax : Nat) (m1 e1 m2 e2 : Int) : Int × Int × Location :=
  let d1 := Zdigits2 m1
  let d2 := Zdigits2 m2
  let e' := min (fexp prec emax (d1 + e1 - (d2 + e2))) (e1 - e2)
  let s := e1 - e2 - e'
  let m' := if 0 < s then m1 * 2 ^ s.toNat else if s == 0 then m1 else 0
  let q := m' / m2
  let r := m' % m2
  (q, e', new_location m2 r)

/-- The division core returns a nonnegative mantissa at or below its canonical
    exponent.  Above `emin`, scaling guarantees at least `prec` quotient bits;
    at or below `emin`, the FLT exponent floor itself supplies the bound. -/
theorem SFdiv_core_nonneg_exponent_le (prec emax : Nat) (hprec : 0 < prec)
    (m1 e1 m2 e2 : Int) (hm1 : 0 < m1) (hm2 : 0 < m2) :
    let core := SFdiv_core_binary prec emax m1 e1 m2 e2
    0 ≤ core.1 ∧
      core.2.1 ≤ fexp prec emax (Zdigits2 core.1 + core.2.1) := by
  let d1 := Zdigits2 m1
  let d2 := Zdigits2 m2
  let t := e1 - e2
  let k := d1 + e1 - (d2 + e2)
  let e' := min (fexp prec emax k) t
  let s := t - e'
  let m' := if 0 < s then m1 * 2 ^ s.toNat else if s == 0 then m1 else 0
  let q := m' / m2
  change 0 ≤ q ∧ e' ≤ fexp prec emax (Zdigits2 q + e')
  have heLeft : e' ≤ fexp prec emax k := by
    dsimp [e']
    exact Int.min_le_left _ _
  have heRight : e' ≤ t := by
    dsimp [e']
    exact Int.min_le_right _ _
  have hs : 0 ≤ s := by dsimp [s]; omega
  have hsCast : (s.toNat : Int) = s := Int.toNat_of_nonneg hs
  have hm' : m' = m1 * 2 ^ s.toNat := by
    dsimp [m']
    by_cases hp : 0 < s
    · rw [if_pos hp]
    · have hz : s = 0 := by omega
      simp [hz]
  have hm'nonneg : 0 ≤ m' := by
    rw [hm']
    exact Int.mul_nonneg (Int.le_of_lt hm1) (Int.pow_nonneg (by omega))
  have hqnonneg : 0 ≤ q := by
    dsimp [q]
    exact Int.ediv_nonneg hm'nonneg (Int.le_of_lt hm2)
  constructor
  · exact hqnonneg
  · by_cases hemin : e' ≤ emin prec emax
    · exact Int.le_trans hemin (Int.le_max_right _ _)
    · have heNormal : e' ≤ k - (prec : Int) := by
        unfold fexp at heLeft
        by_cases hk : k - (prec : Int) ≤ emin prec emax
        · rw [Int.max_eq_right hk] at heLeft
          omega
        · rwa [Int.max_eq_left (by omega)] at heLeft
      let p1 := Pos.ofNat2 m1.toNat
      let p2 := Pos.ofNat2 m2.toNat
      let n1 := p1.digits2.toNat
      let n2 := p2.digits2.toNat
      let ns := s.toNat
      have hd1 : d1 = (n1 : Int) := by
        dsimp [d1, n1, p1]
        exact Zdigits2_eq_of_pos m1 hm1
      have hd2 : d2 = (n2 : Int) := by
        dsimp [d2, n2, p2]
        exact Zdigits2_eq_of_pos m2 hm2
      have hn1 : 0 < n1 := Pos.toNat_pos p1.digits2
      have hn2 : 0 < n2 := Pos.toNat_pos p2.digits2
      have hprecScale : (prec : Int) ≤ (n1 : Int) + s - (n2 : Int) := by
        dsimp [k, t] at heNormal
        rw [hd1, hd2] at heNormal
        omega
      have hindex : prec - 1 + n2 ≤ n1 - 1 + ns := by
        apply Int.ofNat_le.mp
        rw [Int.natCast_add, Int.natCast_add,
          Int.natCast_sub (by omega : 1 ≤ prec),
          Int.natCast_sub (by omega : 1 ≤ n1)]
        change (prec : Int) - 1 + (n2 : Int) ≤
          (n1 : Int) - 1 + (ns : Int)
        have hns : (ns : Int) = s := by exact hsCast
        omega
      have hlower1 : (2 : Int) ^ (n1 - 1) ≤ m1 := by
        have hb := pow_Zdigits2_bounds m1 hm1
        change (2 : Int) ^ (n1 - 1) ≤ m1 ∧ m1 < (2 : Int) ^ n1 at hb
        exact hb.1
      have hupper2 : m2 ≤ (2 : Int) ^ n2 := by
        have hb := pow_Zdigits2_bounds m2 hm2
        change (2 : Int) ^ (n2 - 1) ≤ m2 ∧ m2 < (2 : Int) ^ n2 at hb
        omega
      have hpowNat := Nat.pow_le_pow_right (n := 2) (by decide) hindex
      have hpow : (2 : Int) ^ (prec - 1 + n2) ≤
          (2 : Int) ^ (n1 - 1 + ns) := by
        calc
          (2 : Int) ^ (prec - 1 + n2) =
              ((2 ^ (prec - 1 + n2) : Nat) : Int) := by
                simp [Int.natCast_pow]
          _ ≤ ((2 ^ (n1 - 1 + ns) : Nat) : Int) := Int.ofNat_le.mpr hpowNat
          _ = (2 : Int) ^ (n1 - 1 + ns) := Int.natCast_pow 2 _
      have hmul : (2 : Int) ^ (prec - 1) * m2 ≤ m1 * 2 ^ ns := by
        calc
          (2 : Int) ^ (prec - 1) * m2 ≤
              (2 : Int) ^ (prec - 1) * 2 ^ n2 :=
                Int.mul_le_mul_of_nonneg_left hupper2 (Int.pow_nonneg (by omega))
          _ = (2 : Int) ^ (prec - 1 + n2) := by rw [Int.pow_add]
          _ ≤ (2 : Int) ^ (n1 - 1 + ns) := hpow
          _ = (2 : Int) ^ (n1 - 1) * 2 ^ ns := by rw [Int.pow_add]
          _ ≤ m1 * 2 ^ ns :=
            Int.mul_le_mul_of_nonneg_right hlower1 (Int.pow_nonneg (by omega))
      have hqLower : (2 : Int) ^ (prec - 1) ≤ q := by
        dsimp [q]
        rw [hm']
        change (2 : Int) ^ (prec - 1) ≤ m1 * 2 ^ ns / m2
        exact (Int.le_ediv_iff_mul_le hm2).2 hmul
      have hqpos : 0 < q := Int.lt_of_lt_of_le (Int.pow_pos (by omega)) hqLower
      have hqDigits : (prec : Int) ≤ Zdigits2 q := by
        rw [Zdigits2_eq_of_pos q hqpos]
        let pq := Pos.ofNat2 q.toNat
        let nq := pq.digits2.toNat
        change (prec : Int) ≤ (nq : Int)
        by_cases hd : prec ≤ nq
        · exact Int.ofNat_le.mpr hd
        · have hnq : nq ≤ prec - 1 := by omega
          have hpNat := Nat.pow_le_pow_right (n := 2) (by decide) hnq
          have hp : (2 : Int) ^ nq ≤ (2 : Int) ^ (prec - 1) := by
            calc
              (2 : Int) ^ nq = ((2 ^ nq : Nat) : Int) := by
                simp [Int.natCast_pow]
              _ ≤ ((2 ^ (prec - 1) : Nat) : Int) := Int.ofNat_le.mpr hpNat
              _ = (2 : Int) ^ (prec - 1) := Int.natCast_pow 2 _
          have hupper := (pow_Zdigits2_bounds q hqpos).2
          change q < (2 : Int) ^ nq at hupper
          omega
      unfold fexp
      exact Int.le_trans (by omega) (Int.le_max_left _ _)

/-- Flocq `BinarySingleNaN.Bdiv` on `SpecFloat` (stdlib `SFdiv` at `mode_NE`). -/
def SFdiv (prec emax : Nat) (m : Mode) (x y : SpecFloat) : SpecFloat :=
  match x, y with
  | .S754_nan, _ | _, .S754_nan => .S754_nan
  | .S754_infinity _, .S754_infinity _ => .S754_nan
  | .S754_infinity sx, .S754_finite sy _ _ => .S754_infinity (Bool.xor sx sy)
  | .S754_finite sx _ _, .S754_infinity sy => .S754_zero (Bool.xor sx sy)
  | .S754_infinity sx, .S754_zero sy => .S754_infinity (Bool.xor sx sy)
  | .S754_zero sx, .S754_infinity sy => .S754_zero (Bool.xor sx sy)
  | .S754_finite sx _ _, .S754_zero sy => .S754_infinity (Bool.xor sx sy)
  | .S754_zero sx, .S754_finite sy _ _ => .S754_zero (Bool.xor sx sy)
  | .S754_zero _, .S754_zero _ => .S754_nan
  | .S754_finite sx mx ex, .S754_finite sy my ey =>
    let (mz, ez, lz) := SFdiv_core_binary prec emax (mx.toNat : Int) ex (my.toNat : Int) ey
    binary_round_aux prec emax m (Bool.xor sx sy) mz ez lz

/-- Valid payload-free operands give a valid division result.  The finite core
    invariant includes gradual-underflow quotients whose integer mantissa is
    zero but whose location remains inexact. -/
theorem SFdiv_valid_binary (prec emax : Nat)
    (hprec : 0 < prec) (hmax : prec < emax) (m : Mode) (x y : SpecFloat)
    (hx : SpecFloat.valid_binary prec emax x = true)
    (hy : SpecFloat.valid_binary prec emax y = true) :
    SpecFloat.valid_binary prec emax (SFdiv prec emax m x y) = true := by
  cases x <;> cases y <;>
    simp_all [SFdiv, SpecFloat.valid_binary]
  rename_i sx mx ex sy my ey
  rcases hcore : SFdiv_core_binary prec emax (mx.toNat : Int) ex
      (my.toNat : Int) ey with ⟨mz, ez, lz⟩
  have hc := SFdiv_core_nonneg_exponent_le prec emax hprec
    (mx.toNat : Int) ex (my.toNat : Int) ey
    (Int.ofNat_lt.mpr (Pos.toNat_pos mx))
    (Int.ofNat_lt.mpr (Pos.toNat_pos my))
  rw [hcore] at hc
  exact binary_round_aux_valid_binary_of_nonneg prec emax hprec hmax m
    (Bool.xor sx sy) mz ez lz hc.1 hc.2

/-- Coq stdlib `SpecFloat.SFsqrt_core_binary` (= Flocq
    `BinarySingleNaN.Fsqrt_core_binary`): scale to an even exponent giving at
    least `prec` result digits, take the integer square root, and derive the
    location from the remainder (`r ≤ q` decides below/above the midpoint,
    since `(q + 1/2)² = q² + q + 1/4`).
    Deviations: `Z.shiftl` as above; `Z.sqrtrem m'` is `(Nat.sqrt, m' - q²)`
    (`m' ≥ 0` here); `Z.div2` is `/ 2` (floored, `ediv`). -/
def SFsqrt_core_binary (prec emax : Nat) (m e : Int) : Int × Int × Location :=
  let d := Zdigits2 m
  let e' := min (fexp prec emax ((d + e + 1) / 2)) (e / 2)
  let s := e - 2 * e'
  let m' := if 0 < s then m * 2 ^ s.toNat else if s == 0 then m else 0
  let q : Int := (m'.toNat.sqrt : Int)
  let r := m' - q * q
  let l : Location :=
    if r == 0 then .loc_Exact else .loc_Inexact (if r ≤ q then .lt else .gt)
  (q, e', l)

private theorem nat_le_sqrt_of_sq_le (a n : Nat) (h : a * a ≤ n) :
    a ≤ n.sqrt := by
  by_cases ha : a ≤ n.sqrt
  · exact ha
  · have hs : n.sqrt + 1 ≤ a := by omega
    have hm := Nat.mul_le_mul hs hs
    have hn : n < (n.sqrt + 1) * (n.sqrt + 1) := by
      simpa only [Nat.succ_eq_add_one] using Nat.lt_succ_sqrt n
    have hbad : n < a * a := Nat.lt_of_lt_of_le hn hm
    exact (Nat.not_lt_of_ge h hbad).elim

/-- The square-root core returns a nonnegative mantissa at or below its
    canonical exponent.  If its chosen exponent is above `emin`, the scaled
    radicand forces the integer square root to contain at least `prec` bits. -/
theorem SFsqrt_core_nonneg_exponent_le (prec emax : Nat) (hprec : 0 < prec)
    (m e : Int) (hm : 0 < m) :
    let core := SFsqrt_core_binary prec emax m e
    0 ≤ core.1 ∧
      core.2.1 ≤ fexp prec emax (Zdigits2 core.1 + core.2.1) := by
  let d := Zdigits2 m
  let k := (d + e + 1) / 2
  let e' := min (fexp prec emax k) (e / 2)
  let s := e - 2 * e'
  let m' := if 0 < s then m * 2 ^ s.toNat else if s == 0 then m else 0
  let q : Int := (m'.toNat.sqrt : Int)
  change 0 ≤ q ∧ e' ≤ fexp prec emax (Zdigits2 q + e')
  have heLeft : e' ≤ fexp prec emax k := by
    dsimp [e']
    exact Int.min_le_left _ _
  have heRight : e' ≤ e / 2 := by
    dsimp [e']
    exact Int.min_le_right _ _
  have hs : 0 ≤ s := by
    dsimp [s]
    omega
  have hsCast : (s.toNat : Int) = s := Int.toNat_of_nonneg hs
  have hm' : m' = m * 2 ^ s.toNat := by
    dsimp [m']
    by_cases hp : 0 < s
    · rw [if_pos hp]
    · have hz : s = 0 := by omega
      simp [hz]
  have hm'nonneg : 0 ≤ m' := by
    rw [hm']
    exact Int.mul_nonneg (Int.le_of_lt hm) (Int.pow_nonneg (by omega))
  have hqnonneg : 0 ≤ q := by
    dsimp [q]
    exact Int.natCast_nonneg _
  constructor
  · exact hqnonneg
  · by_cases hemin : e' ≤ emin prec emax
    · exact Int.le_trans hemin (Int.le_max_right _ _)
    · have heNormal : e' ≤ k - (prec : Int) := by
        unfold fexp at heLeft
        by_cases hk : k - (prec : Int) ≤ emin prec emax
        · rw [Int.max_eq_right hk] at heLeft
          omega
        · rwa [Int.max_eq_left (by omega)] at heLeft
      let p := Pos.ofNat2 m.toNat
      let n := p.digits2.toNat
      let ns := s.toNat
      have hd : d = (n : Int) := by
        dsimp [d, n, p]
        exact Zdigits2_eq_of_pos m hm
      have hn : 0 < n := Pos.toNat_pos p.digits2
      have hkUpper : 2 * k ≤ d + e + 1 := by
        dsimp [k]
        omega
      have hscale : 2 * (prec : Int) - 2 ≤ (n : Int) - 1 + s := by
        rw [hd] at hkUpper
        omega
      have hindex : 2 * (prec - 1) ≤ n - 1 + ns := by
        apply Int.ofNat_le.mp
        rw [Int.natCast_mul, Int.natCast_sub (by omega : 1 ≤ prec),
          Int.natCast_add, Int.natCast_sub (by omega : 1 ≤ n)]
        change 2 * ((prec : Int) - 1) ≤ (n : Int) - 1 + (ns : Int)
        have hns : (ns : Int) = s := hsCast
        omega
      have hlower : (2 : Int) ^ (n - 1) ≤ m := by
        have hb := pow_Zdigits2_bounds m hm
        change (2 : Int) ^ (n - 1) ≤ m ∧ m < (2 : Int) ^ n at hb
        exact hb.1
      have hpowNat := Nat.pow_le_pow_right (n := 2) (by decide) hindex
      have hpow : (2 : Int) ^ (2 * (prec - 1)) ≤
          (2 : Int) ^ (n - 1 + ns) := by
        calc
          (2 : Int) ^ (2 * (prec - 1)) =
              ((2 ^ (2 * (prec - 1)) : Nat) : Int) := by
                simp [Int.natCast_pow]
          _ ≤ ((2 ^ (n - 1 + ns) : Nat) : Int) := Int.ofNat_le.mpr hpowNat
          _ = (2 : Int) ^ (n - 1 + ns) := Int.natCast_pow 2 _
      have hsquare : (2 : Int) ^ (prec - 1) * (2 : Int) ^ (prec - 1) ≤ m' := by
        calc
          (2 : Int) ^ (prec - 1) * (2 : Int) ^ (prec - 1) =
              (2 : Int) ^ ((prec - 1) + (prec - 1)) := by rw [Int.pow_add]
          _ = (2 : Int) ^ (2 * (prec - 1)) := by
            congr 1
            omega
          _ ≤ (2 : Int) ^ (n - 1 + ns) := hpow
          _ = (2 : Int) ^ (n - 1) * 2 ^ ns := by rw [Int.pow_add]
          _ ≤ m * 2 ^ ns :=
            Int.mul_le_mul_of_nonneg_right hlower (Int.pow_nonneg (by omega))
          _ = m' := by rw [hm']
      have hsquareNat : 2 ^ (prec - 1) * 2 ^ (prec - 1) ≤ m'.toNat := by
        apply Int.ofNat_le.mp
        rw [Int.toNat_of_nonneg hm'nonneg]
        exact hsquare
      have hsqrt := nat_le_sqrt_of_sq_le (2 ^ (prec - 1)) m'.toNat hsquareNat
      have hqLower : (2 : Int) ^ (prec - 1) ≤ q := by
        calc
          (2 : Int) ^ (prec - 1) = ((2 ^ (prec - 1) : Nat) : Int) := by
            simp [Int.natCast_pow]
          _ ≤ (m'.toNat.sqrt : Int) := Int.ofNat_le.mpr hsqrt
          _ = q := rfl
      have hqpos : 0 < q := Int.lt_of_lt_of_le (Int.pow_pos (by omega)) hqLower
      have hqDigits : (prec : Int) ≤ Zdigits2 q := by
        rw [Zdigits2_eq_of_pos q hqpos]
        let pq := Pos.ofNat2 q.toNat
        let nq := pq.digits2.toNat
        change (prec : Int) ≤ (nq : Int)
        by_cases hdq : prec ≤ nq
        · exact Int.ofNat_le.mpr hdq
        · have hnq : nq ≤ prec - 1 := by omega
          have hpNat := Nat.pow_le_pow_right (n := 2) (by decide) hnq
          have hp : (2 : Int) ^ nq ≤ (2 : Int) ^ (prec - 1) := by
            calc
              (2 : Int) ^ nq = ((2 ^ nq : Nat) : Int) := by
                simp [Int.natCast_pow]
              _ ≤ ((2 ^ (prec - 1) : Nat) : Int) := Int.ofNat_le.mpr hpNat
              _ = (2 : Int) ^ (prec - 1) := Int.natCast_pow 2 _
          have hupper := (pow_Zdigits2_bounds q hqpos).2
          change q < (2 : Int) ^ nq at hupper
          omega
      unfold fexp
      exact Int.le_trans (by omega) (Int.le_max_left _ _)

/-- Flocq `BinarySingleNaN.Bsqrt` on `SpecFloat` (stdlib `SFsqrt` at `mode_NE`). -/
def SFsqrt (prec emax : Nat) (m : Mode) (x : SpecFloat) : SpecFloat :=
  match x with
  | .S754_nan => .S754_nan
  | .S754_infinity false => x
  | .S754_infinity true => .S754_nan
  | .S754_finite true _ _ => .S754_nan
  | .S754_zero _ => x
  | .S754_finite false mx ex =>
    let (mz, ez, lz) := SFsqrt_core_binary prec emax (mx.toNat : Int) ex
    binary_round_aux prec emax m false mz ez lz

/-- A valid payload-free operand gives a valid square-root result. -/
theorem SFsqrt_valid_binary (prec emax : Nat)
    (hprec : 0 < prec) (hmax : prec < emax) (m : Mode) (x : SpecFloat)
    (hx : SpecFloat.valid_binary prec emax x = true) :
    SpecFloat.valid_binary prec emax (SFsqrt prec emax m x) = true := by
  cases x with
  | S754_nan => rfl
  | S754_infinity sx => cases sx <;> rfl
  | S754_zero sx => rfl
  | S754_finite sx mx ex =>
      cases sx
      · rcases hcore : SFsqrt_core_binary prec emax (mx.toNat : Int) ex with
          ⟨mz, ez, lz⟩
        have hc := SFsqrt_core_nonneg_exponent_le prec emax hprec
          (mx.toNat : Int) ex (Int.ofNat_lt.mpr (Pos.toNat_pos mx))
        rw [hcore] at hc
        simp only [SFsqrt, hcore]
        exact binary_round_aux_valid_binary_of_nonneg prec emax hprec hmax m
          false mz ez lz hc.1 hc.2
      · rfl

/-! ### Fused multiply-add — Flocq `BinarySingleNaN.Bfma` on `SpecFloat`.
    Uses the exact float arithmetic of `Calc/Operations.v`; a Flocq
    `Float radix2` (an unbounded mantissa/exponent pair) is a Lean `Int × Int`. -/

/-- Coq `Calc/Operations.v` `Fmult` (radix 2). -/
def Fmult (f1 f2 : Int × Int) : Int × Int := (f1.1 * f2.1, f1.2 + f2.2)

/-- Coq `Calc/Operations.v` `Falign` (radix 2): bring two exact floats to the
    common (smaller) exponent.  `Zpower beta (e2-e1)` is `2 ^ …` here. -/
def Falign (f1 f2 : Int × Int) : Int × Int × Int :=
  let (m1, e1) := f1
  let (m2, e2) := f2
  if e1 ≤ e2 then (m1, m2 * 2 ^ (e2 - e1).toNat, e1)
  else (m1 * 2 ^ (e1 - e2).toNat, m2, e2)

/-- Coq `Calc/Operations.v` `Fplus` (radix 2): exact sum. -/
def Fplus (f1 f2 : Int × Int) : Int × Int :=
  let (m1, m2, e) := Falign f1 f2
  (m1 + m2, e)

/-- Flocq `BinarySingleNaN.Bfma_szero`: sign of an exactly-zero `fma` result. -/
def SFfma_szero (m : Mode) (x y z : SpecFloat) : Bool :=
  let s_xy := Bool.xor x.sign y.sign  -- sign of the product x*y
  if s_xy == z.sign then s_xy else m == .mode_DN

/-- Flocq `BinarySingleNaN.Bfma` on `SpecFloat`: exact product and sum, then a
    single rounding via `binary_normalize`. -/
def SFfma (prec emax : Nat) (m : Mode) (x y z : SpecFloat) : SpecFloat :=
  match x, y with
  | .S754_nan, _ | _, .S754_nan
  | .S754_infinity _, .S754_zero _
  | .S754_zero _, .S754_infinity _ =>
    -- multiplication produces NaN
    .S754_nan
  | .S754_infinity sx, .S754_infinity sy
  | .S754_infinity sx, .S754_finite sy _ _
  | .S754_finite sx _ _, .S754_infinity sy =>
    let s := Bool.xor sx sy
    -- multiplication produces an infinity with sign s
    match z with
    | .S754_nan => .S754_nan
    | .S754_infinity sz => if s == sz then z else .S754_nan
    | _ => .S754_infinity s
  | .S754_finite _ _ _, .S754_zero _
  | .S754_zero _, .S754_finite _ _ _
  | .S754_zero _, .S754_zero _ =>
    -- multiplication produces zero
    match z with
    | .S754_nan => .S754_nan
    | .S754_zero _ => .S754_zero (SFfma_szero m x y z)
    | _ => z
  | .S754_finite sx mx ex, .S754_finite sy my ey =>
    -- multiplication produces a finite, nonzero value
    match z with
    | .S754_nan => .S754_nan
    | .S754_infinity _ => z
    | .S754_zero _ =>
      let X := (cond_Zopp sx (mx.toNat : Int), ex)
      let Y := (cond_Zopp sy (my.toNat : Int), ey)
      let (mr, er) := Fmult X Y
      binary_normalize prec emax m mr er (SFfma_szero m x y z)
    | .S754_finite sz mz ez =>
      let X := (cond_Zopp sx (mx.toNat : Int), ex)
      let Y := (cond_Zopp sy (my.toNat : Int), ey)
      let Z := (cond_Zopp sz (mz.toNat : Int), ez)
      let (mr, er) := Fplus (Fmult X Y) Z
      binary_normalize prec emax m mr er (SFfma_szero m x y z)

private theorem valid_binary_ite_infinity_nan (prec emax : Nat)
    (p : Prop) [Decidable p] (s : Bool) :
    SpecFloat.valid_binary prec emax
      (if p then .S754_infinity s else .S754_nan) = true := by
  by_cases h : p <;> simp [h, SpecFloat.valid_binary]

/-- Valid payload-free operands give a valid fused multiply-add result.  The
    two finite arithmetic branches compute exactly and then use the already
    proved normalizer validity theorem; every other branch is structural. -/
theorem SFfma_valid_binary (prec emax : Nat)
    (hprec : 0 < prec) (hmax : prec < emax) (m : Mode)
    (x y z : SpecFloat)
    (hx : SpecFloat.valid_binary prec emax x = true)
    (hy : SpecFloat.valid_binary prec emax y = true)
    (hz : SpecFloat.valid_binary prec emax z = true) :
    SpecFloat.valid_binary prec emax (SFfma prec emax m x y z) = true := by
  cases x <;> cases y <;> cases z <;>
    simp_all [SFfma, SpecFloat.valid_binary]
  all_goals try exact valid_binary_ite_infinity_nan prec emax _ _
  all_goals
    apply binary_normalize_valid_binary prec emax hprec hmax

/-! ### Cheap structural lemmas: NaN operands give NaN results (special cases of
    the Coq `is_nan_*`/`*_correct` family; everything here is by computation). -/

theorem SFadd_nan_l (prec emax m y) : SFadd prec emax m .S754_nan y = .S754_nan := by
  cases y <;> rfl
theorem SFadd_nan_r (prec emax m x) : SFadd prec emax m x .S754_nan = .S754_nan := by
  cases x <;> rfl
theorem SFsub_nan_l (prec emax m y) : SFsub prec emax m .S754_nan y = .S754_nan := by
  cases y <;> rfl
theorem SFsub_nan_r (prec emax m x) : SFsub prec emax m x .S754_nan = .S754_nan := by
  cases x <;> rfl
theorem SFmul_nan_l (prec emax m y) : SFmul prec emax m .S754_nan y = .S754_nan := by
  cases y <;> rfl
theorem SFmul_nan_r (prec emax m x) : SFmul prec emax m x .S754_nan = .S754_nan := by
  cases x <;> rfl
theorem SFdiv_nan_l (prec emax m y) : SFdiv prec emax m .S754_nan y = .S754_nan := by
  cases y <;> rfl
theorem SFdiv_nan_r (prec emax m x) : SFdiv prec emax m x .S754_nan = .S754_nan := by
  cases x <;> rfl
theorem SFsqrt_nan (prec emax m) : SFsqrt prec emax m .S754_nan = .S754_nan := rfl

/-- Flocq `BinarySingleNaN.Bfma` propagates a NaN in its left product operand.
    This is the structural NaN clause and does not use real-valued correctness. -/
theorem SFfma_nan_l (prec emax m y z) :
    SFfma prec emax m .S754_nan y z = .S754_nan := by
  rfl

/-- Flocq `BinarySingleNaN.Bfma` propagates a NaN in its right product operand. -/
theorem SFfma_nan_r (prec emax m x z) :
    SFfma prec emax m x .S754_nan z = .S754_nan := by
  cases x <;> rfl

/-- Flocq `BinarySingleNaN.Bfma` propagates a NaN in its addend. -/
theorem SFfma_nan_s (prec emax m x y) :
    SFfma prec emax m x y .S754_nan = .S754_nan := by
  cases x <;> cases y <;> rfl

/-! ## Back to payload-carrying floats — Flocq `IEEE754/Binary.v`

    Flocq keeps NaN payloads out of the arithmetic core: `Binary.Bplus plus_nan m x y`
    is `BSN2B (plus_nan x y) (BinarySingleNaN.Bplus m (B2BSN x) (B2BSN y))` — run the
    payload-free computation, then materialize any NaN via the architecture's
    NaN-handler.  We do exactly that with `SpecFloat` in the role of the
    (proof-erased) `BinarySingleNaN.binary_float`. -/

namespace BinaryFloat

variable {prec emax : Nat}

/-- Flocq `Binary.B2BSN` (composed with `BinarySingleNaN.B2SF`): forget proofs
    and NaN payloads. -/
def B2SF : BinaryFloat prec emax → SpecFloat
  | .B754_zero s => .S754_zero s
  | .B754_infinity s => .S754_infinity s
  | .B754_nan _ _ _ => .S754_nan
  | .B754_finite s m e _ => .S754_finite s m e

/-- Forgetting a payload float preserves its constructor-carried validity.
    This is the kernel-local counterpart of Flocq
    `BinarySingleNaN.valid_binary_B2SF`. -/
theorem valid_binary_B2SF_round (x : BinaryFloat prec emax) :
    SpecFloat.valid_binary prec emax x.B2SF = true := by
  cases x with
  | B754_zero s => rfl
  | B754_infinity s => rfl
  | B754_nan s pl hp => rfl
  | B754_finite s m e hb => exact hb

/-- Flocq `BinarySingleNaN.SF2B`: re-attach the finite well-formedness proof
    supplied by the caller and materialize `S754_nan` through the handler.
    Unlike the legacy total `SF2B` below, this construction performs no
    executable validity check and has no invalid-finite fallback. -/
def SF2B_valid (nan : { x : BinaryFloat prec emax // x.is_nan = true }) :
    (x : SpecFloat) → SpecFloat.valid_binary prec emax x = true →
      BinaryFloat prec emax
  | .S754_zero s, _ => .B754_zero s
  | .S754_infinity s, _ => .B754_infinity s
  | .S754_nan, _ => build_nan nan
  | .S754_finite s m e, h => .B754_finite s m e h

/-- Proof-carrying materialization when NaN has separately been ruled out.
    The impossible `S754_nan` branch is eliminated by the supplied proof, so
    no NaN handler or fallback value is needed. -/
def SF2B_valid_non_nan :
    (x : SpecFloat) → SpecFloat.valid_binary prec emax x = true →
      x.is_nan = false → BinaryFloat prec emax
  | .S754_zero s, _, _ => .B754_zero s
  | .S754_infinity s, _, _ => .B754_infinity s
  | .S754_nan, _, h => Bool.noConfusion h
  | .S754_finite s m e, h, _ => .B754_finite s m e h

/-- The proof-carrying non-NaN materializer forgets back to its exact
    `SpecFloat` input. -/
theorem B2SF_SF2B_valid_non_nan (x : SpecFloat)
    (hv : SpecFloat.valid_binary prec emax x = true) (hn : x.is_nan = false) :
    (SF2B_valid_non_nan x hv hn).B2SF = x := by
  cases x with
  | S754_zero s => rfl
  | S754_infinity s => rfl
  | S754_nan => simp [SpecFloat.is_nan] at hn
  | S754_finite s m e => rfl

private def materialize_zero_fallback : SpecFloat → BinaryFloat prec emax
  | .S754_zero s => .B754_zero s
  | .S754_infinity s => .B754_infinity s
  | .S754_nan => .B754_zero false
  | .S754_finite s m e =>
    if h : bounded prec emax m e = true then .B754_finite s m e h
    else .B754_zero false

/-- The zero-fallback materialization used by the legacy normalizer agrees
    with the proof-carrying materializer whenever validity and non-NaN are
    available. -/
theorem materialize_eq_SF2B_valid_non_nan (x : SpecFloat)
    (hv : SpecFloat.valid_binary prec emax x = true) (hn : x.is_nan = false) :
    materialize_zero_fallback x = SF2B_valid_non_nan x hv hn := by
  cases x with
  | S754_zero s => rfl
  | S754_infinity s => rfl
  | S754_nan => simp [SpecFloat.is_nan] at hn
  | S754_finite s m e =>
      have hb : bounded prec emax m e = true := hv
      change (if h : bounded prec emax m e = true then B754_finite s m e h
        else B754_zero false) = B754_finite s m e _
      rw [dif_pos hb]

/-- Total proof-erased counterpart of Flocq `Binary.BSN2B` composed with
    `BinarySingleNaN.SF2B'`: re-attach proofs when the raw `SpecFloat` is
    valid, and map an invalid finite input to the supplied NaN.  The check is
    semantically necessary for this unconstrained signature; verified callers
    can use `SF2B_valid` to erase it. -/
def SF2B (nan : { x : BinaryFloat prec emax // x.is_nan = true }) :
    SpecFloat → BinaryFloat prec emax
  | .S754_zero s => .B754_zero s
  | .S754_infinity s => .B754_infinity s
  | .S754_nan => build_nan nan
  | .S754_finite s m e =>
    if h : bounded prec emax m e = true then .B754_finite s m e h
    else build_nan nan

/-- On a valid `SpecFloat`, the legacy total materializer agrees with the
    proof-carrying one; in particular its executable finite check succeeds. -/
theorem SF2B_eq_SF2B_valid
    (nan : { x : BinaryFloat prec emax // x.is_nan = true })
    (x : SpecFloat) (h : SpecFloat.valid_binary prec emax x = true) :
    SF2B nan x = SF2B_valid nan x h := by
  cases x with
  | S754_zero s => rfl
  | S754_infinity s => rfl
  | S754_nan => rfl
  | S754_finite s m e =>
      simp only [SpecFloat.valid_binary] at h
      simp only [SF2B, SF2B_valid, h, dite_true]

/-- A zero `SpecFloat` is materialized as a non-NaN zero. -/
theorem SF2B_zero_not_nan
    (nan : { x : BinaryFloat prec emax // x.is_nan = true }) (s : Bool) :
    (SF2B nan (.S754_zero s)).is_nan = false := by
  rfl

/-- An infinity `SpecFloat` is materialized as a non-NaN infinity. -/
theorem SF2B_infinity_not_nan
    (nan : { x : BinaryFloat prec emax // x.is_nan = true }) (s : Bool) :
    (SF2B nan (.S754_infinity s)).is_nan = false := by
  rfl

/-- A bounded finite `SpecFloat` is materialized as a non-NaN finite float. -/
theorem SF2B_finite_not_nan
    (nan : { x : BinaryFloat prec emax // x.is_nan = true })
    (s : Bool) (m : Pos) (e : Int)
    (h : bounded prec emax m e = true) :
    (SF2B nan (.S754_finite s m e)).is_nan = false := by
  simp [SF2B, h, BinaryFloat.is_nan]

/-- A bounded finite `SpecFloat` remains finite after payload materialization. -/
theorem SF2B_finite_is_finite
    (nan : { x : BinaryFloat prec emax // x.is_nan = true })
    (s : Bool) (m : Pos) (e : Int)
    (h : bounded prec emax m e = true) :
    (SF2B nan (.S754_finite s m e)).is_finite = true := by
  simp [SF2B, h, BinaryFloat.is_finite]

/-- Materializing a canonical `binary_fit_aux` result cannot take the
    proof-erased finite fallback in `SF2B`.  The only potentially ambiguous
    constructor is the finite one; `binary_fit_aux_valid_binary` proves its
    `bounded` check, while `binary_fit_aux_not_nan` rules out the NaN case. -/
theorem SF2B_binary_fit_aux_not_nan
    (nan : { x : BinaryFloat prec emax // x.is_nan = true })
    (hprec : 0 < prec) (hmax : prec < emax) (m : Mode) (sx : Bool)
    (mx : Pos) (ex : Int)
    (hcanon : canonical_mantissa prec emax mx ex = true) :
    (SF2B nan (binary_fit_aux prec emax m sx mx ex)).is_nan = false := by
  have hv := binary_fit_aux_valid_binary prec emax hprec hmax m sx mx ex hcanon
  have hn := binary_fit_aux_not_nan prec emax m sx mx ex
  cases hfit : binary_fit_aux prec emax m sx mx ex with
  | S754_zero s => rfl
  | S754_infinity s => rfl
  | S754_nan =>
      simp [hfit, SpecFloat.is_nan] at hn
  | S754_finite s mm ee =>
      have hv' : bounded prec emax mm ee = true := by
        simpa [hfit, SpecFloat.valid_binary] using hv
      simp [SF2B, hv', BinaryFloat.is_nan]

/-- `B2SF` and `SF2B` round-trip on non-NaN values (special case of Coq
    `BinarySingleNaN.SF2B_B2SF` through the `B2BSN`/`BSN2B` embedding). -/
theorem SF2B_B2SF (nan) (x : BinaryFloat prec emax) (h : x.is_nan = false) :
    SF2B nan x.B2SF = x := by
  cases x with
  | B754_nan _ _ _ => simp [is_nan] at h
  | B754_zero s => rfl
  | B754_infinity s => rfl
  | B754_finite s m e hb => simp only [B2SF, SF2B, hb, dite_true]

/-- Flocq `Binary.Bplus`. -/
def Bplus (plus_nan : BinaryFloat prec emax → BinaryFloat prec emax →
      { x : BinaryFloat prec emax // x.is_nan = true })
    (m : Mode) (x y : BinaryFloat prec emax) : BinaryFloat prec emax :=
  SF2B (plus_nan x y) (SFadd prec emax m x.B2SF y.B2SF)

/-- Proof-carrying `Bplus` under Flocq's format hypotheses. -/
def Bplus_proved (hprec : 0 < prec) (hmax : prec < emax)
    (plus_nan : BinaryFloat prec emax → BinaryFloat prec emax →
      { x : BinaryFloat prec emax // x.is_nan = true })
    (m : Mode) (x y : BinaryFloat prec emax) : BinaryFloat prec emax :=
  SF2B_valid (plus_nan x y) (SFadd prec emax m x.B2SF y.B2SF)
    (SFadd_valid_binary prec emax hprec hmax m x.B2SF y.B2SF
      (valid_binary_B2SF_round x) (valid_binary_B2SF_round y))

/-- The total and proof-carrying additions agree on well-formed formats. -/
theorem Bplus_eq_proved (hprec : 0 < prec) (hmax : prec < emax)
    (plus_nan : BinaryFloat prec emax → BinaryFloat prec emax →
      { x : BinaryFloat prec emax // x.is_nan = true })
    (m : Mode) (x y : BinaryFloat prec emax) :
    Bplus plus_nan m x y = Bplus_proved hprec hmax plus_nan m x y := by
  unfold Bplus Bplus_proved
  exact SF2B_eq_SF2B_valid _ _ _

/-- Flocq `Binary.Bminus`. -/
def Bminus (minus_nan : BinaryFloat prec emax → BinaryFloat prec emax →
      { x : BinaryFloat prec emax // x.is_nan = true })
    (m : Mode) (x y : BinaryFloat prec emax) : BinaryFloat prec emax :=
  SF2B (minus_nan x y) (SFsub prec emax m x.B2SF y.B2SF)

/-- Proof-carrying `Bminus` under Flocq's format hypotheses. -/
def Bminus_proved (hprec : 0 < prec) (hmax : prec < emax)
    (minus_nan : BinaryFloat prec emax → BinaryFloat prec emax →
      { x : BinaryFloat prec emax // x.is_nan = true })
    (m : Mode) (x y : BinaryFloat prec emax) : BinaryFloat prec emax :=
  SF2B_valid (minus_nan x y) (SFsub prec emax m x.B2SF y.B2SF)
    (SFsub_valid_binary prec emax hprec hmax m x.B2SF y.B2SF
      (valid_binary_B2SF_round x) (valid_binary_B2SF_round y))

/-- The total and proof-carrying subtractions agree on well-formed formats. -/
theorem Bminus_eq_proved (hprec : 0 < prec) (hmax : prec < emax)
    (minus_nan : BinaryFloat prec emax → BinaryFloat prec emax →
      { x : BinaryFloat prec emax // x.is_nan = true })
    (m : Mode) (x y : BinaryFloat prec emax) :
    Bminus minus_nan m x y = Bminus_proved hprec hmax minus_nan m x y := by
  unfold Bminus Bminus_proved
  exact SF2B_eq_SF2B_valid _ _ _

/-- Flocq `Binary.Bmult`. -/
def Bmult (mult_nan : BinaryFloat prec emax → BinaryFloat prec emax →
      { x : BinaryFloat prec emax // x.is_nan = true })
    (m : Mode) (x y : BinaryFloat prec emax) : BinaryFloat prec emax :=
  SF2B (mult_nan x y) (SFmul prec emax m x.B2SF y.B2SF)

/-- Proof-carrying `Bmult` under Flocq's format hypotheses. -/
def Bmult_proved (hprec : 0 < prec) (hmax : prec < emax)
    (mult_nan : BinaryFloat prec emax → BinaryFloat prec emax →
      { x : BinaryFloat prec emax // x.is_nan = true })
    (m : Mode) (x y : BinaryFloat prec emax) : BinaryFloat prec emax :=
  SF2B_valid (mult_nan x y) (SFmul prec emax m x.B2SF y.B2SF)
    (SFmul_valid_binary prec emax hprec hmax m x.B2SF y.B2SF
      (valid_binary_B2SF_round x) (valid_binary_B2SF_round y))

/-- The total and proof-carrying multiplications agree on well-formed formats. -/
theorem Bmult_eq_proved (hprec : 0 < prec) (hmax : prec < emax)
    (mult_nan : BinaryFloat prec emax → BinaryFloat prec emax →
      { x : BinaryFloat prec emax // x.is_nan = true })
    (m : Mode) (x y : BinaryFloat prec emax) :
    Bmult mult_nan m x y = Bmult_proved hprec hmax mult_nan m x y := by
  unfold Bmult Bmult_proved
  exact SF2B_eq_SF2B_valid _ _ _

/-- Flocq `Binary.Bdiv`. -/
def Bdiv (div_nan : BinaryFloat prec emax → BinaryFloat prec emax →
      { x : BinaryFloat prec emax // x.is_nan = true })
    (m : Mode) (x y : BinaryFloat prec emax) : BinaryFloat prec emax :=
  SF2B (div_nan x y) (SFdiv prec emax m x.B2SF y.B2SF)

/-- Proof-carrying `Bdiv` under Flocq's format hypotheses. -/
def Bdiv_proved (hprec : 0 < prec) (hmax : prec < emax)
    (div_nan : BinaryFloat prec emax → BinaryFloat prec emax →
      { x : BinaryFloat prec emax // x.is_nan = true })
    (m : Mode) (x y : BinaryFloat prec emax) : BinaryFloat prec emax :=
  SF2B_valid (div_nan x y) (SFdiv prec emax m x.B2SF y.B2SF)
    (SFdiv_valid_binary prec emax hprec hmax m x.B2SF y.B2SF
      (valid_binary_B2SF_round x) (valid_binary_B2SF_round y))

/-- The total and proof-carrying divisions agree on well-formed formats. -/
theorem Bdiv_eq_proved (hprec : 0 < prec) (hmax : prec < emax)
    (div_nan : BinaryFloat prec emax → BinaryFloat prec emax →
      { x : BinaryFloat prec emax // x.is_nan = true })
    (m : Mode) (x y : BinaryFloat prec emax) :
    Bdiv div_nan m x y = Bdiv_proved hprec hmax div_nan m x y := by
  unfold Bdiv Bdiv_proved
  exact SF2B_eq_SF2B_valid _ _ _

/-- Flocq `Binary.Bsqrt`. -/
def Bsqrt (sqrt_nan : BinaryFloat prec emax →
      { x : BinaryFloat prec emax // x.is_nan = true })
    (m : Mode) (x : BinaryFloat prec emax) : BinaryFloat prec emax :=
  SF2B (sqrt_nan x) (SFsqrt prec emax m x.B2SF)

/-- Proof-carrying `Bsqrt` under Flocq's format hypotheses. -/
def Bsqrt_proved (hprec : 0 < prec) (hmax : prec < emax)
    (sqrt_nan : BinaryFloat prec emax →
      { x : BinaryFloat prec emax // x.is_nan = true })
    (m : Mode) (x : BinaryFloat prec emax) : BinaryFloat prec emax :=
  SF2B_valid (sqrt_nan x) (SFsqrt prec emax m x.B2SF)
    (SFsqrt_valid_binary prec emax hprec hmax m x.B2SF
      (valid_binary_B2SF_round x))

/-- The total and proof-carrying square roots agree on well-formed formats. -/
theorem Bsqrt_eq_proved (hprec : 0 < prec) (hmax : prec < emax)
    (sqrt_nan : BinaryFloat prec emax →
      { x : BinaryFloat prec emax // x.is_nan = true })
    (m : Mode) (x : BinaryFloat prec emax) :
    Bsqrt sqrt_nan m x = Bsqrt_proved hprec hmax sqrt_nan m x := by
  unfold Bsqrt Bsqrt_proved
  exact SF2B_eq_SF2B_valid _ _ _

/-- Flocq `Binary.Bfma`. -/
def Bfma (fma_nan : BinaryFloat prec emax → BinaryFloat prec emax →
      BinaryFloat prec emax → { x : BinaryFloat prec emax // x.is_nan = true })
    (m : Mode) (x y z : BinaryFloat prec emax) : BinaryFloat prec emax :=
  SF2B (fma_nan x y z) (SFfma prec emax m x.B2SF y.B2SF z.B2SF)

/-- Proof-carrying `Bfma` under Flocq's format hypotheses. -/
def Bfma_proved (hprec : 0 < prec) (hmax : prec < emax)
    (fma_nan : BinaryFloat prec emax → BinaryFloat prec emax →
      BinaryFloat prec emax → { x : BinaryFloat prec emax // x.is_nan = true })
    (m : Mode) (x y z : BinaryFloat prec emax) : BinaryFloat prec emax :=
  SF2B_valid (fma_nan x y z) (SFfma prec emax m x.B2SF y.B2SF z.B2SF)
    (SFfma_valid_binary prec emax hprec hmax m x.B2SF y.B2SF z.B2SF
      (valid_binary_B2SF_round x) (valid_binary_B2SF_round y)
      (valid_binary_B2SF_round z))

/-- The total and proof-carrying fused multiply-adds agree on well-formed formats. -/
theorem Bfma_eq_proved (hprec : 0 < prec) (hmax : prec < emax)
    (fma_nan : BinaryFloat prec emax → BinaryFloat prec emax →
      BinaryFloat prec emax → { x : BinaryFloat prec emax // x.is_nan = true })
    (m : Mode) (x y z : BinaryFloat prec emax) :
    Bfma fma_nan m x y z = Bfma_proved hprec hmax fma_nan m x y z := by
  unfold Bfma Bfma_proved
  exact SF2B_eq_SF2B_valid _ _ _

/-- Proof-carrying Flocq `Binary.binary_normalize`.  The format hypotheses are
    Flocq's section assumptions; their proofs and the result proofs erase, so
    this contains neither a boundedness test nor a zero/NaN fallback. -/
def binary_normalize_proved (hprec : 0 < prec) (hmax : prec < emax)
    (m : Mode) (mz e : Int) (szero : Bool) : BinaryFloat prec emax :=
  let x := Flocq.binary_normalize prec emax m mz e szero
  SF2B_valid_non_nan x
    (Flocq.binary_normalize_valid_binary prec emax hprec hmax m mz e szero)
    (Flocq.binary_normalize_not_nan prec emax m mz e szero)

/-- Flocq `Binary.binary_normalize`: round an exact `m·2^e` into a
    `binary_float`.  This legacy unconstrained entry point preserves the
    original total behavior for malformed format parameters.  Under Flocq's
    format assumptions it agrees with fallback-free `binary_normalize_proved`
    by `binary_normalize_eq_proved` below. -/
def binary_normalize (m : Mode) (mz e : Int) (szero : Bool) :
    BinaryFloat prec emax :=
  match Flocq.binary_normalize prec emax m mz e szero with
  | .S754_zero s => .B754_zero s
  | .S754_infinity s => .B754_infinity s
  | .S754_nan => .B754_zero false  -- unreachable: Coq `is_nan_binary_normalize`
  | .S754_finite s mm ee =>
    if h : bounded prec emax mm ee = true then .B754_finite s mm ee h
    else .B754_zero false

/-- With Flocq's format hypotheses, both fallback branches in the legacy
    payload normalizer are unreachable and it is definitionally represented
    by the proof-carrying construction. -/
theorem binary_normalize_eq_proved (hprec : 0 < prec) (hmax : prec < emax)
    (m : Mode) (mz e : Int) (szero : Bool) :
    binary_normalize (prec := prec) (emax := emax) m mz e szero =
      binary_normalize_proved hprec hmax m mz e szero := by
  have hv := Flocq.binary_normalize_valid_binary prec emax hprec hmax m mz e szero
  have hn := Flocq.binary_normalize_not_nan prec emax m mz e szero
  unfold binary_normalize binary_normalize_proved
  change materialize_zero_fallback
      (Flocq.binary_normalize prec emax m mz e szero) =
    SF2B_valid_non_nan (Flocq.binary_normalize prec emax m mz e szero) _ _
  exact materialize_eq_SF2B_valid_non_nan _ hv hn

/-! ### The CompCert extra layer — /home/degen2/lcc/lib/IEEE754_extra.v -/

/-- CompCert IEEE754_extra `BofZ`: exact integer to float, round-to-nearest-even. -/
def BofZ (n : Int) : BinaryFloat prec emax :=
  binary_normalize .mode_NE n 0 false

/-- CompCert IEEE754_extra `ZofB`: float to integer, truncation toward zero
    (`none` on NaN/infinities).  Deviation: Coq case-splits on the constructors
    of the exponent `Z`; we test the sign (`Z.pow_pos radix2 e` is `2 ^ …`, and
    the division of the *magnitude* happens before `cond_Zopp`, so `/` = `ediv`
    on nonnegatives computes Coq's `Z.div`). -/
def ZofB : BinaryFloat prec emax → Option Int
  | .B754_finite s m e _ =>
    if e = 0 then some (cond_Zopp s (m.toNat : Int))
    else if 0 < e then some (cond_Zopp s (m.toNat : Int) * 2 ^ e.toNat)
    else some (cond_Zopp s ((m.toNat : Int) / 2 ^ (-e).toNat))
  | .B754_zero _ => some 0
  | _ => none

/-- CompCert IEEE754_extra `ZofB_range`: `ZofB` restricted to `[zmin, zmax]`. -/
def ZofB_range (f : BinaryFloat prec emax) (zmin zmax : Int) : Option Int :=
  match ZofB f with
  | none => none
  | some z => if zmin ≤ z && z ≤ zmax then some z else none

/-- CompCert IEEE754_extra `Bconv`: format conversion (e.g. binary32 ↔ binary64),
    parameterized by NaN handler and rounding mode. -/
def Bconv {prec1 emax1 prec2 emax2 : Nat}
    (conv_nan : BinaryFloat prec1 emax1 →
      { x : BinaryFloat prec2 emax2 // x.is_nan = true })
    (m : Mode) (f : BinaryFloat prec1 emax1) : BinaryFloat prec2 emax2 :=
  match f with
  | .B754_nan _ _ _ => build_nan (conv_nan f)
  | .B754_infinity s => .B754_infinity s
  | .B754_zero s => .B754_zero s
  | .B754_finite s mf e _ => binary_normalize m (cond_Zopp s (mf.toNat : Int)) e s

/-! ### Cheap lemmas on the payload-level ops -/

/-- `is_nan (SF2B nan .S754_nan) = true` — with the NaN-propagation lemmas above
    this gives "op of NaN is NaN" for every operation. -/
theorem is_nan_SF2B_nan (nan : { x : BinaryFloat prec emax // x.is_nan = true }) :
    (SF2B nan .S754_nan).is_nan = true :=
  is_nan_build_nan nan

/-- Flocq `Binary.Bplus` of a NaN left operand is NaN (special case of Coq
    `Bplus_correct`'s NaN clauses). -/
theorem is_nan_Bplus_l (plus_nan m) (x y : BinaryFloat prec emax)
    (h : x.is_nan = true) : (Bplus plus_nan m x y).is_nan = true := by
  cases x with
  | B754_nan s pl hp =>
    unfold Bplus
    rw [show (BinaryFloat.B754_nan s pl hp : BinaryFloat prec emax).B2SF = .S754_nan
        from rfl,
      SFadd_nan_l]
    exact is_nan_SF2B_nan _
  | B754_zero _ => simp [is_nan] at h
  | B754_infinity _ => simp [is_nan] at h
  | B754_finite _ _ _ _ => simp [is_nan] at h

/-- Flocq `Binary.Bplus` of a NaN right operand is NaN. -/
theorem is_nan_Bplus_r (plus_nan m) (x y : BinaryFloat prec emax)
    (h : y.is_nan = true) : (Bplus plus_nan m x y).is_nan = true := by
  cases y with
  | B754_nan s pl hp =>
    unfold Bplus
    rw [show (BinaryFloat.B754_nan s pl hp : BinaryFloat prec emax).B2SF = .S754_nan
        from rfl,
      SFadd_nan_r]
    exact is_nan_SF2B_nan _
  | B754_zero _ => simp [is_nan] at h
  | B754_infinity _ => simp [is_nan] at h
  | B754_finite _ _ _ _ => simp [is_nan] at h

/-! The corresponding payload-level clauses for subtraction, multiplication,
    and division.  These are the NaN branches of Flocq's `Bminus_correct`,
    `Bmult_correct`, and `Bdiv_correct`; no real-valued correctness theorem is
    needed because the payload-free operations already expose the structural
    NaN cases. -/

/-- Flocq `Binary.Bminus` of a NaN left operand is NaN. -/
theorem is_nan_Bminus_l (minus_nan m) (x y : BinaryFloat prec emax)
    (h : x.is_nan = true) : (Bminus minus_nan m x y).is_nan = true := by
  cases x with
  | B754_nan s pl hp =>
    unfold Bminus
    rw [show (BinaryFloat.B754_nan s pl hp : BinaryFloat prec emax).B2SF = .S754_nan
        from rfl,
      SFsub_nan_l]
    exact is_nan_SF2B_nan _
  | B754_zero _ => simp [is_nan] at h
  | B754_infinity _ => simp [is_nan] at h
  | B754_finite _ _ _ _ => simp [is_nan] at h

/-- Flocq `Binary.Bminus` of a NaN right operand is NaN. -/
theorem is_nan_Bminus_r (minus_nan m) (x y : BinaryFloat prec emax)
    (h : y.is_nan = true) : (Bminus minus_nan m x y).is_nan = true := by
  cases y with
  | B754_nan s pl hp =>
    unfold Bminus
    rw [show (BinaryFloat.B754_nan s pl hp : BinaryFloat prec emax).B2SF = .S754_nan
        from rfl,
      SFsub_nan_r]
    exact is_nan_SF2B_nan _
  | B754_zero _ => simp [is_nan] at h
  | B754_infinity _ => simp [is_nan] at h
  | B754_finite _ _ _ _ => simp [is_nan] at h

/-- Flocq `Binary.Bmult` of a NaN left operand is NaN. -/
theorem is_nan_Bmult_l (mult_nan m) (x y : BinaryFloat prec emax)
    (h : x.is_nan = true) : (Bmult mult_nan m x y).is_nan = true := by
  cases x with
  | B754_nan s pl hp =>
    unfold Bmult
    rw [show (BinaryFloat.B754_nan s pl hp : BinaryFloat prec emax).B2SF = .S754_nan
        from rfl,
      SFmul_nan_l]
    exact is_nan_SF2B_nan _
  | B754_zero _ => simp [is_nan] at h
  | B754_infinity _ => simp [is_nan] at h
  | B754_finite _ _ _ _ => simp [is_nan] at h

/-- Flocq `Binary.Bmult` of a NaN right operand is NaN. -/
theorem is_nan_Bmult_r (mult_nan m) (x y : BinaryFloat prec emax)
    (h : y.is_nan = true) : (Bmult mult_nan m x y).is_nan = true := by
  cases y with
  | B754_nan s pl hp =>
    unfold Bmult
    rw [show (BinaryFloat.B754_nan s pl hp : BinaryFloat prec emax).B2SF = .S754_nan
        from rfl,
      SFmul_nan_r]
    exact is_nan_SF2B_nan _
  | B754_zero _ => simp [is_nan] at h
  | B754_infinity _ => simp [is_nan] at h
  | B754_finite _ _ _ _ => simp [is_nan] at h

/-- Flocq `Binary.Bdiv` of a NaN left operand is NaN. -/
theorem is_nan_Bdiv_l (div_nan m) (x y : BinaryFloat prec emax)
    (h : x.is_nan = true) : (Bdiv div_nan m x y).is_nan = true := by
  cases x with
  | B754_nan s pl hp =>
    unfold Bdiv
    rw [show (BinaryFloat.B754_nan s pl hp : BinaryFloat prec emax).B2SF = .S754_nan
        from rfl,
      SFdiv_nan_l]
    exact is_nan_SF2B_nan _
  | B754_zero _ => simp [is_nan] at h
  | B754_infinity _ => simp [is_nan] at h
  | B754_finite _ _ _ _ => simp [is_nan] at h

/-- Flocq `Binary.Bdiv` of a NaN right operand is NaN. -/
theorem is_nan_Bdiv_r (div_nan m) (x y : BinaryFloat prec emax)
    (h : y.is_nan = true) : (Bdiv div_nan m x y).is_nan = true := by
  cases y with
  | B754_nan s pl hp =>
    unfold Bdiv
    rw [show (BinaryFloat.B754_nan s pl hp : BinaryFloat prec emax).B2SF = .S754_nan
        from rfl,
      SFdiv_nan_r]
    exact is_nan_SF2B_nan _
  | B754_zero _ => simp [is_nan] at h
  | B754_infinity _ => simp [is_nan] at h
  | B754_finite _ _ _ _ => simp [is_nan] at h

/-- Flocq `Binary.Bfma` of a NaN left operand is NaN. -/
theorem is_nan_Bfma_l (fma_nan m) (x y z : BinaryFloat prec emax)
    (h : x.is_nan = true) : (Bfma fma_nan m x y z).is_nan = true := by
  cases x with
  | B754_nan s pl hp =>
    unfold Bfma
    rw [show (BinaryFloat.B754_nan s pl hp : BinaryFloat prec emax).B2SF = .S754_nan
        from rfl,
      SFfma_nan_l]
    exact is_nan_SF2B_nan _
  | B754_zero _ => simp [is_nan] at h
  | B754_infinity _ => simp [is_nan] at h
  | B754_finite _ _ _ _ => simp [is_nan] at h

/-- Flocq `Binary.Bfma` of a NaN right operand is NaN. -/
theorem is_nan_Bfma_r (fma_nan m) (x y z : BinaryFloat prec emax)
    (h : y.is_nan = true) : (Bfma fma_nan m x y z).is_nan = true := by
  cases y with
  | B754_nan s pl hp =>
    unfold Bfma
    rw [show (BinaryFloat.B754_nan s pl hp : BinaryFloat prec emax).B2SF = .S754_nan
        from rfl,
      SFfma_nan_r]
    exact is_nan_SF2B_nan _
  | B754_zero _ => simp [is_nan] at h
  | B754_infinity _ => simp [is_nan] at h
  | B754_finite _ _ _ _ => simp [is_nan] at h

/-- Flocq `Binary.Bfma` of a NaN addend is NaN. -/
theorem is_nan_Bfma_s (fma_nan m) (x y z : BinaryFloat prec emax)
    (h : z.is_nan = true) : (Bfma fma_nan m x y z).is_nan = true := by
  cases z with
  | B754_nan s pl hp =>
    unfold Bfma
    rw [show (BinaryFloat.B754_nan s pl hp : BinaryFloat prec emax).B2SF = .S754_nan
        from rfl,
      SFfma_nan_s]
    exact is_nan_SF2B_nan _
  | B754_zero _ => simp [is_nan] at h
  | B754_infinity _ => simp [is_nan] at h
  | B754_finite _ _ _ _ => simp [is_nan] at h

/-- `Bsqrt` of NaN is NaN. -/
theorem is_nan_Bsqrt_nan (sqrt_nan m) (x : BinaryFloat prec emax)
    (h : x.is_nan = true) : (Bsqrt sqrt_nan m x).is_nan = true := by
  cases x with
  | B754_nan s pl hp => exact is_nan_SF2B_nan _
  | B754_zero _ => simp [is_nan] at h
  | B754_infinity _ => simp [is_nan] at h
  | B754_finite _ _ _ _ => simp [is_nan] at h

end BinaryFloat

end Flocq

end LCC
