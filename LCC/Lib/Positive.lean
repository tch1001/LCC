/-
  LCC — Lean C Compiler
  Port of CompCert's `positive` binary numbers (Coq stdlib `BinPos`),
  as used pervasively for identifiers and map keys.

  Source of truth: CompCert uses Coq's `positive`:
    Inductive positive := xH | xO (p : positive) | xI (p : positive)
  i.e. strictly positive binary numbers, least significant bit outermost.
-/

namespace LCC

/-- Strictly positive binary integers. `xH` = 1, `xO p` = 2p, `xI p` = 2p+1. -/
inductive Pos : Type where
  | xH : Pos
  | xO : Pos → Pos
  | xI : Pos → Pos
  deriving DecidableEq, Repr, Inhabited

namespace Pos

/-- Interpretation into `Nat` (for specs and sanity checks; CompCert relates
    `positive` to `Z`/`nat` similarly). -/
def toNat : Pos → Nat
  | xH => 1
  | xO p => 2 * p.toNat
  | xI p => 2 * p.toNat + 1

/-- Successor, mirroring `Pos.succ` in Coq. -/
def succ : Pos → Pos
  | xH => xO xH
  | xO p => xI p
  | xI p => xO (succ p)

/-- `Pos.of_succ_nat`-style conversion: `ofNat n` represents `n`, sending 0 to 1
    (positives cannot represent 0; CompCert never needs it to). -/
def ofNat : Nat → Pos
  | 0 => xH
  | 1 => xH
  | n + 2 => succ (ofNat (n + 1))

theorem toNat_pos (p : Pos) : 0 < p.toNat := by
  induction p with
  | xH => decide
  | xO p ih => simp only [toNat]; omega
  | xI p ih => simp only [toNat]; omega

theorem toNat_succ (p : Pos) : p.succ.toNat = p.toNat + 1 := by
  induction p with
  | xH => rfl
  | xO p _ => rfl
  | xI p ih => simp only [succ, toNat, ih]; omega

/-- `toNat` is injective — distinct positives denote distinct naturals. -/
theorem toNat_injective : ∀ p q : Pos, p.toNat = q.toNat → p = q := by
  intro p
  induction p with
  | xH =>
    intro q h
    cases q with
    | xH => rfl
    | xO q => exfalso; have := toNat_pos q; simp only [toNat] at h; omega
    | xI q => exfalso; have := toNat_pos q; simp only [toNat] at h; omega
  | xO p ih =>
    intro q h
    cases q with
    | xH => exfalso; have := toNat_pos p; simp only [toNat] at h; omega
    | xO q => exact congrArg xO (ih q (by simp only [toNat] at h; omega))
    | xI q => exfalso; simp only [toNat] at h; omega
  | xI p ih =>
    intro q h
    cases q with
    | xH => exfalso; have := toNat_pos p; simp only [toNat] at h; omega
    | xO q => exfalso; simp only [toNat] at h; omega
    | xI q => exact congrArg xI (ih q (by simp only [toNat] at h; omega))

/-- Conversion `Nat → Pos` by binary decomposition (logarithmic, unlike the
    unary `ofNat` above).  Sends `0` to `1`, exactly like `ofNat`, so the two
    are extensionally equal (`ofNat_eq_ofNat2` below) and the code generator
    can use this one everywhere.

    Kept as a separate definition (rather than making `ofNat` binary) because
    `ofNat`'s unary equations are what the proofs unfold, while `ofNat2` is by
    well-founded recursion and is therefore opaque to the kernel: `decide`/`rfl`
    cannot evaluate `ofNat2` on a literal.  See docs/progress/Positive-csimp.md. -/
def ofNat2 (n : Nat) : Pos :=
  if h : n ≤ 1 then .xH
  else if n % 2 = 0 then .xO (ofNat2 (n / 2)) else .xI (ofNat2 (n / 2))
  decreasing_by all_goals omega

/-- `ofNat2` is a right inverse of `toNat` on positive naturals
    (Coq `Z2Pos.id`, specialized to the binary decomposition used here). -/
theorem toNat_ofNat2 : ∀ n : Nat, 0 < n → (ofNat2 n).toNat = n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro hn
    unfold ofNat2
    split
    · next h =>
      have hn1 : n = 1 := by omega
      subst hn1; rfl
    · next h =>
      split
      · next heven =>
        simp only [toNat]
        rw [ih (n / 2) (by omega) (by omega)]
        omega
      · next hodd =>
        simp only [toNat]
        rw [ih (n / 2) (by omega) (by omega)]
        omega

/-- `ofNat2` is a left inverse of `toNat` (Coq `Pos2Z.id` composed with the
    positivity of `toNat`). -/
theorem ofNat2_toNat : ∀ p : Pos, ofNat2 p.toNat = p := by
  intro p
  induction p with
  | xH => unfold ofNat2; rfl
  | xO p ih =>
    have hp := toNat_pos p
    show ofNat2 (2 * p.toNat) = _
    unfold ofNat2
    rw [dif_neg (by omega), if_pos (by omega)]
    rw [show 2 * p.toNat / 2 = p.toNat by omega, ih]
  | xI p ih =>
    have hp := toNat_pos p
    show ofNat2 (2 * p.toNat + 1) = _
    unfold ofNat2
    rw [dif_neg (by omega), if_neg (by omega)]
    rw [show (2 * p.toNat + 1) / 2 = p.toNat by omega, ih]

/-- `ofNat` denotes what it is given (on positive inputs; `ofNat 0 = 1`). -/
theorem toNat_ofNat (n : Nat) : (ofNat (n + 1)).toNat = n + 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show (succ (ofNat (k + 1))).toNat = k + 1 + 1
    rw [toNat_succ, ih]

/-- The unary `ofNat` and the binary `ofNat2` are the same function.  Tagged
    `@[csimp]` so *compiled* code runs the logarithmic algorithm — the unary one
    needs ~n stack frames and blows up on e.g. decimal mantissas — while every
    proof still unfolds `ofNat`'s unary equations.  Proved by `toNat`
    injectivity (not by evaluation: `ofNat2` is well-founded recursion). -/
@[csimp]
theorem ofNat_eq_ofNat2 : @ofNat = @ofNat2 := by
  funext n
  match n with
  | 0 =>
    have h0 : ofNat2 0 = xH := by unfold ofNat2; rw [dif_pos (by omega)]
    rw [h0]; rfl
  | (k + 1) =>
    exact toNat_injective _ _ (by rw [toNat_ofNat, toNat_ofNat2 _ (by omega)])

end Pos

end LCC
