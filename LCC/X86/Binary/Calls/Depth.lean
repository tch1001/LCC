/- How much stack an execution of the expanded Asm needs, and an evaluator
   which measures it. -/
import LCC.X86.Binary.Calls.Simulation
import LCC.X86.AsmexpandProof.Behavior

namespace LCC.Binary.Calls

open Asm AsmexpandProof

/-- Reachable from the startup state of the expanded semantics. -/
def Reached (p : Asm.program) (st : Asm.State) : Prop :=
  ∃ st₀, start p = some st₀ ∧ (semantics p).Star st₀ E0 st

/-- Bytes below the return slot that suffice for the whole execution. The
    full stack of the Asm semantics always does. -/
def Enough (p : Asm.program) (depth : Nat) : Prop :=
  (depth : Int) = outer ∨ (depth : Int) ≤ outer ∧ ∀ st, Reached p st → Shallow depth st

theorem Enough.full (p : Asm.program) : Enough p 8388600 := .inl (by decide)

/-- Distance of RSP below the return slot. -/
def used : Asm.State → Nat
  | .State rs _ =>
    match rs (.IR .RSP) with
    | .Vptr _ o => (ofs (-8) - o).toNat - 8
    | _ => 0

theorem used_shallow {d : Nat} {st : Asm.State} (h : used st ≤ d) : Shallow d st := by
  cases st with
  | State rs m =>
  intro b o hr
  unfold used at h
  simp only [hr] at h
  omega

/-- All registers of a state. A register bank is a function that remembers
    every earlier update, so long executions tabulate it at each step. -/
def values (rs : regset) : Array Val :=
  #[rs .PC, rs (.IR .RAX), rs (.IR .RBX), rs (.IR .RCX), rs (.IR .RDX), rs (.IR .RSI),
    rs (.IR .RDI), rs (.IR .RBP), rs (.IR .RSP), rs (.IR .R8), rs (.IR .R9), rs (.IR .R10),
    rs (.IR .R11), rs (.IR .R12), rs (.IR .R13), rs (.IR .R14), rs (.IR .R15),
    rs (.CR .ZF), rs (.CR .CF), rs (.CR .PF), rs (.CR .SF), rs (.CR .OF), rs .RA, rs .ST0,
    rs (.FR .XMM0), rs (.FR .XMM1), rs (.FR .XMM2), rs (.FR .XMM3), rs (.FR .XMM4),
    rs (.FR .XMM5), rs (.FR .XMM6), rs (.FR .XMM7), rs (.FR .XMM8), rs (.FR .XMM9),
    rs (.FR .XMM10), rs (.FR .XMM11), rs (.FR .XMM12), rs (.FR .XMM13), rs (.FR .XMM14),
    rs (.FR .XMM15)]

def position : preg → Nat
  | .PC => 0
  | .IR r => match r with
    | .RAX => 1 | .RBX => 2 | .RCX => 3 | .RDX => 4 | .RSI => 5 | .RDI => 6 | .RBP => 7
    | .RSP => 8 | .R8 => 9 | .R9 => 10 | .R10 => 11 | .R11 => 12 | .R12 => 13 | .R13 => 14
    | .R14 => 15 | .R15 => 16
  | .CR c => match c with | .ZF => 17 | .CF => 18 | .PF => 19 | .SF => 20 | .OF => 21
  | .RA => 22
  | .ST0 => 23
  | .FR r => match r with
    | .XMM0 => 24 | .XMM1 => 25 | .XMM2 => 26 | .XMM3 => 27 | .XMM4 => 28 | .XMM5 => 29
    | .XMM6 => 30 | .XMM7 => 31 | .XMM8 => 32 | .XMM9 => 33 | .XMM10 => 34 | .XMM11 => 35
    | .XMM12 => 36 | .XMM13 => 37 | .XMM14 => 38 | .XMM15 => 39

@[noinline] def recall (vs : Array Val) (r : preg) : Val := vs.getD (position r) .Vundef

def tidy : Asm.State → Asm.State
  | .State rs m => .State (recall (values rs)) m

theorem tidy_eq (st : Asm.State) : tidy st = st := by
  cases st with
  | State rs m =>
  have : recall (values rs) = rs := by
    funext r
    cases r with
    | IR r => cases r <;> rfl
    | FR r => cases r <;> rfl
    | CR c => cases c <;> rfl
    | _ => rfl
  exact congrArg (Asm.State.State · m) this

/-- The largest distance during a complete execution. -/
def measure (ge : genv) : Nat → Asm.State → Option Nat
  | fuel, st => go fuel st 0
where
  go : Nat → Asm.State → Nat → Option Nat
  | 0, _, _ => none
  | fuel+1, st, d =>
    match tick exec ge st with
    | none => some (max d (used st))
    | some st' => go fuel (tidy st') (max d (used st))

def depthOf (p : Asm.program) (fuel : Nat) : Option Nat := do
  let st ← start p
  let d ← measure (Genv.globalenv p) fuel st
  if (d : Int) ≤ outer then some d else none

private theorem go_sound {ge : genv} {fuel st c d} (h : measure.go ge fuel st c = some d) :
    c ≤ d ∧ ∀ {t : Trace} {u}, Smallstep.Star Step ge st t u → used u ≤ d := by
  induction fuel generalizing st c with
  | zero => exact nomatch h
  | succ fuel ih =>
    rw [measure.go] at h
    split at h
    · next hn =>
      cases h
      refine ⟨Nat.le_max_left _ _,fun hs => ?_⟩
      cases hs with
      | refl => exact Nat.le_max_right _ _
      | step one => rw [one.2] at hn; exact nomatch hn
    · next st' hn =>
      obtain ⟨hd,hr⟩ := ih h
      refine ⟨Nat.le_trans (Nat.le_max_left _ _) hd,fun hs => ?_⟩
      cases hs with
      | refl => exact Nat.le_trans (Nat.le_max_right _ _) hd
      | step one rest =>
        have := one.2
        rw [hn] at this
        cases this
        rw [tidy_eq] at hr
        exact hr rest

theorem measure_sound {ge : genv} {fuel st d} (h : measure ge fuel st = some d) {t : Trace} {u}
    (hs : Smallstep.Star Step ge st t u) : used u ≤ d := (go_sound h).2 hs

theorem depthOf_sound {p : Asm.program} {fuel d} (h : depthOf p fuel = some d) : Enough p d := by
  simp only [depthOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨st,hs,d',hd,h⟩ := h
  split at h <;> try contradiction
  next hle =>
  cases h
  refine .inr ⟨hle,fun u hu => ?_⟩
  obtain ⟨st₀,hs',hstar⟩ := hu
  cases Option.some.inj (hs.symm.trans hs')
  exact used_shallow (measure_sound hd hstar)

end LCC.Binary.Calls
