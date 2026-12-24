/-
  The same check with registers in a table. In the semantics a register
  file is a function, and each step puts a new function around the old one.
  A run that evaluates it like this gets slower with every step.
-/
import LCC.X86.AsmexpandProof

namespace LCC.AsmexpandProof
open Asm

/-- The values of all registers. -/
structure Registers where
  pc : Val
  ra : Val
  st : Val
  ir : Array Val
  fr : Array Val
  cr : Array Val

def Registers.of (rs : regset) : Registers where
  pc := rs .PC
  ra := rs .RA
  st := rs .ST0
  ir := #[rs (.IR .RAX), rs (.IR .RBX), rs (.IR .RCX), rs (.IR .RDX), rs (.IR .RSI),
    rs (.IR .RDI), rs (.IR .RBP), rs (.IR .RSP), rs (.IR .R8), rs (.IR .R9), rs (.IR .R10),
    rs (.IR .R11), rs (.IR .R12), rs (.IR .R13), rs (.IR .R14), rs (.IR .R15)]
  fr := #[rs (.FR .XMM0), rs (.FR .XMM1), rs (.FR .XMM2), rs (.FR .XMM3), rs (.FR .XMM4),
    rs (.FR .XMM5), rs (.FR .XMM6), rs (.FR .XMM7), rs (.FR .XMM8), rs (.FR .XMM9),
    rs (.FR .XMM10), rs (.FR .XMM11), rs (.FR .XMM12), rs (.FR .XMM13), rs (.FR .XMM14),
    rs (.FR .XMM15)]
  cr := #[rs (.CR .ZF), rs (.CR .CF), rs (.CR .PF), rs (.CR .SF), rs (.CR .OF)]

def Registers.get (t : Registers) : regset
  | .PC => t.pc
  | .RA => t.ra
  | .ST0 => t.st
  | .IR r => t.ir.getD (match r with
    | .RAX => 0 | .RBX => 1 | .RCX => 2 | .RDX => 3 | .RSI => 4 | .RDI => 5 | .RBP => 6 | .RSP => 7
    | .R8 => 8 | .R9 => 9 | .R10 => 10 | .R11 => 11 | .R12 => 12 | .R13 => 13 | .R14 => 14
    | .R15 => 15) .Vundef
  | .FR r => t.fr.getD (match r with
    | .XMM0 => 0 | .XMM1 => 1 | .XMM2 => 2 | .XMM3 => 3 | .XMM4 => 4 | .XMM5 => 5 | .XMM6 => 6
    | .XMM7 => 7 | .XMM8 => 8 | .XMM9 => 9 | .XMM10 => 10 | .XMM11 => 11 | .XMM12 => 12
    | .XMM13 => 13 | .XMM14 => 14 | .XMM15 => 15) .Vundef
  | .CR r => t.cr.getD (match r with
    | .ZF => 0 | .CF => 1 | .PF => 2 | .SF => 3 | .OF => 4) .Vundef

theorem Registers.get_of (rs : regset) : (of rs).get = rs := by
  funext r
  cases r with
  | IR r => cases r <;> rfl
  | FR r => cases r <;> rfl
  | CR r => cases r <;> rfl
  | _ => rfl

/-- The table is part of the state. A function `regset → regset` would be
    compiled so that each access computes it again. -/
def freezeState : Asm.State → Asm.State
  | .State rs m => let t := Registers.of rs; .State t.get m

theorem freezeState_eq (s : Asm.State) : freezeState s = s := by
  cases s; exact congrArg (Asm.State.State · _) (Registers.get_of _)

/-- `run` with a table after each step. -/
def fastRun (next : Asm.State → Option Asm.State) (finish : Asm.State → Option Int32) :
    Nat → Asm.State → Option Int32
  | 0, s => finish s
  | n + 1, s =>
    match finish s with
    | some r => some r
    | none =>
      match next s with
      | some s' => fastRun next finish n (freezeState s')
      | none => none

theorem fastRun_eq (next : Asm.State → Option Asm.State) (finish : Asm.State → Option Int32) :
    ∀ n s, fastRun next finish n s = run next finish n s
  | 0, _ => rfl
  | n+1, s => by
    simp only [fastRun, run, freezeState_eq, fastRun_eq next finish n]
    rfl

def fastCheck (fuel : Nat) (p tp : Asm.program) : Bool :=
  match sourceStart p, start tp with
  | some s, some t =>
    match fastRun (tick sourceExec (Genv.globalenv p)) result fuel s,
        fastRun (tick exec (Genv.globalenv tp)) exitResult fuel t with
    | some r, some r' => decide (r = r')
    | _, _ => false
  | _, _ => false

theorem fastCheck_eq (fuel : Nat) (p tp : Asm.program) : fastCheck fuel p tp = check fuel p tp := by
  simp only [fastCheck, check, fastRun_eq]
  rfl

end LCC.AsmexpandProof
