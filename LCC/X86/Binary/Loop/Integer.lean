/- Semantics for the register-only fragment. A missing register or flag is
   unknown, so reading it fails. Successful instructions continue to agree
   when any such initial value is instantiated. -/
import LCC.X86.Binary.Loop.Decode
import LCC.X86.Binary.Jump

namespace LCC.Binary.Loop

abbrev Flags := Asm.Crbit → Option Bool

structure Bank where
  regs : Reg → Option LCC.Int64
  flags : Flags

def unknown : Bank := ⟨fun _ => none, fun _ => none⟩

/-- Refinement can instantiate unknown entries and must keep all known ones. -/
structure Refines (a b : Bank) : Prop where
  regs : ∀ r v, a.regs r = some v → b.regs r = some v
  flags : ∀ r v, a.flags r = some v → b.flags r = some v

theorem unknown_refines (b : Bank) : Refines unknown b := by
  constructor <;> simp [unknown]

/-- A successful operand read is stable under refinement. The operation
    semantics below are built only from such reads. -/
structure Read (α : Type) where
  run : Bank → Option α
  stable : ∀ {a b v}, Refines a b → run a = some v → run b = some v

private def bindRead {α β : Type} (x : Read α) (f : α → Read β) : Read β where
  run b := (x.run b).bind (fun y => (f y).run b)
  stable := by
    intro a b v h hx
    obtain ⟨y,hy,hy'⟩ := Option.bind_eq_some_iff.mp hx
    exact Option.bind_eq_some_iff.mpr ⟨y, x.stable h hy, (f y).stable h hy'⟩

instance : Monad Read where
  pure v := ⟨fun _ => some v, fun _ h => h⟩
  bind := bindRead

def read64 (r : Reg) : Read LCC.Int64 :=
  ⟨fun a => a.regs r, fun h => h.regs r _⟩

def read32 (r : Reg) : Read LCC.Int32 := do
  return (← read64 r).setWidth 32

def flag (f : Asm.Crbit) : Read Bool :=
  ⟨fun a => a.flags f, fun h => h.flags f _⟩

/-- The low opcode nibble selects the same test for CMOVcc and Jcc.
    Each test reads just its architectural inputs. -/
def test (cc : Nat) : Read Bool := do
  let yes ← match cc / 2 with
    | 0 => flag .OF
    | 1 => flag .CF
    | 2 => flag .ZF
    | 3 => do pure ((← flag .CF) || (← flag .ZF))
    | 4 => flag .SF
    | 5 => flag .PF
    | 6 => do pure ((← flag .SF) != (← flag .OF))
    | _ => do pure ((← flag .ZF) || ((← flag .SF) != (← flag .OF)))
  return if cc % 2 = 0 then yes else !yes

/-- The independently decoded tests agree with the existing link-time
    jump model on the entire condition-code family emitted by Asm. -/
theorem test_cc (f : Machine.Flags) (r : Reg → Option LCC.Int64) (c : Asm.Testcond) :
    (test (Binary.cc c)).run ⟨r,fun b => some (f b)⟩ =
      some (Machine.condition f (Binary.cc c)) := by
  cases c <;> first | rfl | (
    simp [test, Binary.cc, Machine.condition, flag, bind, pure, bindRead]
    <;> cases f .ZF <;> cases f .OF <;> cases f .SF <;> cases f .CF <;> decide)

/-- ZF, SF and even parity of the low result byte. AF is never read. -/
def resultFlags (v : LCC.Int32) (carry : Bool) (overflow : Option Bool) : Flags
  | .ZF => some (v == 0)
  | .SF => some v.msb
  | .PF => some ((List.range 8).foldl (fun p i => p != v.getLsbD i) true)
  | .CF => some carry
  | .OF => overflow

def logicFlags (v : LCC.Int32) : Flags := resultFlags v false (some false)

def subFlags (x y : LCC.Int32) : Flags :=
  let z := x - y
  resultFlags z (x.toNat < y.toNat) (some (x.msb != y.msb && x.msb != z.msb))

def addFlags (x y : LCC.Int32) : Flags :=
  let z := x + y
  resultFlags z (z.toNat < x.toNat) (some (x.msb == y.msb && x.msb != z.msb))

/-- The optional flag vector replaces all flags, including undefined
    ones. Its absence preserves all flags. -/
structure Effect where
  writes : Reg → Option LCC.Int64 := fun _ => none
  flags : Option Flags := none
  disp : Int := 0

def write64 (r : Reg) (v : LCC.Int64) : Effect :=
  { writes := fun t => if r = t then some v else none }

def write32 (r : Reg) (v : LCC.Int32) : Effect := write64 r (v.setWidth 64)

def Effect.apply (e : Effect) (a : Bank) : Bank :=
  ⟨fun r => (e.writes r).or (a.regs r), e.flags.getD a.flags⟩

theorem Effect.preserves (e : Effect) {a b : Bank} (h : Refines a b) :
    Refines (e.apply a) (e.apply b) := by
  constructor
  · intro r v
    dsimp only [Effect.apply]
    cases e.writes r
    · exact h.regs r v
    · exact id
  · intro r v
    dsimp only [Effect.apply]
    cases e.flags
    · exact h.flags r v
    · exact id

private def logic (r : Reg) (v : LCC.Int32) : Effect :=
  { write32 r v with flags := some (logicFlags v) }

def arithmetic (k : Alu) (r : Reg) (src : Source) : Read Effect := do
  if k = .xor ∧ src = .reg r then return logic r 0
  let x ← read32 r
  let y ← match src with
    | .imm n => pure n
    | .reg s => read32 s
  return match k with
    | .cmp => { flags := some (subFlags x y) }
    | .test => { flags := some (logicFlags (x &&& y)) }
    | .sub => { write32 r (x-y) with flags := some (subFlags x y) }
    | .add => { write32 r (x+y) with flags := some (addFlags x y) }
    | .xor => logic r (x ^^^ y)
    | .and => logic r (x &&& y)
    | .or => logic r (x ||| y)

/-- One-operand signed IMUL produces the two halves EDX:EAX. Its only
    defined arithmetic flags report whether the low word suffices. -/
def multiply (x y : LCC.Int32) : Effect :=
  let z : LCC.Int64 := x.signExtend 64 * y.signExtend 64
  let lo := (z.setWidth 32).setWidth 64
  let hi := z >>> 32
  let overflow := (z.setWidth 32).signExtend 64 != z
  { writes := fun r => match r with
      | .ax => some lo | .dx => some hi | _ => none
    flags := some (fun f => match f with
      | .CF | .OF => some overflow | _ => none) }

/-- Count zero leaves flags unchanged. OF is undefined for counts above
    one. CF is the last bit shifted out of the low 32 bits. -/
def shiftRight (arithmetic : Bool) (r : Reg) (count : Nat) (x : LCC.Int32) : Effect :=
  let k := count % 32
  let v := if arithmetic then x.sshiftRight k else x >>> k
  let overflow := if k = 1 then some (!arithmetic && x.msb) else none
  let flags := if k = 0 then none else some (resultFlags v (x.getLsbD (k-1)) overflow)
  { write32 r v with flags }

def semantics : Op → Read Effect
  | .mov wide d s => do
    if wide then return write64 d (← read64 s)
    return write32 d (← read32 s)
  | .literal d n => pure (write32 d n)
  | .lea d base idx disp => do
    let x ← read32 base
    let y ← match idx with
      | none => pure 0
      | some (r,scale) => do pure ((← read32 r) * BitVec.ofNat 32 scale)
    return write32 d (x + y + I32.repr disp)
  | .alu k r src => arithmetic k r src
  | .mul s => do return multiply (← read32 .ax) (← read32 s)
  | .shr a r count => do return shiftRight a r count (← read32 r)
  | .cmov cc d s => do
    if ← test cc then return write64 d (← read64 s)
    return {}
  | .jmp cc disp => do
    let take ← match cc with | none => pure true | some c => test c
    return { disp := if take then disp else 0 }

end LCC.Binary.Loop
