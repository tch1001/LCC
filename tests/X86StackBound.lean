import LCC.X86.Win64StackBound

namespace LCC.X86.StackBound.Tests

open Cminor.Expr

def x := Evar (Pos.ofNat 1)
def y := Evar (Pos.ofNat 2)

def nested : Cminor.Function :=
  { fn_sig := ⟨[.Xint, .Xint], .Xint, cc_default⟩
    fn_params := [Pos.ofNat 1, Pos.ofNat 2]
    fn_vars := []
    fn_stackspace := 0
    fn_body := .Sreturn (some (.Ebinop .Oadd (.Ebinop .Omul (.Ebinop .Oadd x y) x) y)) }

def args : List X86_32.Scalar := [.int 5, .int 2]

def ia32 (limit : Nat) : Option (Int32 × Int32) := do
  let f ← X86_32.compile nested
  let (pc, s') ← f.runBounded limit {stack := X86_32.initStack args 75 []}
  return (pc, s'.ax)

def win64 (limit : Nat) : Option (Int64 × Val) := do
  let f ← X86_64.Win64.compile nested
  let regs := X86_64.Win64.registers args []
  let stack := X86_64.Win64.entryStack args [] 75 (List.replicate 8 none) []
  let (pc, v, _) ← f.runBounded limit regs {stack}
  return (pc, v)

-- Three nested 8-byte spills, one return PC and either two IA32 words
-- or Win64's full four-slot home area. Even one byte short must fail.
#guard ia32 35 = none
#guard ia32 36 = some (75, 37)
#guard ia32 40 = some (75, 37)
#guard win64 63 = none
#guard win64 64 = some (75, .Vint 37)
#guard win64 72 = some (75, .Vint 37)
#guard X86_32.peakWords [.sub8, .add8, .sub8, .add8] = 2
#guard X86_32.peakWords [.sub8, .sub8, .add8, .add8] = 4
#guard (X86_32.execBounded 7 [] {stack := [none, none]}).isNone
#guard (X86_32.execBounded 8 [] {stack := [none, none]}).isSome
#guard (X86_32.execBounded 40 [.sub8, .loadA 0] {stack := []}).isNone

#guard X86_32.depth [.sub8, .storeD, .add8] 0 = some 0
#guard X86_32.depth [.sub8, .storeD, .add8] 2 = some 2
#guard X86_32.depth [.sub8, .sub8, .storeF, .add8] 0 = some 2
#guard (X86_32.depth [.sub8, .add8, .storeA] 0).isNone
#guard (X86_32.depth [.add8, .sub8] 0).isNone
#guard (X86_32.depth [.storeD] 1).isNone
#guard (X86_32.depth [.storeF] 0).isNone

#print axioms X86_32.step_suffix
#print axioms X86_32.prefix_suffix
#print axioms X86_32.lower_depth
#print axioms X86_32.compile_depth
#print axioms X86_32.compile_suffix
#print axioms X86_64.Win64.compile_suffix
#print axioms X86_32.step_length
#print axioms X86_32.execBounded_iff
#print axioms X86_32.Function.runBounded_iff
#print axioms X86_32.compile_bounded
#print axioms X86_64.Win64.prologue_length
#print axioms X86_64.Win64.Function.runBounded_iff
#print axioms X86_64.Win64.compile_bounded

end LCC.X86.StackBound.Tests
