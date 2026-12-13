import LCC.PowerPC.Loadsproof

namespace LCC.PowerPC.Tests

open Loads

def loadLeaf (ch : MemoryChunk) (d : Int) : Cminor.Function :=
  let base := Cminor.Expr.Evar .xH
  let addr := if d = 0 then base else .Ebinop .Oadd base (.Econst (.Ointconst (I32.repr d)))
  ⟨sig,[.xH],[],0,.Sreturn (some (.Eload ch addr))⟩

def loadTest (c : Config) (ch : MemoryChunk) (d : Int) (contents : Int32) : Option Int32 := do
  let image ← compile (loadLeaf ch d)
  let (m,b) := (Target.Memory.empty c.target).alloc 0 65536
  let m' ← m.store .Mint32 b (32768 + d - d % 4) (.int contents)
  let rs : Regs c := fun r => if r = 3 then .ptr b 32768 else .undef
  let out ← runBytes c m' image rs
  let .int value := out 3 | none
  some value

#guard loadTest ⟨.ppc32,.linux⟩ .Mint8signed 0 0x89abcdef == some 0xffffff89
#guard loadTest ⟨.ppc64,.eabi⟩ .Mint16unsigned (-2) 0x89abcdef == some 0xcdef
#guard loadTest ⟨.e5500,.diab⟩ .Mint16signed 0 0x89abcdef == some 0xffff89ab
#guard loadTest ⟨.ppc32,.linux⟩ .Mint32 2 0x89abcdef == none
#guard loadTest ⟨.ppc64,.eabi⟩ .Mint16unsigned 1 0x89abcdef == none
#guard compile (loadLeaf .Mint64 0) == none
#guard compile (loadLeaf .Mint8signed (-32769)) == none
#guard compile (loadLeaf .Mint32 32768) == none
#guard decode 0x80640000 == none

#print axioms Loads.decode_encode
#print axioms Loads.runBytes_emit
#print axioms Loads.loadv_alloc
#print axioms Loads.compile_target

def loadVectors : IO Unit := do
  for model in [Target.PpcModel.ppc32, .ppc64, .e5500] do
    let c : Config := ⟨model, .linux⟩
    let cpu := match model with
      | .ppc32 => "ppc32"
      | .ppc64 => "ppc64-970"
      | .e5500 => "e5500"
    for k in [Kind.s8, .u8, .s16, .u16, .word] do
      let ch := chunk k
      let offsets : List Int := match k with
        | .s8 | .u8 => [-32768,-3,-2,-1,0,1,2,32767]
        | .s16 | .u16 => [-32768,-6,-4,-2,0,2,4,32766]
        | .word => [-32768,-12,-8,-4,0,4,8,32764]
      for d in offsets do
        let some image := compile (loadLeaf ch d) | throw (IO.userError "load rejected")
        let encoded := String.intercalate "," (image.map fun b => toString b.toNat)
        let word : Int32 := if d < 0 then 0x83a0f00d else 0x10fecdba
        let some n := loadTest c ch d word | throw (IO.userError "load failed")
        IO.println s!"ppc-load {cpu} {reprStr k} {encoded} {d} {word.toNat} {n.toNat}"

end LCC.PowerPC.Tests

def main : IO Unit := LCC.PowerPC.Tests.loadVectors
