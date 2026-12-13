import LCC.PowerPC.Floatingproof

namespace LCC.PowerPC.Tests

open Floating

def fpLeaf (ty : Xtype) (src : Cminor.BinaryOperation) : Cminor.Function :=
  ⟨⟨[ty,ty],ty,cc_default⟩, [.xH,.xO .xH], [], 0,
    .Sreturn (some (.Ebinop src (.Evar .xH) (.Evar (.xO .xH))))⟩

#guard compile (fpLeaf .Xfloat .Omulfs) == none
#guard compile (fpLeaf .Xint .Odivf) == none
#guard compile (fpLeaf .Xsingle .Oaddfs) == some [0xec,0x21,0x10,0x2a,0x4e,0x80,0,0x20]
#guard compile (fpLeaf .Xfloat .Omulf) == some [0xfc,0x21,0,0xb2,0x4e,0x80,0,0x20]
#guard decode 0xfc2110b2 == none
#guard decode 0xec21102b == none

#print axioms Floating.decode_encode
#print axioms Floating.runBytes_emit
#print axioms Floating.abi
#print axioms Floating.select_correct
#print axioms Floating.compile_target

private def singlePairs : List (Nat × Nat) :=
  [(0,0x80000000), (0x80000000,0x80000000), (0x3f800000,0x40400000),
   (0x40880000,0xbf800000), (0x3faaaaab,0xc0666666), (0x3f800000,0x33800000),
   (0x00800000,1), (1,0x40000000), (0x7f7fffff,0x40000000),
   (0x7f800000,0), (0xff800000,0x7f800000), (0x7fc12345,0x40000000),
   (0x3f800000,0xffc00001), (0x7f801234,0x3f800000), (0x7fc12345,0x7f805678)]

private def doublePairs : List (Nat × Nat) :=
  [(0,0x8000000000000000), (0x8000000000000000,0x8000000000000000),
   (0x3ff0000000000000,0x4008000000000000), (0x4011000000000000,0xbff0000000000000),
   (0x3ff5555555555555,0xc00ccccccccccccd), (0x3ff0000000000000,0x3ca0000000000000),
   (0x0010000000000000,1), (1,0x4000000000000000), (0x7fefffffffffffff,0x4000000000000000),
   (0x7ff0000000000000,0), (0xfff0000000000000,0x7ff0000000000000),
   (0x7ff8000000012345,0x4000000000000000), (0x3ff0000000000000,0xfff8000000000001),
   (0x7ff0000000001234,0x3ff0000000000000), (0x7ff8000000012345,0x7ff0000000005678)]

def fpVectors : IO Unit := do
  for model in [Target.PpcModel.ppc32, .ppc64, .e5500] do
    let c : Config := ⟨model, .linux⟩
    let cpu := match model with
      | .ppc32 => "ppc32"
      | .ppc64 => "ppc64-970"
      | .e5500 => "e5500"
    for src in [Cminor.BinaryOperation.Oaddf, .Osubf, .Omulf, .Odivf,
        .Oaddfs, .Osubfs, .Omulfs, .Odivfs] do
      let some op := select src | throw (IO.userError "selection failed")
      let ty := (sig op).sig_res
      let some image := compile (fpLeaf ty src) | throw (IO.userError "floating leaf rejected")
      let contents := String.intercalate "," (image.map fun b => toString b.toNat)
      let pairs := if ty = .Xsingle then singlePairs else doublePairs
      let arg : Nat → Target.Value c.target := fun x =>
        if ty = .Xsingle then .single (Float32'.of_bits (BitVec.ofNat 32 x))
        else .float (Float.of_bits (BitVec.ofNat 64 x))
      for (x,y) in pairs do
        let rs : Regs c := fun r => if r = 1 then arg x else if r = 2 then arg y else .undef
        let some out := runBytes c image rs | throw (IO.userError "floating decoder rejected")
        let bits ← match out 1 with
          | .single n => pure (Float32'.to_bits n).toNat
          | .float n => pure (Float.to_bits n).toNat
          | _ => throw (IO.userError "wrong floating result type")
        IO.println s!"ppc-float {cpu} {reprStr src} {contents} {x} {y} {bits}"

end LCC.PowerPC.Tests

def main : IO Unit := LCC.PowerPC.Tests.fpVectors
