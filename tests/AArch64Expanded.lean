/- Run with lake env lean tests/AArch64Expanded.lean

   Axioms of the expansion theorems, and values of the instructions that
   only expansion introduces against the Arm manual's definitions. -/
import LCC.AArch64.ExpandedBackend

namespace LCC.AArch64
open Asm

#print axioms Expand.step_run
#print axioms Expand.expand_limited
#print axioms Expand.boundedStack_fits
#print axioms ExpandedBackend.compile_forward
#print axioms ExpandedBackend.compile_backward
#print axioms ExpandedBackend.bounded_forward
#print axioms ExpandedBackend.behavior_improves
#print axioms ExpandedBackend.same_behaviors

namespace Expanded

/-- Slow definitions to compare with. -/
def bits (w : Nat) (n : Nat) : List Bool := (List.range w).map n.testBit
def ofBits (l : List Bool) : Nat := l.foldr (fun b n => 2 * n + b.toNat) 0
def slowClz (w n : Nat) : Nat := ((bits w n).reverse.takeWhile (!·)).length
def slowCls (w n : Nat) : Nat :=
  match (bits w n).reverse with
  | [] => 0
  | s :: l => (l.takeWhile (· == s)).length
def slowRbit (w n : Nat) : Nat := ofBits (bits w n).reverse
/-- Reverse the bytes in each container of `k` bytes. -/
def slowRev (k : Nat) : List Bool → Nat → List Bool
  | l, 0 => l
  | l, fuel + 1 =>
    if l.isEmpty then [] else
    let c := l.take (8 * k)
    ((List.range k).reverse.flatMap fun i => (c.drop (8 * i)).take 8) ++ slowRev k (l.drop (8 * k)) fuel

def samples : List Nat :=
  [0, 1, 2, 0x80, 0xff, 0x7fff, 0x8000, 0x12345678, 0x7fffffff, 0x80000000, 0xffffffff, 0xfffffffe,
    0x0123456789abcdef, 0x7fffffffffffffff, 0x8000000000000000, 0xffffffffffffffff, 0xc000000000000001,
    0xfedcba9876543210, 0x00ff00ff00ff00ff]

#guard samples.all fun n =>
  let w : Nat := n % 2 ^ 32
  (BitVec.clz (I32.repr w)).toNat == slowClz 32 w && (leadingSigns (I32.repr w)).toNat == slowCls 32 w &&
  (BitVec.reverse (I32.repr w)).toNat == slowRbit 32 w &&
  (byteswap32 (I32.repr w)).toNat == ofBits (slowRev 4 (bits 32 w) 4) &&
  (halfswap (I32.repr w) 0x00ff00ff#32).toNat == ofBits (slowRev 2 (bits 32 w) 4)
#guard samples.all fun n =>
  (BitVec.clz (I64.repr n)).toNat == slowClz 64 n && (leadingSigns (I64.repr n)).toNat == slowCls 64 n &&
  (BitVec.reverse (I64.repr n)).toNat == slowRbit 64 n &&
  (byteswap64 (I64.repr n)).toNat == ofBits (slowRev 8 (bits 64 n) 4) &&
  (halfswap (I64.repr n) 0x00ff00ff00ff00ff#64).toNat == ofBits (slowRev 2 (bits 64 n) 4)

end Expanded

/-! ## The stack check -/

namespace Expand
open Mach (Instruction)

def fn (size : Int) (code : Mach.code) : Mach.fundef :=
  .Internal { fn_sig := ⟨[], .Xint, cc_default⟩, fn_code := code, fn_stacksize := size,
              fn_link_ofs := POfs.zero, fn_retaddr_ofs := POfs.repr 8 }
def sg : Signature := ⟨[], .Xint, cc_default⟩
def id1 : Ident := .xH
def id2 : Ident := .xO .xH
def id3 : Ident := .xI .xH
def prog (defs : List (Ident × Mach.fundef)) : Mach.program :=
  ⟨defs.map fun d => (d.1, .Gfun d.2), [id1], id1⟩

-- main (32) calls f (48), which calls g (64); main also tail calls g.
def chain := prog [(id1, fn 32 [.Mcall sg (.inr id2), .Mtailcall sg (.inr id3)]),
  (id2, fn 48 [.Mcall sg (.inr id3), .Mreturn]), (id3, fn 64 [.Mreturn])]
#guard boundedStack .AAPCS64 chain 144
#guard !boundedStack .AAPCS64 chain 143
-- Recursion and calls through a register have no static bound.
#guard !boundedStack .AAPCS64 (prog [(id1, fn 16 [.Mcall sg (.inr id1), .Mreturn])]) 100000
#guard !boundedStack .AAPCS64 (prog [(id1, fn 16 [.Mcall sg (.inl .R9), .Mreturn])]) 100000
-- A tail call to itself reuses the frame.
#guard boundedStack .AAPCS64 (prog [(id1, fn 16 [.Mtailcall sg (.inr id1)])]) 16

end Expand
end LCC.AArch64
