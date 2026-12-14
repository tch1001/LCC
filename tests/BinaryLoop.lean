import LCC.X86.Binary.Loop.Concrete
import LCC.X86.Binary.Loop.Fuel

open LCC.Binary LCC.Binary.Loop

#print axioms test_cc
#print axioms Effect.preserves

-- Address-size override, REX.R/X, SIB scale, sign extension and the implicit
-- EAX/EDX pair all occur independently of the assembler being validated.
#guard decode [0x67,0x46,0x8d,0x54,0x82,0xff] ==
  some ⟨6,.lea .r10 .dx (some (.r8,4)) (-1)⟩
#guard decode [0x41,0xf7,0xeb] == some ⟨3,.mul .r11⟩
#guard decode [0x49,0x0f,0x45,0xfb] == some ⟨4,.cmov 5 .di .r11⟩
#guard decode [0x83,0xe0,0x80] == some ⟨3,.alu .and .ax (.imm 0xffffff80)⟩
#guard decode [0x0f,0x8c,0x02,0xff,0xff,0xff] == some ⟨6,.jmp (some 12) (-254)⟩
#guard decode [0x75,0xea] == some ⟨2,.jmp (some 5) (-22)⟩
#guard (decode [0x0f,0x8c,0x02,0xff,0xff]).isNone
#guard (decode [0x67,0x8d,0x04]).isNone
#guard (decode [0x83,0xc4,0x10]).isNone  -- ESP
#guard (decode [0x31,0x08]).isNone       -- memory
#guard (decode [0x48,0x31,0xc9]).isNone  -- unsupported XOR width
#guard (decode [0x48,0x89,0xd3]).isNone  -- nonvolatile RBX
#guard (decode [0x67,0x8d,0x05,0,0,0,0]).isNone  -- EIP-relative

private def flags (f : Flags) := { unknown with flags := f }
#guard (test 12).run (flags (subFlags 0x80000000 1)) == some true
#guard (test 15).run (flags (subFlags 0x7fffffff 0xffffffff)) == some true
#guard (test 2).run (flags (subFlags 1 2)) == some true
#guard (test 2).run (flags (addFlags 0xffffffff 1)) == some true
#guard (test 10).run (flags (logicFlags 0x1a0)) == some true
#guard (test 10).run (flags (logicFlags 0x101)) == some false

private def mulState := (multiply 0xfffffffe 3).apply unknown
#guard mulState.regs .ax == some 0xfffffffa
#guard mulState.regs .dx == some 0xffffffff
#guard mulState.flags .OF == some false
#guard ((multiply 0x40000000 2).apply unknown).flags .OF == some true
#guard (test 4).run mulState == none -- IMUL leaves ZF undefined
#guard ((shiftRight true .cx 1 0x80000001).apply unknown).regs .cx == some 0xc0000000
#guard ((shiftRight false .cx 1 0x80000001).apply unknown).regs .cx == some 0x40000000
#guard ((shiftRight false .cx 31 0x80000001).apply unknown).flags .OF == none
#guard ((shiftRight false .cx 32 2).apply mulState).flags .CF == some false
#guard ((semantics (.alu .xor .cx (.reg .cx))).run unknown).isSome
#guard ((semantics (.alu .xor .cx (.reg .dx))).run unknown).isNone

#print axioms step_refines
#print axioms run_sound
#print axioms execute_sound
#print axioms evaluate_sound

private def check (body : Bytes) (fuel : Nat := 16) :=
  run (prologue ++ body ++ epilogue) fuel ⟨prologue.length, unknown⟩

#guard check [0x31,0xc0] 3 == some ([13,15,19],0)
#guard (check [0x31,0xc0] 2).isNone                      -- fuel ends before RET
#guard (check []).isNone                                 -- RAX depends on caller
#guard (check [0x74,0,0x31,0xc0]).isNone                -- unknown ZF
#guard (check [0x31,0xc0,0xf7,0xe8,0x75,0]).isNone      -- undefined ZF
#guard (check [0x31,0xc0,0xeb,0xfe]).isNone              -- infinite loop
#guard (check [0x31,0xc0,0xeb,0x40]).isNone              -- after symbol
#guard (check [0x31,0xc0,0xeb,0xfc-1]).isNone            -- before body
#guard (check [0x31,0xc0,0xc3]).isNone                   -- unmatched stack frame
#guard (run (prologue ++ [0x31,0xc0] ++ epilogue.take 4) 16 ⟨13,unknown⟩).isNone

#print axioms Path.unique
#print axioms Returned.unique
#print axioms Returns.iff_returned
#print axioms Returns.image

#print axioms run_fuel
#print axioms execute_fuel
#print axioms evaluate_fuel

#print axioms Concrete.update_refines
#print axioms step_concrete
#print axioms Path.concrete
#print axioms Returned.completed
#print axioms ConcretePath.unique
#print axioms Completed.unique
#print axioms Returns.iff_completed

-- The two undefined ZF choices give different branch destinations. The
-- checker rejects this use of ZF above instead of choosing a convenient one.
private def arbitraryBranch (choice : Bool) : Option Nat := do
  let c := startBody 1024 (fun _ => 0) (fun _ => false)
  let d ← concreteStep [0xf7,0xe8] 64 (fun _ => choice) c
  let e ← concreteStep [0x74,2] 64 (fun _ => false) d
  return e.pc
#guard arbitraryBranch false == some 17
#guard arbitraryBranch true == some 19
