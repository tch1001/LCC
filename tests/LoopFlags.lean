import LCC.X86.Binary.LoopFlags

open LCC LCC.Binary

#print axioms LoopFlags.overflow
#print axioms LoopFlags.sign
#print axioms LoopFlags.compare_flags
#print axioms LoopFlags.compare_test
#print axioms LoopFlags.logic_test
#print axioms LoopFlags.iregOf_code
#print axioms LoopFlags.compare_jump
#print axioms LoopFlags.test_condition
#print axioms LoopFlags.conditional_move

namespace LoopFlagsTest

def cond (x y : LCC.Int32) (c : Asm.Testcond) : Option Bool × Option Bool :=
  (Asm.eval_testcond c (Asm.compare_ints (.Vint x) (.Vint y)
    (Asm.Pregmap.init .Vundef) Mem.empty),
   (Loop.test (cc c)).run {Loop.unknown with flags := Loop.subFlags x y})

-- Signed and unsigned branches disagree on the same subtraction.
#guard cond 0x80000000 1 .Cond_l == (some true, some true)
#guard cond 0x80000000 1 .Cond_b == (some false, some false)
#guard cond 0x7fffffff 0xffffffff .Cond_g == (some true, some true)
#guard cond 0x7fffffff 0xffffffff .Cond_a == (some false, some false)
#guard cond 0x80000000 0x80000000 .Cond_e == (some true, some true)
#guard cond 0 0 .Cond_ne == (some false, some false)
-- Asm destroys PF on CMP, so the local theorem omits it.
#guard cond 0 0 .Cond_p == (none, some true)
#guard cond 0 0 .Cond_np == (none, some false)

end LoopFlagsTest
