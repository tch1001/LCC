/- Run with lake env lean tests/RegallocOrder.lean

   The order in which `Regalloc` numbers new registers. OCaml evaluates the
   arguments of a constructor from right to left, so that in

       Xmove(V(twin_reg arg, Tint), V(twin_reg res, Tint))

   the twin of `res` gets its number before the twin of `arg`, and in
   `BA_splitlong(convert_builtin_arg hi, convert_builtin_arg lo)` the low
   half is converted first. The port once took them from left to right. This
   only shows on targets which split 64-bit integers (`Archi.splitlong`), so
   the check runs on the ARM copy of the module, which is generated from
   `LCC/Backend/Regalloc.lean`; on x86-64 the code is not reached. -/
import LCC.ARM.Upper.Regalloc

namespace LCC.ARM.RegallocOrder

open Upper (Conf)
open Upper.Regalloc Upper.XTL

def cfg : Config := ⟨.armv7a, false, .hardfloat, false, by decide⟩

/-- All registers are 64-bit integers. -/
def longs : Upper.RTLtyping.regenv := fun _ => .Tlong

def sig : Signature := ⟨[], .Xint, cc_default⟩

def r (n : Nat) : Pos := Pos.ofNat n

/-- The block for `res := arg` (registers 5 and 6) from a fresh state. -/
def moved : block × TempState :=
  letI : Conf := ⟨cfg⟩
  (block_of_RTL_instr sig longs (.Iop .Omove [r 5] (r 6) (r 1))) initTemps

-- The first new register (1) is the twin of the result (6), the second one
-- (2) the twin of the argument (5).
#guard moved.2.twin_table.get? (r 6) == some (r 1)
#guard moved.2.twin_table.get? (r 5) == some (r 2)
#guard moved.1 ==
  [.Xmove (.V (r 5) .Tint) (.V (r 6) .Tint), .Xmove (.V (r 2) .Tint) (.V (r 1) .Tint), .Xbranch (r 1)]

/-- Builtin arguments: the second component is converted first. -/
def split : BuiltinArg var × TempState :=
  letI : Conf := ⟨cfg⟩
  (convert_builtin_arg longs (.BA_splitlong (.BA (r 5)) (.BA (r 6)))) initTemps

#guard split.2.twin_table.get? (r 6) == some (r 1)
#guard split.2.twin_table.get? (r 5) == some (r 2)

def added : BuiltinArg var × TempState :=
  letI : Conf := ⟨cfg⟩
  (convert_builtin_arg longs (.BA_addptr (.BA (r 5)) (.BA (r 6)))) initTemps

#guard added.2.twin_table.get? (r 6) == some (r 1)
#guard added.2.twin_table.get? (r 5) == some (r 2)

end LCC.ARM.RegallocOrder
