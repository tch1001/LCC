import LCC.Runtime.VarargABI
import LCC.Runtime.Caller

namespace LCC.Runtime.X86.Vararg

#print axioms first_vararg
#print axioms next_eq
#print axioms frame
#print axioms fixup
#print axioms va_start
#print axioms expanded_start_correct
#print axioms fetch_correct
#print axioms save_correct
#print axioms assigned_slot
#print axioms first_fetch
#print axioms checked_first_fetch
#print axioms checked_fetch_correct
#print axioms LCC.Runtime.X86.add_helpers
#print axioms dispatch
#print axioms step_iff
#print axioms call_correct
#print axioms allocframe
#print axioms setup_correct
#print axioms stack_layout
#print axioms callSave_correct
#print axioms prologue_correct
#print axioms local_available
#print axioms incoming_after_frame
#print axioms frame_disps
#print axioms sequence_correct
#print axioms frame_fetches
#print axioms frame_first_fetch
#print axioms expand_caller
#print axioms caller_correct
#print axioms caller_fetches

-- Both classes hit their final registers, then advance one shared stack
-- index. Only four bytes of the spilled int32 are initialized.
private def mixed : Option (List Val) := do
  let (m, b) := Mem.alloc Mem.empty 0 240
  let ap := Address.ptr ⟨b,0⟩ 0
  let save := Address.ptr ⟨b,32⟩ 0
  let stack := Address.ptr ⟨b,208⟩ 0
  let m ← Mem.storev .Mint32 m ap (.Vint (I32.repr 40))
  let m ← Mem.storev .Mint32 m (plus ap 4) (.Vint (I32.repr 160))
  let m ← Mem.storev .Mint64 m (plus ap 8) stack
  let m ← Mem.storev .Mint64 m (plus ap 16) save
  let m ← Mem.storev .Mint64 m (plus save 40) (.Vlong I64.one)
  let m ← Mem.storev .Mfloat64 m (plus save 160) (.Vfloat Float.zero)
  let m ← Mem.storev .Mint32 m stack (.Vint I32.mone)
  let m ← Mem.storev .Mfloat64 m (plus stack 8) (.Vfloat (Float.of_int I32.one))
  let m ← Mem.storev .Mint64 m (plus stack 16) save
  let (x,m) ← fetch .int64 ap m
  let (y,m) ← fetch .float64 ap m
  let (z,m) ← fetch .int32 ap m
  let (f,m) ← fetch .float64 ap m
  let (ptr,m) ← fetch .composite ap m
  guard (ptr = save)
  guard ((← Mem.loadv .Mint64 m (plus ap 8)) = plus stack 24)
  guard ((← Mem.loadv .Mint64 m (plus ap 16)) = save)
  return [x,y,z,f,← Mem.loadv .Mint32 m ap,← Mem.loadv .Mint32 m (plus ap 4)]

#guard mixed = some [.Vlong I64.one, .Vfloat Float.zero, .Vint I32.mone,
  .Vfloat (Float.of_int I32.one), .Vint (I32.repr 48), .Vint (I32.repr 176)]
#guard (fetch .int32 .Vundef Mem.empty).isNone
#guard start.consume (List.replicate 8 .Tint ++ List.replicate 10 .Tfloat) = ⟨6,8,8⟩

private def saved (al : Int) : Option (List Val) := do
  let (m,b) := Mem.alloc Mem.empty 0 176
  let a := Address.ptr ⟨b,0⟩ 0
  let m ← Mem.storev .Mfloat64 m (plus a 160) (.Vfloat Float.zero)
  let r : Asm.regset := fun
    | .IR .RAX => .Vint (I32.repr al)
    | .IR .R10 => a
    | .IR .RDI => .Vint I32.one
    | .IR .R9 => a
    | .FR .XMM7 => .Vfloat (Float.of_int I32.one)
    | _ => .Vundef
  let m ← saveRegs r m
  guard ((← Mem.loadv .Mint64 m (plus a 40)) = a)
  return [← Mem.loadv .Mint32 m a, ← Mem.loadv .Mfloat64 m (plus a 160)]

#guard saved 0 = some [.Vint I32.one, .Vfloat Float.zero]
#guard saved 1 = some [.Vint I32.one, .Vfloat (Float.of_int I32.one)]
#guard saved 8 = saved 1
#guard saved 256 = saved 0

end LCC.Runtime.X86.Vararg
