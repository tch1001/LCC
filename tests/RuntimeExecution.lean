-- Used by runtime-linked.py with both linked images.
import LCC.Runtime.FrameFetch

open LCC LCC.Runtime.X86

private def nestedCall (va_save : Image) (off : Int) : Option Bool := do
  let (m,b) := Mem.alloc Mem.empty 0 208
  let sp := Val.Vptr b (POfs.repr off)
  let r : Asm.regset := fun
    | .PC => .Vptr b POfs.zero
    | .IR .RSP | .IR .R10 => sp
    | .IR .RDI => .Vlong I64.one
    | .IR .RAX => .Vint I32.one
    | .FR .XMM7 => .Vfloat Float.zero
    | _ => .Vundef
  let (rs,m') ← Vararg.callSave va_save r m
  let ra ← Mem.loadv .Mint64 m' (Vararg.plus sp (-8))
  let gp ← Mem.loadv .Mint64 m' sp
  let fp ← Mem.loadv .Mfloat64 m' (Vararg.plus sp 160)
  return ra == .Vptr b POfs.one && rs .PC == ra && rs (.IR .RSP) == sp &&
    gp == .Vlong I64.one && fp == .Vfloat Float.zero

private instance : Asmexpandaux.InternStringOracle := ⟨fun _ => Pos.xH⟩

private def frameCall (va_save : Image) (start : Int) : Option Bool := do
  let (m,b) := Mem.alloc Mem.empty 0 256
  let sp := Val.Vptr b (POfs.repr start)
  let r : Asm.regset := fun
    | .PC => .Vptr b POfs.zero
    | .IR .RSP => Vararg.plus sp 200
    | .IR .RDI => .Vlong I64.one
    | .IR .RAX => .Vint I32.one
    | .FR .XMM7 => .Vfloat Float.zero
    | _ => .Vundef
  let out := Vararg.runFrame va_save (Genv.empty_genv [])
    Asmexpandaux.dummy_function r m (Vararg.prologue 16 POfs.zero)
  let (rs,m') ← match out with
    | .Stuck => none
    | .Next regs mem => some (regs,mem)
  let link ← Mem.loadv .Mint64 m' sp
  let gp ← Mem.loadv .Mint64 m' (Vararg.plus sp 16)
  let fp ← Mem.loadv .Mfloat64 m' (Vararg.plus sp 176)
  return link == Vararg.plus sp 208 && rs (.IR .RAX) == link &&
    rs (.IR .RSP) == sp && gp == .Vlong I64.one && fp == .Vfloat Float.zero

private def outcome : Asm.Outcome → Option (Asm.regset × Mem)
  | .Stuck => none
  | .Next rs m => some (rs,m)

/-- Supply the last available register or the third overflow slot. The
    other location is undefined. Use the actual emitter for both fragments. -/
private def firstArg (k : Vararg.Kind) (spill : Bool) (save fetchImage i64 : Image) :
    Option Bool := do
  let (m,b) := Mem.alloc Mem.empty 0 320
  let fp := k == .float64
  let bank : Nat := if fp then 8 else 6
  let fixed := if spill then bank + 2 else bank - 1
  let ty : Xtype := if fp then .Xfloat else .Xlong
  let sg : Signature := ⟨List.replicate fixed ty, .Xvoid, {cc_default with cc_vararg := some fixed}⟩
  let f : Asm.Function := ⟨sg,[]⟩
  let ge : Asm.genv := Genv.empty_genv []
  let s : Asmexpandaux.Emitter := {current_function := f}
  -- Frame size 40 gives fullSize 224. Adjusted RSP is offset 16 and
  -- va_list occupies [24,48). The first stack argument is at 240.
  let ptr := fun off => Val.Vptr b (POfs.repr off)
  let arg : Val := match k with
    | .int32 => .Vint I32.mone
    | .int64 => .Vlong I64.one
    | .float64 => .Vfloat (Float.of_int I32.one)
    | .composite => ptr 288
  let m ← if spill then Mem.storev k.chunk m (ptr 256) arg else some m
  let r : Asm.regset := fun
    | .PC => ptr 0
    | .IR .RSP => ptr 232
    | .IR .R9 => if !spill && !fp then arg else .Vundef
    | .FR .XMM7 => if !spill && fp then arg else .Vundef
    | .IR .RAX => .Vint (I32.repr (if fp then 8 else 0))
    | _ => .Vundef
  let (_,s₁) ← ((Asmexpand.expand_instruction
    (.Pallocframe 40 (POfs.repr 32) POfs.zero)).run s).toOption
  let (rs,m₁) ← outcome (Vararg.runFrame save ge f r m s₁.current_code.reverse)
  let (_,s₂) ← ((Asmexpand.expand_builtin_va_start_elf64 .RDX).run
    {s₁ with current_code := []}).toOption
  let (_,m₂) ← outcome (Vararg.straight ge f s₂.current_code.reverse
    (Asm.Pregmap.set (.IR .RDX) (ptr 24) rs) m₁)
  let (v,m₃) ← Vararg.runFetch k fetchImage i64 (ptr 24) m₂
  let overflow ← Mem.loadv .Mint64 m₃ (ptr 32)
  let saved ← Mem.loadv .Mint64 m₃ (ptr 40)
  let link ← Mem.loadv .Mint64 m₃ (ptr 16)
  let cursor ← Mem.loadv .Mint32 m₃ (ptr (if fp then 28 else 24))
  return v == arg && overflow == ptr (if spill then 264 else 240) &&
    saved == ptr 48 && link == ptr 240 && cursor == .Vint (I32.repr (if fp then 176 else 48))
