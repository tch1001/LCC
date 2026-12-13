/- Compare the unified byte runner with target Cminor entry/return steps. -/
import LCC.PowerPC.Backendproof
namespace LCC.PowerPC.Tests

open Backend

private def evaluate (t : Target) : Nat → Cminor.State → Option (Val × Mem)
  | _, .Returnstate v .Kstop m => some (v,m)
  | 0, _ => none
  | fuel + 1, s =>
    match Target.Cminor.prepare t (Genv.empty_genv []) s with
    | some (.silent next) => evaluate t fuel next
    | _ => none

private def binary (sg : Signature) (src : Cminor.BinaryOperation) : Cminor.Function :=
  ⟨sg,[.xH,.xO .xH],[],0,.Sreturn (some (.Ebinop src (.Evar .xH) (.Evar (.xO .xH))))⟩

private def cond : Cminor.Function :=
  ⟨Select.sig,[.xH,.xO .xH,.xI .xH],[],0,.Sifthenelse (.Evar .xH)
    (.Sreturn (some (.Evar (.xO .xH)))) (.Sreturn (some (.Evar (.xI .xH))))⟩

private def load : Cminor.Function :=
  ⟨Loads.sig,[.xH],[],0,.Sreturn (some (.Eload .Mint16signed (.Evar .xH)))⟩

private def store : Cminor.Function :=
  ⟨Stores.sig,[.xH,.xO .xH],[],0,.Sseq (.Sstore .Mint8unsigned (.Evar .xH) (.Evar (.xO .xH)))
    (.Sreturn (some (.Evar (.xO .xH))))⟩

private def same (c : Config) (f : Cminor.Function) (e : Entry c)
    (m : Target.Memory c.target) (b : Block) : Bool :=
  match compile c f with
  | none => false
  | some image =>
    let s := Cminor.State.Callstate (.Internal f) (args e image.mode) .Kstop m.raw
    match run image e m, evaluate c.target 12 s with
    | some (v,after), some (ref,final) =>
      decide (v = ref ∧ Mem.loadbytes after.raw b 0 4 = Mem.loadbytes final b 0 4)
    | _,_ => false

private def suite (c : Config) : Bool :=
  let (m,b) := (Target.Memory.empty c.target).alloc 0 4
  let g : Asm.GPR → GValue c := fun r => .raw (BitVec.ofNat 64 (0xabcdef0000000000 + r.toNat - 2))
  let e : Entry c := ⟨g,fun r =>
    .float (Float.of_bits (if r = 1 then 0x3ff8000000000000 else 0x4000000000000000)),1,true⟩
  let p := {e with gpr := fun r => if r = 3 then .ptr b 0 else g r}
  match m.store .Mint32 b 0 (.int 0x89abcdef) with
  | none => false
  | some mem =>
    let arith := binary (Leaf.wordSig 2) .Oadd
    let flt := binary (Floating.sig .Pfdiv) .Odivf
    let wide := binary Long.sig .Omull
    let bad := {e with gpr := fun _ => .raw 2}
    let call := fun f entry => (compile c f).bind fun image => run image entry mem
    same c arith e mem b && same c cond e mem b && same c wide e mem b &&
    same c flt e mem b && same c load p mem b && same c store p mem b &&
    (call cond bad).isNone && (call arith p).isNone && (call wide p).isNone &&
    (call load e).isNone && (call store e).isNone &&
    (call flt {e with fpr := fun _ => .undef}).isNone &&
    (compile c (binary Long.sig .Odivl)).isNone

#guard [Target.PpcModel.ppc32,.ppc64,.e5500].all fun model =>
  [Target.PpcSystem.linux,.eabi,.diab].all fun system => suite ⟨model,system⟩

#print axioms Backend.compile_correct

end LCC.PowerPC.Tests
