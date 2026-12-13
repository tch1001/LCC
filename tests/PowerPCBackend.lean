/- Compare the unified byte runner with target Cminor entry/return steps. -/
import LCC.PowerPC.PackedMain
import LCC.PowerPC.Textlayout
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

private def packedProgram : Cminor.program :=
  let mainFn : Cminor.Function :=
    ⟨signature_main,[],[],0,.Sreturn (some (.Econst (.Ointconst 42)))⟩
  ⟨[(.ofNat 1,.Gfun (.Internal (binary (Leaf.wordSig 2) .Oadd))),
    (.ofNat 2,.Gfun (.Internal (binary Long.sig .Omull))),
    (.ofNat 3,.Gfun (.Internal cond)),
    (.ofNat 8,.Gfun (.External (.EF_external "unused" signature_main))),
    (.ofNat 4,.Gfun (.Internal (binary (Floating.sig .Pfdiv) .Odivf))),
    (.ofNat 5,.Gfun (.Internal load)), (.ofNat 6,.Gfun (.Internal store)),
    (.ofNat 7,.Gfun (.Internal mainFn))], [.ofNat 7], .ofNat 7⟩

private def packedSuite (c : Config) : Bool := Id.run do
  let some sec := Main.compileText c packedProgram | return false
  let e : Entry c := ⟨fun _ => .raw 5,fun _ => .undef,0,false⟩
  let m := Target.Memory.empty c.target
  let some (.Vint r,_) := Text.invoke sec packedProgram.prog_main e m | return false
  let some (.Vint sum,_) := Text.invoke sec (.ofNat 1) e m | return false
  let some (expected,_) := Target.Cminor.execute c.target packedProgram 8 | return false
  let some main := PTree.get packedProgram.prog_main sec.symbols | return false
  return r == 42 && r == expected && sum == 10 && main.start > 0 &&
    main.start + main.size == sec.bytes.length &&
    (Text.lookup sec (.ofNat 8)).isNone && (Text.lookup sec (.ofNat 9)).isNone

#guard [Target.PpcModel.ppc32,.ppc64,.e5500].all fun model =>
  [Target.PpcSystem.linux,.eabi,.diab].all fun system => packedSuite ⟨model,system⟩

#guard (Text.compile ⟨.ppc32,.linux⟩ {packedProgram with
  prog_defs := (.ofNat 5, .Gfun (.Internal store)) :: packedProgram.prog_defs}).isNone
#guard (Text.compile ⟨.ppc64,.eabi⟩ {packedProgram with prog_defs :=
  (.ofNat 9, .Gfun (.Internal (binary Long.sig .Odivl))) :: packedProgram.prog_defs}).isNone

#print axioms Text.lookup_iff
#print axioms Text.complete
#print axioms Text.invoke_correct
#print axioms Text.symbol_bounds
#print axioms Text.symbol_disjoint
#print axioms Main.compileText_execute
#print axioms Compiler.compileText_correct

def packedVectors : IO Unit := do
  for model in [Target.PpcModel.ppc32,.ppc64,.e5500] do
    let c : Config := ⟨model,.linux⟩
    let cpu := match model with
      | .ppc32 => "ppc32"
      | .ppc64 => "ppc64-970"
      | .e5500 => "e5500"
    let some sec := Main.compileText c packedProgram | throw (IO.userError "text rejected")
    let bytes := String.intercalate "," (sec.bytes.map (fun b => toString b.toNat))
    let mut offsets := #[]
    for i in [1:8] do
      let some sym := PTree.get (.ofNat i) sec.symbols | throw (IO.userError "symbol missing")
      offsets := offsets.push (toString sym.start)
    IO.println s!"ppc-section {cpu} {bytes} {String.intercalate "," offsets.toList}"

end LCC.PowerPC.Tests

def main : IO Unit := LCC.PowerPC.Tests.packedVectors
