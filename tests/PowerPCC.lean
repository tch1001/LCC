/-
  Integration checks for integer-only fixtures. The existing parser and
  elaborator have a fixed host layout. Only the path from the typed Csyntax
  term to PPC bytes is covered by PowerPC.Compiler.compile_correct.
-/
import LCC.PowerPC.PackedMain
import LCC.PowerPC.Longproof
import LCC.PowerPC.Select
import LCC.Driver.FrontendHook

namespace LCC.PowerPC.Tests

def cFixture (t : Target) (source : String) : Option (List Byte) := do
  let .ok (tr, _) := Driver.FrontendHook.run {} "ppc-main.c" source | none
  letI : SimplExpr.FreshIdentOracle := ⟨fun _ => Atoms.first_unused_ident tr.c2cState.atoms⟩
  do
    let image ← Compiler.compile t tr.csyntax
    let c ← Config.ofTarget t
    let sec ← Compiler.compileText c tr.csyntax
    let main ← Text.lookup sec tr.csyntax.prog_main
    if main.bytes ≠ image then none else
      let q ← Compiler.lower tr.csyntax
      let (n, _) ← Target.Cminor.execute t q 32
      let e : Backend.Entry c := ⟨fun _ => .raw 0xdeadbeef,fun _ => .undef,0,false⟩
      let (.Vint result,_) ← Text.invoke sec tr.csyntax.prog_main e (Target.Memory.empty c.target) | none
      if result = n then some main.bytes else none

def result (t : Target) (source : String) : Option Int32 := do
  let bytes ← cFixture t source
  let rs ← Encoding.runBytes bytes (fun _ => 0xbadface)
  some (rs 3)

#guard result (.powerpc .ppc32 .linux) "int main(void) { return 42; }" == some 42
#guard result (.powerpc .ppc64 .eabi) "int main(void) { return (12-5) * 6; }" == some 42
#guard result (.powerpc .e5500 .diab) "int main(void) { return ~(-43); }" == some 42
#guard result (.powerpc .ppc32 .linux) "int main(void) { return 1 / 0; }" == none
#guard result (.powerpc .ppc64 .linux) "int data; int main(void) { return data; }" == none
#guard result .rv32 "int main(void) { return 42; }" == none
#guard !Compiler.integerExpr (.Esizeof (.Tpointer .Tvoid Ctypes.noattr) Ctypes.type_int32s)

#print axioms Main.compileText_execute
#print axioms Compiler.compileText_correct
#print axioms Main.compile_correct
#print axioms Compiler.lower_correct
#print axioms Compiler.compile_correct
#print axioms Compiler.compile_safe
end LCC.PowerPC.Tests

namespace LCC.PowerPC.Tests

open Asm

private def regsLine (rs : Regset) : String :=
  String.intercalate "," ((List.range 32).map fun i => toString (rs (BitVec.ofNat 5 i)).toNat)

private def vectors (name : String) (image : Option (List Byte)) : IO Unit := do
  let some bytes := image | throw (IO.userError s!"{name} failed to compile")
  let contents := String.intercalate "," (bytes.map fun b => toString b.toNat)
  for seed in [0, 1, 0x7fffffff, 0x80000000, 0xffffffff, 0xff00ff00, 0xaaaa5555, 0x12345678] do
    let r : Regset := fun reg =>
      BitVec.ofNat 32 (seed + (reg.toNat + 29) % 32 * 0x9e3779b9)
    let some final := Encoding.runBytes bytes r | throw (IO.userError "decoder failed")
    IO.println s!"ppc-check {name} {contents} {regsLine r} {regsLine final}"

private def leafVector (op : Cminor.BinaryOperation) : IO Unit :=
  vectors (reprStr op) (Encoding.compileBytes
    ⟨Leaf.wordSig 2, [.xH,.xO .xH], [], 0,
      .Sreturn (some (.Ebinop op (.Evar .xH) (.Evar (.xO .xH))))⟩)

private def castVector (op : Cminor.UnaryOperation) : IO Unit :=
  vectors (reprStr op) (Encoding.compileBytes
    ⟨Leaf.wordSig 1, [.xH], [], 0, .Sreturn (some (.Eunop op (.Evar .xH)))⟩)

def longLeaf (op : Cminor.BinaryOperation) : Cminor.Function :=
  ⟨Long.sig, [.xH,.xO .xH], [], 0,
    .Sreturn (some (.Ebinop op (.Evar .xH) (.Evar (.xO .xH))))⟩

#guard (Long.compile ⟨.ppc64,.eabi⟩ (longLeaf .Odivl)).isNone
#guard (Long.compile ⟨.ppc32,.linux⟩ (longLeaf .Oaddl)).map List.length == some 12
#guard (Long.compile ⟨.e5500,.diab⟩ (longLeaf .Oaddl)).map List.length == some 20
#print axioms Long.compile_correct
#print axioms Long.runBytes_emit
#print axioms Long.Split.correct
#print axioms Long.Native.correct

private def longVectors : IO Unit := do
  for model in [Target.PpcModel.ppc32, .ppc64, .e5500] do
    let target : Config := ⟨model, .linux⟩
    for op in [Cminor.BinaryOperation.Oaddl, .Osubl, .Omull, .Oandl, .Oorl, .Oxorl] do
      let some bytes := Long.compile target (longLeaf op) | throw (IO.userError "long leaf rejected")
      let contents := String.intercalate "," (bytes.map fun b => toString b.toNat)
      for seed in [0, 1, 0xffffffff, 0x80000000, 0x7fffffff, 0xfedcba98, 0x01234567] do
        let r : Long.Native.Regs := fun reg =>
          BitVec.ofNat 64 (0xd234567800000000 + seed + (reg.toNat + 28) % 32 * 0x9e3779b9)
        let some final := Long.runBytes target bytes r 0 | throw (IO.userError "long decoder rejected")
        let cpu := match model with
          | .ppc32 => "ppc32"
          | .ppc64 => "ppc64-970"
          | .e5500 => "e5500"
        IO.println s!"ppc-long {cpu} {reprStr op} {contents} {regsLine (Long.Native.words r)} {regsLine final}"

def selectLeaf : Cminor.Function :=
  ⟨Select.sig, [.xH, .xO .xH, .xI .xH], [], 0, .Sifthenelse (.Evar .xH)
    (.Sreturn (some (.Evar (.xO .xH)))) (.Sreturn (some (.Evar (.xI .xH))))⟩

#guard (Select.compile ⟨.e5500,.linux⟩ selectLeaf).map List.length == some 12
#guard (Select.compile ⟨.ppc64,.linux⟩ selectLeaf).map List.length == some 20
#guard Select.decode ⟨.ppc64,.linux⟩ 0x7c65209e == none
#guard Select.decode ⟨.e5500,.linux⟩ 0x7c65209e == some (.iselEq 3 5 4)
#print axioms Select.lower_correct
#print axioms Select.compile_correct

private def selectVectors : IO Unit := do
  for model in [Target.PpcModel.ppc32, .ppc64, .e5500] do
    let target : Config := ⟨model, .linux⟩
    let some bytes := Select.compile target selectLeaf | throw (IO.userError "select leaf rejected")
    let contents := String.intercalate "," (bytes.map fun b => toString b.toNat)
    let cpu := match model with
      | .ppc32 => "ppc32"
      | .ppc64 => "ppc64-970"
      | .e5500 => "e5500"
    for cond in [0, 1] do
      let rs : Regset := fun reg =>
        if reg = 3 then cond else if reg = 4 then 0x89abcdef else 0x12345678
      let some final := Select.runBytes target bytes ⟨rs,true⟩ | throw (IO.userError "select decoder rejected")
      IO.println s!"ppc-select {cpu} select {contents} {regsLine rs} {regsLine final}"

private def mixedSource : String :=
  "int sum(int a, int b) { return a + b; }\n" ++
  "long long product(long long a, long long b) { return a * b; }\n" ++
  "double ratio(double x, double y) { return x / y; }\n" ++
  "float scale(float a, float b) { return a * b; }\n" ++
  "int main(void) { return 42; }\n"

private def sourceSection (c : Config) (source : String) : Option (Text.Section c × Atoms.Table) := do
  let .ok (tr, _) := Driver.FrontendHook.run {} "ppc-scalar.c" source | none
  letI : SimplExpr.FreshIdentOracle := ⟨fun _ => Atoms.first_unused_ident tr.c2cState.atoms⟩
  do
    let sec ← Compiler.compileText c tr.csyntax
    some (sec,tr.c2cState.atoms)

private def mixedTest (c : Config) : Option (Text.Section c × List Nat) := do
  let (sec,atoms) ← sourceSection c mixedSource
  let sum ← Atoms.lookup atoms "sum"
  let product ← Atoms.lookup atoms "product"
  let ratio ← Atoms.lookup atoms "ratio"
  let scale ← Atoms.lookup atoms "scale"
  let start ← Atoms.lookup atoms "main"
  let m := Target.Memory.empty c.target
  let raw : Backend.Entry c := ⟨fun r => .raw (if r = 3 then 7 else 9), fun _ => .undef,0,false⟩
  let wide := {raw with gpr := fun r => .raw (BitVec.ofNat 64 (r.toNat - 2))}
  let dbl := {raw with fpr := fun r => .float (Float.of_bits (if r = 1 then 0x3ff8000000000000 else 0x4000000000000000))}
  let sng := {raw with fpr := fun r => .single (Float32'.of_bits (if r = 1 then 0x3fc00000 else 0x40000000))}
  let (.Vint n,_) ← Text.invoke sec sum raw m | none
  let (.Vlong p,_) ← Text.invoke sec product wide m | none
  let (.Vfloat d,_) ← Text.invoke sec ratio dbl m | none
  let (.Vsingle s,_) ← Text.invoke sec scale sng m | none
  let (.Vint code,_) ← Text.invoke sec start raw m | none
  let syms ← [sum,product,ratio,scale,start].mapM fun id => PTree.get id sec.symbols
  if n = 16 ∧ p = 0xa00000008 ∧ Float.to_bits d = 0x3fe8000000000000 ∧
      Float32'.to_bits s = 0x40400000 ∧ code = 42 then
    some (sec,syms.map Text.Symbol.start)
  else none

#guard [Target.PpcModel.ppc32,.ppc64,.e5500].all fun model =>
  [Target.PpcSystem.linux,.eabi,.diab].all fun system => (mixedTest ⟨model,system⟩).isSome

#guard (sourceSection ⟨.ppc32,.linux⟩
  "int read(int *a){return *a;} int main(void){return 0;}").isNone
#guard (sourceSection ⟨.ppc64,.linux⟩
  "int divi(int a,int b){return a/b;} int main(void){return 0;}").isNone
#guard (sourceSection ⟨.e5500,.diab⟩
  "int size(void){return sizeof(long);} int main(void){return 0;}").isNone

#print axioms Compiler.lower_main
#print axioms Compiler.compileText_safe
#print axioms Compiler.invoke_correct

private def mixedVectors : IO Unit := do
  for model in [Target.PpcModel.ppc32,.ppc64,.e5500] do
    let cpu := match model with
      | .ppc32 => "ppc32"
      | .ppc64 => "ppc64-970"
      | .e5500 => "e5500"
    let some (sec,offsets) := mixedTest ⟨model,.linux⟩ | throw (IO.userError "mixed main failed")
    let bytes := String.intercalate "," (sec.bytes.map fun b => toString b.toNat)
    IO.println s!"ppc-typed {cpu} {bytes} {String.intercalate "," (offsets.map toString)}"

def executionVectors : IO Unit := do
  mixedVectors
  selectVectors
  longVectors
  for op in [Cminor.BinaryOperation.Oadd, .Osub, .Omul, .Oand, .Oor, .Oxor] do
    leafVector op
  for op in [Cminor.UnaryOperation.Ocast8unsigned, .Ocast16unsigned, .Ocast8signed,
      .Ocast16signed, .Onegint, .Onotint] do
    castVector op
  vectors "eight-args" (Encoding.compileBytes
    ⟨Leaf.wordSig 8, (List.range 8).map (fun i => Pos.ofNat (i+1)), [], 0,
      .Sreturn (some (.Ebinop .Omul (.Evar (.ofNat 1)) (.Evar (.ofNat 8))))⟩)
  for op in [XOp.Pmulhw, .Pmulhwu, .Pnand, .Peqv, .Pandc, .Porc] do
    vectors (reprStr op) (some (Encoding.emit [.X op 3 3 4]))
  for model in [Target.PpcModel.ppc32, .ppc64, .e5500] do
    for platform in [Target.PpcSystem.linux, .eabi, .diab] do
      vectors "c-main" (cFixture (.powerpc model platform)
        "int main(void) { return ((14 * 5) ^ 0x13579bdf) - 37; }")

end LCC.PowerPC.Tests

def main : IO Unit := LCC.PowerPC.Tests.executionVectors
