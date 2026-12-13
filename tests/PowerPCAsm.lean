/- Produce independent inputs for the byte-for-byte LLVM assembler test. -/
import LCC.PowerPC.TargetPrinter

open LCC LCC.PowerPC LCC.PowerPC.Asm

def probe (d a b : GPR) : Code :=
  [.Pli d 0xffff, .Plis d 0x8000, .Pori d a 0xffff, .Pandi_ d a 0x8001,
   .Psubfic d a 0x8000, .Pextsb d a, .Pextsh d a] ++
  [XOp.Padd,.Psubfc,.Pmullw,.Pmulhw,.Pmulhwu,.Pand_,.Por,.Pxor,.Pnand,.Pnor,.Peqv,
   .Pandc,.Porc].map (fun op => .X op d a b)

def sample : Cminor.Function :=
  ⟨Leaf.wordSig 2, [.xH,.xO .xH], [], 0, .Sreturn (some
    (.Ebinop .Osub (.Ebinop .Omul (.Evar .xH) (.Evar (.xO .xH)))
      (.Econst (.Ointconst 0x89abcdef))))⟩

def main (paths : List String) : IO Unit := do
  let [asmPath, binPath] := paths | throw (IO.userError "expected assembly and binary paths")
  let some leaf := Leaf.compile sample | throw (IO.userError "leaf rejected")
  let body := probe 3 4 5 ++ probe 31 0 30 ++ probe 0 31 31 ++ leaf
  let some text := TargetPrinter.text ⟨.ppc32,.linux⟩ body | throw (IO.userError "printer rejected")
  IO.FS.writeFile asmPath text
  IO.FS.writeBinFile binPath ⟨((Encoding.emit body).map fun b => b.toNat.toUInt8).toArray⟩
