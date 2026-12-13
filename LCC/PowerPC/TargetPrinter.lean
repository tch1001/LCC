/- GNU-style assembly printer for the word-integer leaf subset. -/
import LCC.PowerPC.Encoding

namespace LCC.PowerPC.TargetPrinter

open Asm

def mnemonic : XOp → String
  | .Padd => "add"
  | .Psubfc => "subfc"
  | .Pmullw => "mullw"
  | .Pmulhw => "mulhw"
  | .Pmulhwu => "mulhwu"
  | .Pand_ => "and."
  | .Por => "or"
  | .Pxor => "xor"
  | .Pnand => "nand"
  | .Pnor => "nor"
  | .Peqv => "eqv"
  | .Pandc => "andc"
  | .Porc => "orc"

def instruction : Instruction → String
  | .Pli d n => s!"li {d.toNat},{n.toInt}"
  | .Plis d n => s!"lis {d.toNat},{n.toInt}"
  | .Pori d a n => s!"ori {d.toNat},{a.toNat},{n.toNat}"
  | .Pandi_ d a n => s!"andi. {d.toNat},{a.toNat},{n.toNat}"
  | .Psubfic d a n => s!"subfic {d.toNat},{a.toNat},{n.toInt}"
  | .Pextsb d a => s!"extsb {d.toNat},{a.toNat}"
  | .Pextsh d a => s!"extsh {d.toNat},{a.toNat}"
  | .X op d a b => s!"{mnemonic op} {d.toNat},{a.toNat},{b.toNat}"

def text (c : Config) (code : Code) : Option String :=
  if c.platform = .diab then none
  else some (".text\n" ++ String.join (code.map (fun i => "\t" ++ instruction i ++ "\n")) ++ "\tblr\n")

def compile (c : Config) (f : Cminor.Function) : Option String := (Leaf.compile f).bind (text c)

end LCC.PowerPC.TargetPrinter
