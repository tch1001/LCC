/- Whole-program entry for a closed PowerPC integer main. -/
import LCC.PowerPC.Encoding

namespace LCC.PowerPC.Main

def functionOnly (d : Ident × Globdef Cminor.fundef Unit) : Bool :=
  match d.2 with
  | .Gfun _ => true
  | .Gvar _ => false

/-- No data sections, no references from main to any other definition.
    Symbol resolution and signature validation use the same operations
    as Cminor.InitialState. -/
def compile (p : Cminor.program) : Option (List Byte) :=
  if p.prog_defs.all functionOnly then
    let ge := Genv.globalenv p
    match Genv.find_symbol ge p.prog_main with
    | none => none
    | some b =>
      match Genv.find_funct_ptr ge b with
      | some (.Internal f) =>
        if f.fn_sig = signature_main ∧ f.fn_params = [] then Encoding.compileBytes f
        else none
      | _ => none
  else none

end LCC.PowerPC.Main
