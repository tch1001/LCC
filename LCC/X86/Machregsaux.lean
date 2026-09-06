/-
  LCC — Lean C Compiler
  Port of CompCert `x86/Machregsaux.ml` and `backend/Machregsnames.ml`
  (auxiliary functions on machine registers).

  UNVERIFIED GLUE, used by the register allocator and the assembly printer.
-/
import LCC.X86.Machregs

namespace LCC
namespace Machregsaux

/-- `Machregsaux.is_scratch_register`: x86 has no scratch registers. -/
def is_scratch_register (_r : String) : Bool := false

/-! ## `backend/Machregsnames.ml` -/

/-- `Machregsnames.register_names`: the inverse of `Machregs.register_names`
    (`LCC.register_names`, the Lean `Machregs` port lives directly in the
    `LCC` namespace).  The OCaml fills a hash table with `Hashtbl.add` in
    list order and reads it with `find_opt`, so for a register with several
    names (`RAX`/`EAX`) the *last* name in `Machregs.register_names` wins. -/
def register_names : List (mreg × String) :=
  _root_.LCC.register_names.foldl
    (fun table entry => (entry.2, entry.1) :: table) []

/-- `Machregsnames.name_of_register`. -/
def name_of_register (r : mreg) : Option String :=
  (register_names.find? fun entry => entry.1 = r).map Prod.snd

/-- `Machregsnames.register_by_name`: case-insensitive lookup. -/
def register_by_name (s : String) : Option mreg :=
  _root_.LCC.register_by_name s.toUpper

end Machregsaux
end LCC
