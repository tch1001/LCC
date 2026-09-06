/-
  LCC — Lean C Compiler
  Port of CompCert `backend/Machregsnames.ml` / `.mli`.

  The OCaml implementation stores the inverse register-name mapping in a
  mutable hash table.  This port keeps the same observable behavior with a
  persistent association list, so it remains total and deterministic.
-/
import LCC.X86.Machregs

namespace LCC
namespace Machregsnames

/-! ## Register names -/

/-
  `Machregs.register_names` lists aliases in source order.  OCaml's
  `Hashtbl.add` places each new binding in front of older bindings, and
  `Hashtbl.find_opt` therefore returns the last alias listed for a register.
  Folding with cons preserves that behavior (`EAX` is selected over `RAX`, for
  example).
-/
def register_names : List (mreg × String) :=
  _root_.LCC.register_names.foldl
    (fun table entry => (entry.2, entry.1) :: table) []

/-- `Machregsnames.name_of_register`. -/
def name_of_register (r : mreg) : Option String :=
  (register_names.find? fun entry => entry.1 = r).map Prod.snd

/-- `Machregsnames.register_by_name`, with the case normalization performed by
    the underlying x86 `Machregs.register_by_name` lookup. -/
def register_by_name (s : String) : Option mreg :=
  _root_.LCC.register_by_name s.toUpper

end Machregsnames
end LCC
