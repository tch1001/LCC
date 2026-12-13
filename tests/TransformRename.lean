import LCC.Cparser.RenameProof

namespace LCC.TransformRenameTest
open Cparser Cparser.Rename

private def locals : List C.decl :=
  [("x", 1), ("x__1", 2), ("x", 3), ("x", 4), ("", 5), ("_5", 6)].map
    fun (name, stamp) => .mk .Storage_auto ⟨name, stamp⟩ (.TInt .IInt []) none

private def result := decls_fuel 30 empty_env locals

#guard (result.1.map fun d => d.id.name) == ["x", "x__1", "x__2", "x__3", "_5", "_5__1"]
#guard (result.1.map fun d => d.id.stamp) == [1, 2, 3, 4, 5, 6]
#guard (result.1.map C.decl.id) == (locals.map fun d => lookup_id result.2 d.id)
#guard fresh_name "f" ["f", "f__1", "f__1", "f__2"] == "f__3"

#print axioms Rename.fresh_name_unused
#print axioms Rename.decls_safe
#print axioms Rename.decls_extend
#print axioms Rename.evalExp_after_locals
end LCC.TransformRenameTest
