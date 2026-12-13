import LCC.Cparser.ElabGroupProof
import LCC.Cparser.Parse

namespace LCC.Cparser.ElabProof.GroupTests

#print axioms elab_enter_decdef_auto
#print axioms FreshNames.nested
#print axioms DirectGroup.elaborates
#print axioms DirectGroup.nested

private def sample (l : loc) : List init_name :=
  [.Init_name (.Name "x" .JUSTBASE [] l) (.SINGLE_INIT (.CONSTANT (.CONST_INT "3"))),
   .Init_name (.Name "y" .JUSTBASE [] l)
     (.SINGLE_INIT (.BINARY .ADD (.VARIABLE "x") (.CONSTANT (.CONST_INT "4")))),
   .Init_name (.Name "z" .JUSTBASE [] l) .NO_INIT]

private theorem grouped (l : loc) (g : Nat) : DirectGroup [] g (sample l) := by
  have three : literal "3" = some 3 := by decide
  have four : literal "4" = some 4 := by decide
  exact .cons (.single (.small (n := 1) (by simp [arithmetic, three]) (by decide)))
    (.cons (.single (.small (n := 3) (by simp [arithmetic, resolve, binaryOp, four]) (by decide)))
      (.cons .uninitialized .nil))

example (l : loc) (st : Elab.ElabState) (inline : Bool) :
    ∃ ds env',
      StateT.run (Elab.elab_definition false true inline Env.empty (groupDecl (sample l) l)) st =
        pure ((ds, env'), {st with gensym := ⟨st.gensym.next + 3⟩}) := by
  have fresh : FreshNames Env.empty (sample l) := by
    intro x _
    exact Bounded.fresh_scope (Bounded.empty ⟨0⟩) x
  have unique : ((sample l).map spelling).Nodup := by
    simp [sample, spelling]
  obtain ⟨ds, env', _, run, _⟩ := (grouped l st.gensym.next).elaborates inline l st
    (LocalScope.empty Env.empty) (Nat.zero_le _) fresh unique (by simp [sample])
  exact ⟨ds, env', run⟩

private def check (declaration : String) (expected : List (String × Nat × Option Int32)) :
    Bool := Id.run do
  let .ok src := Parse.parse_string "group.c" ("int main(void) { " ++ declaration ++ " }")
    | return false
  let some [.DEFINITION d] := sourceBody src | return false
  let .ok (((ds, _), st), _) := Diagnostics.Diag.run
      (StateT.run (Elab.elab_definition false true false Env.empty d) {}) {} | return false
  let ts := ds.map (declareAt ⟨"group.c", 1⟩)
  let some (.normal store) := CSemantics.evalBlock [] ts | return false
  let observed := ds.map fun decl =>
    (decl.id.name, decl.id.stamp, CSemantics.read store decl.id.stamp)
  return observed == expected && st.gensym.next == expected.length &&
    (checkBlock .empty (expandDecls [.DEFINITION d]) ts).isSome

#guard check "int x = 3, y = x + 4, z;" [("x", 1, some 3), ("y", 2, some 7), ("z", 3, none)]
#guard check "int x, y, z = 010;" [("x", 1, none), ("y", 2, none), ("z", 3, some 8)]
#guard check "int a = 2, b = a + 1, c = a * b;" [("a", 1, some 2), ("b", 2, some 3),
  ("c", 3, some 6)]

end LCC.Cparser.ElabProof.GroupTests
