import LCC.Cparser.ElabLocalProof

namespace LCC.Cparser.ElabProof.LocalTests

#print axioms Elab.elab_int_specifier
#print axioms Elab.elab_base
#print axioms Elab.elab_decdef_one_int
#print axioms Elab.local_definition
#print axioms Elab.elab_initializer_int
#print axioms LocalScope.refresh
#print axioms LocalScope.rebind
#print axioms DirectInit.elaborates
#print axioms LocalScope.declare
#print axioms LocalScope.declare_nested

private def self (x : String) : init_expression :=
  .SINGLE_INIT (.BINARY .ADD (.VARIABLE x) (.CONSTANT (.CONST_INT "1")))

/-- The variable sees itself during initialization. This is an
    elaboration fact, distinct from a proof of a defined value. -/
example (x : String) (l m : loc) (st : Elab.ElabState) (inline : Bool) :
    let i : C.ident := ⟨x, st.gensym.next+1⟩
    let nested := Env.new_scope' st.gensym Env.empty
    ∃ d,
      StateT.run (Elab.elab_definition false true inline nested (localDecl x (self x) m l)) st =
        pure (([d], refined nested i), {st with gensym := ⟨i.stamp⟩}) ∧
      TypedStmt .empty (.DEFINITION (localDecl x (self x) m l))
        (.mk (.Sdecl d) (Elab.elab_loc l)) (Context.empty.push i) := by
  have lit : literal "1" = some 1 := by decide
  have init : DirectInit [⟨x, st.gensym.next + 1⟩] (self x) :=
    .single (.small (n := 3) (by simp [arithmetic, binaryOp, resolve, lit]) (by decide))
  obtain ⟨d, run, typed, _⟩ := (LocalScope.empty Env.empty).declare_nested x m l inline st
    (Bounded.empty _) (Nat.zero_le _) init
  exact ⟨d, run, typed⟩

private def exercise (init : init_expression) (expected : Option (Option Int32)) : Bool := Id.run do
  let l : loc := ⟨"local.c", 3⟩
  let d := localDecl "x" init l l
  let old : C.ident := ⟨"x", 5⟩
  let env := Env.new_scope' ⟨5⟩ (Env.add_ident Env.empty old .Storage_auto intTy)
  let .ok ((([decl], env'), post), _) := Diagnostics.Diag.run
    (StateT.run (Elab.elab_definition false true false env d) {gensym := ⟨5⟩}) {} | return false
  let .ok (i, _) := Env.lookup_ident env' "x" | return false
  let .ok _ := Env.find_ident env' old | return false
  let t := C.stmt.mk (.Sdecl decl) (Elab.elab_loc l)
  let src := (evalDecl [] d).map (fun ρ => sourceEnv ρ "x")
  let tgt := match CSemantics.evalStmt [] t with
    | some (.normal σ) => some (CSemantics.read σ i.stamp)
    | _ => none
  return post.gensym.next == 6 && i.stamp == 6 &&
    (checkStmt .empty (.DEFINITION d) t).isSome && src == expected && tgt == expected

#guard exercise .NO_INIT (some none)
#guard exercise (.SINGLE_INIT (.CONSTANT (.CONST_INT "010"))) (some (some 8))
#guard exercise (.SINGLE_INIT (.BINARY .MUL (.CONSTANT (.CONST_INT "6"))
  (.CONSTANT (.CONST_INT "7")))) (some (some 42))
#guard exercise (self "x") none
#guard exercise (.SINGLE_INIT (.QUESTION (.CONSTANT (.CONST_INT "0"))
  (.VARIABLE "x") (.CONSTANT (.CONST_INT "9")))) (some (some 9))

end LCC.Cparser.ElabProof.LocalTests
