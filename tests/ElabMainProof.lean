import LCC.Cparser.ElabMainProof
import LCC.Driver.FrontendHook

namespace LCC.Cparser.ElabProof.Main.Tests

#print axioms Elab.elab_fundef_name_int_void
#print axioms Elab.definitionStep
#print axioms Elab.fundefStep
#print axioms Elab.fuelStep
#print axioms Elab.StableBody.funbodyStep
#print axioms Fresh.empty
#print axioms elaborate

/-- An entire definition with arbitrary source locations, without a
    supplied target, successful-run premise or supplied validation. -/
example (nm param block l : loc) :
    ∃ e post ts,
      StateT.run (Elab.elab_definition false false false Env.empty
        (source nm param block l [.RETURN (some (.CONSTANT (.CONST_INT "42"))) l])) {} =
      pure (([], e), post) ∧
      post.top_declarations = [target 1 block l ts, array 3 l] ∧
      TypedProgram [source nm param block l [.RETURN (some (.CONSTANT (.CONST_INT "42"))) l]]
        [target 1 block l ts] := by
  have body : DirectBody [] [.RETURN (some (.CONSTANT (.CONST_INT "42"))) l] 1 :=
    .cons (.ret (.small (n := 1) (by decide) (by decide))) .nil
  obtain ⟨e, st', ts, run, out, _, typed, _⟩ :=
    elaborate Fresh.empty nm param block l {} rfl rfl rfl body (by omega)
  exact ⟨e, st', ts, run, out, typed⟩

/-- Also check the actual parser, real builtins, both emitted globals,
    and the final cleaned file, including with debug callbacks enabled. -/
private def inspect (body : String) (expected : Int32) (debug := false) : Bool := Id.run do
  let .ok [d] := Parse.parse_string "main.c" ("int main(void) { " ++ body ++ " }")
    | return false
  let (initial, gensym) := Driver.FrontendHook.initialEnvironment
  let env := Env.initial initial
  let st : Elab.ElabState := { initial, gensym, debugEnabled := debug }
  let .ok ((([], _), post), _) := Diagnostics.Diag.run
    (StateT.run (Elab.elab_definition false false false env d) st) {} | return false
  let [fn, hidden] := post.top_declarations | return false
  let .Gfundef f := fn.gdesc | return false
  let .Gdecl decl := hidden.gdesc | return false
  let .ok ((p, _), _) := Diagnostics.Diag.run (StateT.run (Elab.elab_file [d]) st) {} | return false
  return post.gensym.next == gensym.next + 3 && f.fd_name.name == "main" &&
    f.fd_name.stamp == gensym.next + 1 && decl.id.name == "__func__" &&
    decl.id.stamp == gensym.next + 3 && validate [d] [fn] && validate [d] p &&
    evalProgram [d] == some expected && CSemantics.evalProgram [fn] == some expected &&
    CSemantics.evalProgram p == some expected

#guard inspect "" 0
#guard inspect "return 42;" 42
#guard inspect "if (0) { return 7; } else { return 2 * 3; }" 6 true
#guard inspect "1 + 2; if (1) return (int) 0xff;" 255
#guard inspect "if (0) { return 1 / 0; }" 0 true
#guard inspect "if (5 > 4) { if (3 > 1) return 010; } return -1;" 8

end LCC.Cparser.ElabProof.Main.Tests
