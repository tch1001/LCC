import LCC.Target.Backend
import LCC.Backend.RTLgenaux
import LCC.Backend.Selectionaux
import LCC.Backend.Inliningaux
import LCC.Backend.Linearizeaux
import LCC.Backend.Regalloc

open LCC LCC.Cminor LCC.Target.Cminor

#print axioms LCC.Target.Cminor.compileFor_iff
#print axioms LCC.Target.Cminor.compileFor_unsupported
#print axioms LCC.Target.Cminor.compileFor_simulation
#print axioms LCC.Target.Cminor.compiled_behavior
#print axioms LCC.Target.Cminor.execute_compiled

-- Selection checks all 15 runtime declarations, even for constant main.
-- Materialize their real signatures from the common builtin table.
private def helpers : List (Ident × Globdef fundef Unit) :=
  (standard_builtin_table.filter fun entry => entry.1.startsWith "__compcert_i64_").zipIdx 2
    |>.map fun ((name, b), i) =>
      (Pos.ofNat i, .Gfun (.External (.EF_runtime name (standard_builtin_sig b))))

#guard helpers.length == 15

private def exampleProgram : program :=
  let body := Stmt.Sreturn (some (.Ebinop .Oadd (.Econst (.Ointconst 40))
    (.Econst (.Ointconst 2))))
  let main : LCC.Cminor.Function := ⟨signature_main, [], [], 0, body⟩
  ⟨(.xH, .Gfun (.Internal main)) :: helpers, [.xH], .xH⟩

private def cfg (t : Target) : Configuration.Config :=
  { Configuration.defaultConfig with
    arch := t.key.arch, model := t.key.model, system := t.key.system,
    abi := t.key.abi, isBigEndian := t.key.isBigEndian }

private def compiled (t : Target) (c : Configuration.Config) (name : Option String) : Bool :=
  match compileFor t c name exampleProgram with
  | .ok p => p.prog_main == .xH && !p.prog_defs.isEmpty
  | .error _ => false

private def checked (t : Target) : Bool := Id.run do
  let some (tr, n, _) := executeStandard t exampleProgram (fun _ _ _ => none) 2 | return false
  return tr == E0 && n == 42 &&
    compiled t (cfg t) (some t.name) == (t == Target.built) &&
    compiled t Configuration.defaultConfig none == (t == Target.built) &&
    compiled Target.built Configuration.defaultConfig (some t.name) == (t == Target.built)

#guard Target.all.all checked
#guard compiled Target.built Configuration.defaultConfig (some "amd64-linux")
#guard !(compiled Target.built Configuration.defaultConfig (some "unknown"))

-- The target check leaves the deployed backend's own validation intact.
#guard match compileFor Target.built Configuration.defaultConfig none
    { exampleProgram with prog_defs := exampleProgram.prog_defs.take 1 } with
  | .error e => e == [.MSG "__compcert_i64_dtos", .MSG ": missing or incorrect declaration"]
  | .ok _ => false
