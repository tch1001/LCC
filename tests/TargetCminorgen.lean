import LCC.Target.CminorgenBackend
import LCC.Backend.RTLgenaux
import LCC.Backend.Selectionaux
import LCC.Backend.Inliningaux
import LCC.Backend.Linearizeaux
import LCC.Backend.Regalloc

open LCC LCC.Csharpminor LCC.Target.Cminorgen

#print axioms LCC.Target.Cminorgen.translProgram_built
#print axioms LCC.Target.Cminorgen.translFunction_iff
#print axioms LCC.Target.Cminorgen.symbols_preserved
#print axioms LCC.Target.Cminorgen.local_offset
#print axioms LCC.Target.Cminorgen.eval_local
#print axioms LCC.Target.Cminorgen.local_access
#print axioms LCC.Target.Cminorgen.locals_separated
#print axioms LCC.Target.Cminorgen.translProgram_correct
#print axioms LCC.Target.Cminorgen.compileFor_iff
#print axioms LCC.Target.Cminorgen.compileFor_simulation
#print axioms LCC.Target.Cminorgen.execute_compiled

private def cell : Ident := .xO .xH
private def address : Ident := .xI .xH

private def helpers : List (Ident × Globdef fundef Unit) :=
  (standard_builtin_table.filter fun entry => entry.1.startsWith "__compcert_i64_").zipIdx 4
    |>.map fun ((name, b), i) =>
      (Pos.ofNat i, .Gfun (.External (.EF_runtime name (standard_builtin_sig b))))

private def indirect (t : Target) : program :=
  let body := Stmt.Sseq (.Sstore .Mint32 (.Eaddrof cell) (.Econst (.Ointconst 42)))
    (.Sseq (.Sstore t.Mptr (.Eaddrof address) (.Eaddrof cell))
      (.Sreturn (some (.Eload .Mint32 (.Eload t.Mptr (.Eaddrof address))))))
  let main : Csharpminor.Function :=
    ⟨signature_main, [], [(address, t.pointerBytes), (cell, 4)], [], body⟩
  ⟨(.xH, .Gfun (.Internal main)) :: helpers, [.xH], .xH⟩

private def accepts (t : Target) (size : Int) : Bool :=
  match translFunction t ⟨signature_main, [], [(cell, size)], [], .Sskip⟩ with
  | .ok f => f.fn_stackspace == size
  | _ => false

private def lowered (t : Target) : Bool := Id.run do
  let p := indirect t
  let .ok (some (tr, n, _)) := execute t p (fun _ _ _ => none) 20 | return false
  let ok := match compileFor t Configuration.defaultConfig none p with
    | .ok _ => true
    | .error _ => false
  return tr == E0 && n == 42 && ok == (t == Target.built) &&
    accepts t 0xffffffff && accepts t 0x100000000 == t.ptr64 &&
    accepts t 0xffffffffffffffff == t.ptr64 && !(accepts t 0x10000000000000000)

#guard Target.all.all lowered
