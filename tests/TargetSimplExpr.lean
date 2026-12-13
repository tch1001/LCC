import LCC.Target.SimplExprBackend
import LCC.Backend.RTLgenaux
import LCC.Backend.Selectionaux
import LCC.Backend.Inliningaux
import LCC.Backend.Linearizeaux
import LCC.Backend.Regalloc

open LCC LCC.Ctypes LCC.Target.SimplExpr

#print axioms translExpr_built
#print axioms translStmt_built
#print axioms translProgram_built
#print axioms type_preserved
#print axioms function_layout
#print axioms symbols_preserved
#print axioms function_ptr_preserved
#print axioms translProgram_correct
#print axioms lower_forward
#print axioms lower_backward
#print axioms execute_sound
#print axioms execute_source
#print axioms execute_safe
#print axioms compileFor_iff
#print axioms compileFor_unsupported
#print axioms compileFor_simulation
#print axioms execute_compiled

private def ty : Xtype → type
  | .Xint => type_int32s
  | .Xlong => .Tlong .Unsigned noattr
  | .Xsingle => .Tfloat .F32 noattr
  | .Xfloat => .Tfloat .F64 noattr
  | _ => .Tvoid

private def helpers : List (Ident × Globdef Csyntax.fundef type) :=
  (standard_builtin_table.filter fun entry => entry.1.startsWith "__compcert_i64_").zipIdx 4
    |>.map fun ((name, b), i) =>
      let sg := standard_builtin_sig b
      (Pos.ofNat i, .Gfun (.External (.EF_runtime name sg)
        (sg.sig_args.map ty) (ty sg.sig_res) sg.sig_cc))

local instance : SimplExpr.FreshIdentOracle where
  first_unused_ident _ := Pos.ofNat 128

private def cell : Ident := .xO .xH
private def ptr := type.Tpointer type_int32s noattr

/-- int x = 37; return (int*)0x100000000ULL ? (x += 5) : x; -/
private def sample : Res Csyntax.program :=
  let x := Csyntax.expr.Evar cell type_int32s
  let cond := Csyntax.expr.Ecast
    (.Eval (.Vlong (I64.repr 0x100000000)) (.Tlong .Unsigned noattr)) ptr
  let inc := Csyntax.expr.Eassignop .Oadd x (.Eval (.Vint 5) type_int32s) type_int32s type_int32s
  let value := Csyntax.expr.Econdition cond inc (.Evalof x type_int32s) type_int32s
  let body := Csyntax.statement.Ssequence
    (.Sdo (.Eassign x (.Eval (.Vint 37) type_int32s) type_int32s)) (.Sreturn (some value))
  let entry : Csyntax.function := ⟨type_int32s, cc_default, [], [(cell, type_int32s)], body⟩
  make_program [] ((.xH, .Gfun (.Internal entry)) :: helpers) [.xH] .xH

private def test (t : Target) : Bool := Id.run do
  let .ok p := sample | return false
  let .ok (some (tr, n, _)) := execute t p (fun _ _ _ => none) 100 | return false
  let .ok none := execute t p (fun _ _ _ => none) 0 | return false
  let .error _ := compileFor t Configuration.defaultConfig (some "riscv32-linux") p | return false
  let ok := match compileFor t Configuration.defaultConfig none p with
    | .ok _ => true
    | .error _ => false
  return tr == E0 && n == (if t.ptr64 then 42 else 37) && ok == (t == Target.built)

#guard Target.all.all test
