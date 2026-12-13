import LCC.Target.CshmgenBackend
import LCC.Backend.RTLgenaux
import LCC.Backend.Selectionaux
import LCC.Backend.Inliningaux
import LCC.Backend.Linearizeaux
import LCC.Backend.Regalloc

open LCC LCC.Ctypes LCC.Target.Cshmgen

#print axioms translExpr_built
#print axioms translStatement_built
#print axioms translProgram_built
#print axioms sig_preserved
#print axioms symbols_preserved
#print axioms translProgram_correct
#print axioms execute_sound
#print axioms compileFor_iff
#print axioms compileFor_simulation
#print axioms execute_compiled

private def tag : Ident := .xH
private def agg : Ident := .xO .xH
private def cell : Ident := .xI .xH
private def ptr := type.Tpointer type_int32s noattr
private def aggregate := type.Tstruct tag noattr
private def types : List composite_definition :=
  [.Composite tag .Struct [.Member_plain .xH (.Tint .I8 .Unsigned noattr),
    .Member_plain agg ptr] noattr]

private def ty : Xtype → type
  | .Xint => type_int32s
  | .Xlong => .Tlong .Unsigned noattr
  | .Xsingle => .Tfloat .F32 noattr
  | .Xfloat => .Tfloat .F64 noattr
  | _ => .Tvoid

private def helpers : List (Ident × Globdef Clight.fundef type) :=
  (standard_builtin_table.filter fun entry => entry.1.startsWith "__compcert_i64_").zipIdx 4
    |>.map fun ((name, b), i) =>
      let sg := standard_builtin_sig b
      (Pos.ofNat i, .Gfun (.External (.EF_runtime name sg)
        (sg.sig_args.map ty) (ty sg.sig_res) sg.sig_cc))

private def sample (t : Target) : Res Clight.program :=
  let value := Clight.expr.Evar cell type_int32s
  let pointer := Clight.expr.Efield (.Evar agg aggregate) agg ptr
  let width := Clight.expr.Esizeof aggregate (ty t.Xsize_t)
  let body := Clight.statement.Ssequence (.Sassign pointer (.Eaddrof value ptr))
    (.Ssequence (.Sassign value width) (.Sreturn (some (.Ederef pointer type_int32s))))
  let entry : Clight.function := ⟨type_int32s, cc_default, [],
    [(agg, aggregate), (cell, type_int32s)], [], body⟩
  make_program types ((.xH, .Gfun (.Internal entry)) :: helpers) [.xH] .xH

private def test (t : Target) : Bool := Id.run do
  let .ok p := sample t | return false
  let .ok (some (tr, n, _)) := execute t p (fun _ _ _ => none) 35 | return false
  let .ok ce := t.layout types | return false
  let .ok _ := translFundef ce .xH (.External .EF_malloc [ty t.Xsize_t] ptr cc_default)
    | return false
  let other := if t.ptr64 then Xtype.Xint else Xtype.Xlong
  let .error _ := translFundef ce .xH (.External .EF_malloc [ty other] ptr cc_default)
    | return false
  let .error _ := translDefs t (types ++ types) p | return false
  let ok := match compileFor t Configuration.defaultConfig none p with
    | .ok _ => true
    | .error _ => false
  return tr == E0 && n == (if t.ptr64 then 16 else 8) && ok == (t == Target.built)

#guard Target.all.all test
