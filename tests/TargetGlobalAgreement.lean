import LCC.Target.GlobalAgreement
import LCC.Target.Source
import LCC.Driver.Clflags

open LCC LCC.Ctypes LCC.Csyntax

#print axioms Target.GlobalAgreement.of_match
#print axioms Target.GlobalAgreement.trans
#print axioms Target.SimplExpr.globals
#print axioms Target.SimplLocals.globals
#print axioms Target.Cshmgen.globals
#print axioms Target.Cminorgen.globals
#print axioms Target.SimplExpr.lower_globals
#print axioms Target.SimplExpr.lower_entry
#print axioms Target.Source.integer_layout
#print axioms Target.Source.selection_built
#print axioms Target.Source.select_pointer_signature
#print axioms Target.Source.select_pointer_lookup
#print axioms Target.Source.select_pointer_eval

local instance : SimplExpr.FreshIdentOracle where
  first_unused_ident _ := Pos.ofNat 128

private def a : Ident := .xO .xH
private def b : Ident := .xI .xH
private def c : Ident := .xO a
private def ptr := type.Tpointer type_int32s noattr

private def sample (t : Target) (n : LCC.Int32) (ret : type) (symbol : Ident) (ofs : Ptrofs) :
    Res Csyntax.program :=
  let p := Target.Source.selection t (.Eval (.Vint n) type_bool)
    (.Eaddrof (.Evar a type_int32s) ptr) (.Eaddrof (.Evar b type_int32s) ptr) ptr
  let value := expr.Evalof (.Ederef p type_int32s) type_int32s
  let entry : Csyntax.function := ⟨ret, cc_default, [], [], .Sreturn (some value)⟩
  make_program [] [(.xH, .Gfun (.Internal entry)),
    (a, .Gvar ⟨type_int32s, [.Init_int32 37], true, false⟩),
    (b, .Gvar ⟨type_int32s, [.Init_int32 42], false, false⟩),
    (c, .Gvar ⟨ptr, [.Init_addrof symbol ofs], false, true⟩)] [.xH,a,c] .xH

private def entryAgrees (t : Target) (p : Res Csyntax.program) (expected : Bool) : Bool := Id.run do
  let .ok prog := p | return false
  let .ok lowered := Target.SimplExpr.lower t prog | return false
  return (Target.sourceEntry t prog).isSome == expected &&
    (Target.Cminor.initial t lowered).isSome == expected

private def test (t : Target) : Bool := Id.run do
  let .ok p := sample t 0 type_int32s a 0 | return false
  let .ok q := sample t 1 type_int32s b 0 | return false
  let .ok (some (tr, x, _)) := Target.SimplExpr.execute t p (fun _ _ _ => none) 80
    | return false
  let .ok (some (tr', y, _)) := Target.SimplExpr.execute t q (fun _ _ _ => none) 80
    | return false
  return x == 42 && y == 37 && tr == E0 && tr' == E0 &&
    entryAgrees t (.ok p) true &&
    entryAgrees t (sample t 0 (.Tlong .Signed noattr) a 0) false &&
    entryAgrees t (sample t 0 type_int32s (.xO c) 0) false &&
    entryAgrees t (sample t 0 type_int32s a (POfs.repr 0x100000000)) t.ptr64

#guard Target.all.all test
