import LCC.Target.Constval

open LCC LCC.Ctypes LCC.Csyntax LCC.Target.Initializers

#print axioms Target.Coperations.unary_built
#print axioms Target.Coperations.binary_built
#print axioms Target.Coperations.pointer_add
#print axioms Target.Coperations.different_blocks
#print axioms constval_built
#print axioms constvalCast_built
#print axioms single_built
#print axioms single_size

private def tag : Ident := .xH
private def symbol : Ident := .xO .xH
private def memberId : Ident := .xI .xH
private def ptr := type.Tpointer type_int32s noattr
private def structTy := type.Tstruct tag noattr
private def elems : members := [.Member_plain .xH type_int32s, .Member_plain memberId ptr]
private def addr := expr.Eaddrof (.Efield (.Evar symbol structTy) memberId ptr)
  (.Tpointer ptr noattr)
private def origin := expr.Eaddrof (.Evar symbol structTy) (.Tpointer structTy noattr)
private def other := expr.Eaddrof (.Evar memberId structTy) (.Tpointer structTy noattr)

private def test (t : Target) : Bool := Id.run do
  let .ok l := t.layout [.Composite tag .Struct elems noattr] | return false
  let sizeTy := if t.ptr64 then type.Tlong .Signed noattr else type_int32s
  let .ok (.Init_addrof sym off) := single l (.Tpointer ptr noattr) addr | return false
  let advance := expr.Ebinop .Oadd origin (.Eval (.Vint 3) type_int32s) (typeof origin)
  let .ok (.ptr _ d) := constval l advance | return false
  let .ok n := constval l (.Ebinop .Osub advance origin sizeTy) | return false
  let .error _ := constval l (.Ebinop .Osub advance other sizeTy) | return false
  let .error _ := constval l (.Ebinop .Odiv (.Eval (.Vint 4) type_int32s)
    (.Eval (.Vint 0) type_int32s) type_int32s) | return false
  let .ok (.ptr _ large) := constval l (.Ebinop .Oadd origin
    (.Eval (.Vlong (I64.repr 0x100000000)) (.Tlong .Unsigned noattr)) (typeof origin))
    | return false
  return sym == symbol && off.toNat == t.pointerBytes && d.toNat == t.pointerBytes * 6 &&
    n == Target.Coperations.ptrInt t 3 && large.toNat == (if t.ptr64 then 0x1000000000 else 0)

#guard Target.all.all test
