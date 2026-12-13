import LCC.Target.SimplExprOps

open LCC LCC.Ctypes LCC.Target.Conversions LCC.Target.SimplExpr

#print axioms semCast_built
#print axioms boolVal_built
#print axioms cast_pointer
#print axioms pointer_truth
#print axioms pointer_to_bool
#print axioms long_pointer_branch
#print axioms volatile_pointer
#print axioms makeIf_built
#print axioms makeAssign_built
#print axioms translValof_built

private def ptr := type.Tpointer type_int32s noattr
private def vp := type.Tpointer type_int32s { noattr with attr_volatile := true }
private def probe := Clight.expr.Ecast
  (.Econst_long (I64.repr 0x100000000) (.Tlong .Unsigned noattr)) ptr

private def test (t : Target) : Bool := Id.run do
  let (m, b) := (Target.Memory.empty t).alloc 0 1
  let condition := makeIf t probe .Sbreak .Scontinue
  let x := Clight.expr.Evar .xH vp
  let .Sbuiltin _ (.EF_vload rd) _ _ := makeSet t .Full .xH x | return false
  let .Sbuiltin _ (.EF_vstore wr) _ _ := makeAssign t .Full x probe | return false
  let .Sset .. := makeSet t (.Bits .I32 .Signed 3 5) .xH x | return false
  let .Sassign .. := makeAssign t .Full (.Evar .xH ptr) probe | return false
  if rd != t.Mptr || wr != t.Mptr then return false
  let some true := boolVal (.ptr b (BitVec.ofNat _ 1)) ptr m | return false
  let none := boolVal (.ptr b (BitVec.ofNat _ 2)) ptr m | return false
  let some (.int n) := semCast (.ptr b (BitVec.ofNat _ 0)) ptr type_bool m | return false
  let none := semCast (.ptr b (BitVec.ofNat _ 2)) ptr type_bool m | return false
  if n != I32.one then return false
  return match condition with
    | .Sbreak => t.ptr64
    | .Scontinue => !t.ptr64
    | _ => false

#guard Target.all.all test
