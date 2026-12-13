import LCC.Target.CshmgenAccess

open LCC LCC.Ctypes LCC.Target.Cshmgen

#print axioms LCC.Target.Layout.layout_built
#print axioms LCC.Target.Layout.copyAlign_allowed
#print axioms firstBit_in_range
#print axioms pointer_load
#print axioms pointer_store
#print axioms pointer_integer_cast
#print axioms integer_pointer_cast
#print axioms makeField_built
#print axioms makeStore_built
#print axioms translBinop_built
#print axioms translUnop_built

private def ptrTy := type.Tpointer type_int32s noattr
private def defs : List composite_definition :=
  [.Composite .xH .Struct [.Member_plain .xH (.Tint .I8 .Unsigned noattr),
    .Member_plain (.xO .xH) ptrTy] noattr]

private def test (t : Target) : Bool := Id.run do
  let .ok l := t.layout defs | return false
  let x := Csharpminor.Expr.Evar .xH
  let .ok n := checkedSize l ptrTy | return false
  let .ok a := checkedAlign l ptrTy | return false
  let .ok (.Eload chunk _) := makeLoad t x ptrTy .Full | return false
  let .ok (.Sstore chunk' _ _) := makeStore l x ptrTy .Full x | return false
  let .ok (.Ebinop op _ _) := addPtrInt l ptrTy .Signed x x | return false
  let .ok (.Ebinop op' _ c, .Full) := makeField l (.Tstruct .xH noattr) (.xO .xH) x
    | return false
  let .error _ := makeField l (.Tstruct .xH noattr) (.xI .xH) x | return false
  let .error _ := checkedSize l (.Tstruct (.xO .xH) noattr) | return false
  let .error _ := extractBits t .I32 .Signed 29 4 x | return false
  if n != t.pointerBytes || a != n || chunk != t.Mptr || chunk' != t.Mptr ||
    firstBit t .I32 3 5 != (if t.big_endian then 24 else 3) then return false
  return match op, op', c, makeCast t ptrTy type_int32s x with
    | .Oadd, .Oadd, .Econst (.Ointconst y), .ok (.Evar _) =>
        !t.ptr64 && y == I32.repr 4
    | .Oaddl, .Oaddl, .Econst (.Olongconst y), .ok (.Eunop .Ointoflong _) =>
        t.ptr64 && y == I64.repr 8
    | _, _, _, _ => false

#guard Target.all.all test
