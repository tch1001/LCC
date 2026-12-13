import LCC.Target.Initializers
import LCC.Target.SimplExprBackend
import LCC.Driver.Clflags

open LCC LCC.Ctypes LCC.Csyntax LCC.Initializers LCC.Target.Initializers

#print axioms Target.Layout.lookup_declared
#print axioms Target.Layout.lookup_built
#print axioms initBitfield_built
#print axioms bitfield_sized
#print axioms initRec_built
#print axioms translate_built
#print axioms translate_size
#print axioms translateFor_built
#print axioms translateFor_size
#print axioms translateFor_sound

local instance : SimplExpr.FreshIdentOracle where
  first_unused_ident _ := Pos.ofNat 128

private def tag : Ident := .xH
private def uTag : Ident := .xO .xH
private def symbol : Ident := .xI .xH
private def arrayId : Ident := .xO (.xO .xH)
private def ptr := type.Tpointer type_int32s noattr
private def arr := type.Tarray type_int32s 3 noattr
private def st := type.Tstruct tag noattr
private def unionTy := type.Tunion uTag noattr

private def fields : members :=
  [.Member_bitfield tag .I8 .Unsigned noattr 3 false,
   .Member_bitfield uTag .I8 .Unsigned noattr 5 false,
   .Member_plain symbol ptr, .Member_plain arrayId unionTy]

private def types : List composite_definition :=
  [.Composite uTag .Union [.Member_plain tag arr, .Member_plain uTag type_int32s] noattr,
   .Composite tag .Struct fields noattr]

private def scalar (n : LCC.Int32) := initializer.Init_single (.Eval (.Vint n) type_int32s)
private def three (x y z : LCC.Int32) : initializer :=
  .Init_array (.Init_cons (scalar x) (.Init_cons (scalar y) (.Init_cons (scalar z) .Init_nil)))

private def init : initializer :=
  let base := expr.Evalof (.Evar arrayId arr) arr
  let address := expr.Eaddrof (Eindex base (.Eval (.Vint 1) type_int32s) type_int32s) ptr
  .Init_struct (.Init_cons (scalar 3) (.Init_cons (scalar 9)
    (.Init_cons (.Init_single address) (.Init_cons (.Init_union tag (three 4 9 20)) .Init_nil))))

private def entry : Csyntax.function :=
  let obj := expr.Evalof (.Evar symbol st) st
  let addr := expr.Evalof (.Efield obj symbol ptr) ptr
  let x := expr.Evalof (.Ederef addr type_int32s) type_int32s
  let small := type.Tint .I8 .Signed noattr
  let a := expr.Evalof (.Efield obj tag small) small
  let b := expr.Evalof (.Efield obj uTag small) small
  ⟨type_int32s, cc_default, [], [],
    .Sreturn (some (.Ebinop .Oadd x (.Ebinop .Oadd a b type_int32s) type_int32s))⟩

private def test (t : Target) : Bool := Id.run do
  let .ok ce := t.layout types | return false
  let .ok data := translate ce st init | return false
  let .ok elements := translate ce arr (three 10 30 7) | return false
  let .error _ := translate ce (.Tarray type_int32s 2 noattr) (three 1 2 3) | return false
  let .error _ := translate ce (.Tstruct uTag noattr) init | return false
  let .error _ := translate ce unionTy (.Init_union symbol (scalar 1)) | return false
  let .ok p := make_program types [
      (.xH, .Gfun (.Internal entry)), (symbol, .Gvar ⟨st, data, false, false⟩),
      (arrayId, .Gvar ⟨arr, elements, false, false⟩)] [.xH] .xH | return false
  let raw := program_of_program p
  let some m := t.initMem raw | return false
  let some b := Genv.find_symbol (Genv.globalenv raw) symbol | return false
  let mem : Target.Memory t := ⟨m⟩
  let some (.int packed) := mem.load .Mint8unsigned b 0 | return false
  let some (.int element) := mem.load .Mint32 b (2 * (t.pointerBytes : Int) + 4) | return false
  let .ok (some (tr, n, _)) := Target.SimplExpr.execute t p (fun _ _ _ => none) 100
    | return false
  return tr == E0 && n == 42 && element == 9 &&
    packed == (if t.big_endian then 105 else 75) &&
    t.initListSize data == (if t.ptr64 then 32 else 20)

#guard Target.all.all test
