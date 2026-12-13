import LCC.Cparser.PackedStructsProof

namespace LCC.TransformAggregatesTest
open Cparser Cparser.Cutil

private def tag : C.ident := ⟨"packet", 500⟩
private def field (ik : C.ikind) : C.field := ⟨"count", .TInt ik [], none, false⟩

private def makeStruct (ik : C.ikind) (x : Int) (swapped : Int) : C.program :=
  [⟨.Gcompositedef .Struct tag [.Attr "packed" [.AInt 1, .AInt 0, .AInt swapped]]
      [field ik], no_loc⟩,
   ⟨.Gdecl ⟨.Storage_default, ⟨"data", 501⟩, .TStruct tag [],
     some (.Init_struct tag [(field ik, .Init_single (intconst x ik))])⟩, no_loc⟩]

private def literal (p : C.program) : Option Int :=
  match PackedStructs.program p with
  | [_, ⟨.Gdecl ⟨_, _, _, some (.Init_struct _
      [(_, .Init_single ⟨.EConst (.CInt x _ _), _⟩)])⟩, _⟩] => some x
  | _ => none

#guard literal (makeStruct .IUInt 0x12345678 1) == some 0x78563412
#guard literal (makeStruct .IUInt 0x12345678 0) == some 0x12345678
#guard literal (makeStruct .IUShort 0x1234 1) == some 0x3412
#guard literal (makeStruct .ILongLong (-2) 1) == some (-72057594037927937)

#print axioms PackedStructs.byteswapInt_encoding
#print axioms PackedStructs.swapped_read
#print axioms PackedStructs.transfDecl_swapped_member

end LCC.TransformAggregatesTest
