import LCC.Cparser.PackedStructsProof
import LCC.Cparser.StructPassingProof
import LCC.Cparser.StructLoadProof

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

private def base : C.exp := ⟨.EVar ⟨"src", 625⟩, StructPassing.ucharptr⟩

#guard (StructPassing.loadWords base 0 0 1).length = 0
#guard (StructPassing.loadWords base 4 3 1).length = 0
#guard (StructPassing.loadWords base 0 1024 4).length = 256
#guard (StructPassing.loadWords base 0 1025 4).length = 257
#guard (StructPassing.loadWords base 0 1025 4).getLast? ==
  some (StructPassing.loadWord base 1024 1 4)
#guard (StructPassing.loadWords base 8 1035 2).getLast? ==
  some (StructPassing.loadWord base 1032 3 2)

/-- Exercise the real program traversal and compare a prototype with the
    emitted arguments for a 1025-byte lvalue. -/
private def largeSplit : Option (Nat × Nat) := do
  let valueType := C.typ.TStruct tag []
  let param : C.ident := ⟨"p", 503⟩
  let proc : C.ident := ⟨"consume", 504⟩
  let fn := C.typ.TFun (.TVoid []) (some [(param, valueType)]) false []
  let arg : C.exp := ⟨.EVar param, valueType⟩
  let call : C.exp := ⟨.ECall ⟨.EVar proc, fn⟩ [arg], .TVoid []⟩
  let entry : C.fundef := { (default : C.fundef) with
    fd_name := ⟨"writer", 505⟩
    fd_ret := .TVoid []
    fd_locals := [⟨.Storage_auto, param, valueType, none⟩]
    fd_body := ⟨.Sdo call, no_loc⟩ }
  let p : C.program :=
    [⟨.Gcompositedef .Struct tag []
        [⟨"data", .TArray (.TInt .IUChar []) (some 1025) [], none, false⟩], no_loc⟩,
     ⟨.Gdecl ⟨.Storage_extern, proc, fn, none⟩, no_loc⟩,
     ⟨.Gfundef entry, no_loc⟩]
  let [_, ⟨.Gdecl d, _⟩, ⟨.Gfundef writer, _⟩] :=
    StructPassing.programWithConfig {structPassingStyle := .SP_split_args} p | none
  let .TFun _ (some params) _ _ := d.ty | none
  let .Sdo ⟨.EBinop .Ocomma _ ⟨.ECall _ args, _⟩ _, _⟩ := writer.fd_body.sdesc | none
  return (params.length, args.length)

#guard largeSplit == some (257, 257)

#print axioms StructPassing.loadWords_spec
#print axioms StructPassing.loadWords_classified
#print axioms StructPassing.loadWords_coverage
#print axioms StructPassing.word_join
#print axioms StructPassing.loadWord_correct
#print axioms StructPassing.loadWords_byte
end LCC.TransformAggregatesTest
