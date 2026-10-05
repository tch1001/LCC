/-
  LCC — Lean C Compiler
  Port of the reusable printer helpers from `common/PrintAST.ml`.

  These helpers are unverified driver glue.  They return strings instead of
  writing to an OCaml formatter, and accept the atom-name table explicitly.
-/
import LCC.Common.AST
import LCC.Common.Memdata
import LCC.Backend.PrintAsmaux

namespace LCC
namespace PrintAST

/-- `PrintAST.name_of_type`. -/
def name_of_type : Typ → String
  | .Tint => "int"
  | .Tfloat => "float"
  | .Tlong => "long"
  | .Tsingle => "single"
  | .Tany32 => "any32"
  | .Tany64 => "any64"

/-- `PrintAST.name_of_xtype`. -/
def name_of_xtype : Xtype → String
  | .Xbool => "bool"
  | .Xint8signed => "int8s"
  | .Xint8unsigned => "int8u"
  | .Xint16signed => "int16s"
  | .Xint16unsigned => "int16u"
  | .Xint => "int"
  | .Xfloat => "float"
  | .Xlong => "long"
  | .Xsingle => "single"
  | .Xany32 => "any32"
  | .Xany64 => "any64"
  | .Xptr => "ptr"
  | .Xvoid => "void"

/-- `PrintAST.name_of_chunk`. -/
def name_of_chunk : MemoryChunk → String
  | .Mbool => "bool"
  | .Mint8signed => "int8s"
  | .Mint8unsigned => "int8u"
  | .Mint16signed => "int16s"
  | .Mint16unsigned => "int16u"
  | .Mint32 => "int32"
  | .Mint64 => "int64"
  | .Mfloat32 => "float32"
  | .Mfloat64 => "float64"
  | .Many32 => "any32"
  | .Many64 => "any64"

private def decimal3 (n : Nat) : String :=
  let digits := Nat.toDigits 10 n
  String.ofList (List.replicate (3 - digits.length) '0' ++ digits)

/-- OCaml `Printf`'s `%S` escaping, applied to the UTF-8 bytes of a Lean
    string. -/
private def quote (s : String) : String :=
  let body := s.toUTF8.toList.foldl (fun (acc : String) byte =>
    let n := byte.toNat
    acc ++
      if n = '"'.toNat then "\\\""
      else if n = '\\'.toNat then "\\\\"
      else if n = '\n'.toNat then "\\n"
      else if n = '\t'.toNat then "\\t"
      else if n = '\r'.toNat then "\\r"
      else if n = 8 then "\\b"
      else if 0x20 ≤ n ∧ n ≤ 0x7e then (Char.ofNat n).toString
      else "\\" ++ decimal3 n) ""
  "\"" ++ body ++ "\""

/-- `PrintAST.name_of_external`. -/
def name_of_external (atom : Ident → String) : ExternalFunction → String
  | .EF_external name _ => "extern " ++ quote name
  | .EF_builtin name _ => "builtin " ++ quote name
  | .EF_runtime name _ => "runtime " ++ quote name
  | .EF_vload chunk => "volatile load " ++ name_of_chunk chunk
  | .EF_vstore chunk => "volatile store " ++ name_of_chunk chunk
  | .EF_malloc => "malloc"
  | .EF_free => "free"
  | .EF_memcpy sz al => s!"memcpy size {sz} align {al} "
  | .EF_annot _ text _ => "annot " ++ quote text
  | .EF_annot_val _ text _ => "annot_val " ++ quote text
  | .EF_inline_asm text _ _ => "inline_asm " ++ quote text
  | .EF_debug kind text _ => s!"debug{kind.toNat} {quote (atom text)}"

private def join (sep : String) : List String → String
  | [] => ""
  | [x] => x
  | x :: xs => x ++ sep ++ join sep xs

/-- The OCaml source sends `Ptrofs.int` through `camlint_of_coqint`.  Both
    extracted integer types are represented by `Z`, so the executable printer
    keeps the signed low 32 bits. -/
private def print_offset (ofs : Ptrofs) : String :=
  PrintAsmaux.coqint (BitVec.setWidth 32 ofs)

/-- `PrintAST.print_builtin_arg`. -/
def print_builtin_arg {A : Type} (printer : A → String) (atom : Ident → String) :
    BuiltinArg A → String
  | .BA x => printer x
  | .BA_int n => s!"int {PrintAsmaux.coqint n}"
  | .BA_long n => s!"long {PrintAsmaux.coqint64 n}"
  | .BA_float f => s!"float {PrintAsmaux.float_F15 f}"
  | .BA_single f => s!"single {PrintAsmaux.single_F15 f}"
  | .BA_loadstack chunk ofs =>
      s!"{name_of_chunk chunk}[sp + {print_offset ofs}]"
  | .BA_addrstack ofs => s!"sp + {print_offset ofs}"
  | .BA_loadglobal chunk id ofs =>
      s!"{name_of_chunk chunk}[&{atom id} + {print_offset ofs}]"
  | .BA_addrglobal id ofs => s!"&{atom id} + {print_offset ofs}"
  | .BA_splitlong hi lo =>
      s!"splitlong({print_builtin_arg printer atom hi}, {print_builtin_arg printer atom lo})"
  | .BA_addptr a1 a2 =>
      s!"addptr({print_builtin_arg printer atom a1}, {print_builtin_arg printer atom a2})"

/-- `PrintAST.print_builtin_args`. -/
def print_builtin_args {A : Type} (printer : A → String) (atom : Ident → String)
    (args : List (BuiltinArg A)) : String :=
  join ", " (args.map (print_builtin_arg printer atom))

/-- `PrintAST.print_builtin_res`. -/
def print_builtin_res {A : Type} (printer : A → String) (atom : Ident → String) :
    BuiltinRes A → String
  | .BR x => printer x
  | .BR_none => "_"
  | .BR_splitlong hi lo =>
      s!"splitlong({print_builtin_res printer atom hi}, {print_builtin_res printer atom lo})"

/-- Left-pad a decimal natural, matching OCaml `Printf`'s `%5d`. -/
def padNat (width n : Nat) : String :=
  let text := toString n
  String.ofList (List.replicate (width - text.length) ' ') ++ text

/-! ## Focused executable parity guards -/

private def parityAtom (id : Ident) : String := "sym" ++ toString id.toNat

#guard name_of_external parityAtom
    (.EF_inline_asm "line\n\"quoted\"\\tail\x01" signature_main []) =
  "inline_asm \"line\\n\\\"quoted\\\"\\\\tail\\001\""

#guard name_of_external parityAtom
    (.EF_external
      (String.ofList [Char.ofNat 0, Char.ofNat 8, Char.ofNat 12,
        Char.ofNat 13, Char.ofNat 9, Char.ofNat 127, Char.ofNat 0x00e9])
      signature_main) =
  "extern \"\\000\\b\\012\\r\\t\\127\\195\\169\""

#guard name_of_external parityAtom
    (.EF_debug (Pos.ofNat 7) (Pos.ofNat 9) []) =
  "debug7 \"sym9\""

#guard print_builtin_args (fun n : Nat => "r" ++ toString n) parityAtom
    ([.BA 3,
      .BA_int (0xffffffff : Int32),
      .BA_long (0xffffffffffffffff : Int64),
      .BA_loadstack .Mint16signed (0x00000000ffffffff : Ptrofs),
      .BA_addrstack (0x0000000100000001 : Ptrofs),
      .BA_loadglobal .Mint32 (Pos.ofNat 9) (0xffffffff00000001 : Ptrofs)] :
      List (BuiltinArg Nat)) =
  "r3, int -1, long -1, int16s[sp + -1], sp + 1, int32[&sym9 + 1]"

#guard print_builtin_arg (fun n : Nat => "r" ++ toString n) parityAtom
    (.BA_addptr
      (.BA_addrglobal (Pos.ofNat 4) (0x00000000ffffffff : Ptrofs))
      (.BA_splitlong (.BA 1) (.BA 2)) : BuiltinArg Nat) =
  "addptr(&sym4 + -1, splitlong(r1, r2))"

#guard print_builtin_res (fun n : Nat => "r" ++ toString n) parityAtom
    (.BR_splitlong (.BR 1) (.BR_splitlong .BR_none (.BR 2))) =
  "splitlong(r1, splitlong(_, r2))"

end PrintAST
end LCC
