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

private def quote (s : String) : String := "\"" ++ s ++ "\""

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

/-- `PrintAST.print_builtin_arg`. -/
def print_builtin_arg {A : Type} (printer : A → String) (atom : Ident → String) :
    BuiltinArg A → String
  | .BA x => printer x
  | .BA_int n => s!"int {PrintAsmaux.coqint n}"
  | .BA_long n => s!"long {PrintAsmaux.coqint64 n}"
  | .BA_float f => s!"float {PrintAsmaux.float_F15 f}"
  | .BA_single f => s!"single {PrintAsmaux.single_F15 f}"
  | .BA_loadstack chunk ofs =>
      s!"{name_of_chunk chunk}[sp + {I64.signed ofs}]"
  | .BA_addrstack ofs => s!"sp + {I64.signed ofs}"
  | .BA_loadglobal chunk id ofs =>
      s!"{name_of_chunk chunk}[&{atom id} + {I64.signed ofs}]"
  | .BA_addrglobal id ofs => s!"&{atom id} + {I64.signed ofs}"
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

end PrintAST
end LCC
