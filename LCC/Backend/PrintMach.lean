/-
  LCC — Lean C Compiler
  Port of `backend/PrintMach.ml` (OCaml, unverified glue).
-/
import LCC.Backend.Mach
import LCC.X86.PrintOp
import LCC.X86.Machregsaux
import LCC.Backend.PrintAST

namespace LCC
namespace PrintMach

private def identText (id : Ident) : String := "$" ++ toString id.toNat

private def reg (r : mreg) : String :=
  (Machregsaux.name_of_register r).getD "<unknown reg>"

private def regs (rs : List mreg) : String :=
  String.intercalate ", " (rs.map reg)

private def ros : Sum mreg Ident → String
  | .inl r => reg r
  | .inr id => "\"" ++ identText id ++ "\""

private def jump_cases (n : Nat) : List Mach.label → String
  | [] => ""
  | target :: rest =>
      s!"\t\tcase {n}: goto {target.toNat}\n" ++ jump_cases (n + 1) rest

private def print_instruction : Mach.Instruction → String
  | .Mgetstack ofs ty dst => s!"\t{reg dst} = stack({I64.signed ofs}, {PrintAST.name_of_type ty})\n"
  | .Msetstack src ofs ty => s!"\tstack({I64.signed ofs}, {PrintAST.name_of_type ty}) = {reg src}\n"
  | .Mgetparam ofs ty dst => s!"\t{reg dst} = param({I64.signed ofs}, {PrintAST.name_of_type ty})\n"
  | .Mop op args res =>
      s!"\t{reg res} = {PrintOp.print_operation reg identText (op, args)}\n"
  | .Mload chunk addr args dst =>
      s!"\t{reg dst} = {PrintAST.name_of_chunk chunk}[{PrintOp.print_addressing reg identText (addr, args)}]\n"
  | .Mstore chunk addr args src =>
      s!"\t{PrintAST.name_of_chunk chunk}[{PrintOp.print_addressing reg identText (addr, args)}] = {reg src}\n"
  | .Mcall _ fn => s!"\tcall {ros fn}\n"
  | .Mtailcall _ fn => s!"\ttailcall {ros fn}\n"
  | .Mbuiltin ef args res =>
      s!"\t{PrintAST.print_builtin_res reg identText res} = {PrintAST.name_of_external identText ef}({PrintAST.print_builtin_args reg identText args})\n"
  | .Mlabel lbl => s!"{PrintAST.padNat 5 lbl.toNat}:"
  | .Mgoto lbl => s!"\tgoto {lbl.toNat}\n"
  | .Mcond cond args lbl =>
      s!"\tif ({PrintOp.print_condition reg (cond, args)}) goto {lbl.toNat}\n"
  | .Mjumptable arg table =>
      s!"\tjumptable ({reg arg})\n" ++ jump_cases 0 table
  | .Mreturn => "\treturn\n"

/-- `PrintMach.print_function`, returning the textual Mach dump. -/
def print_function (atom : Ident → String) (id : Ident) (f : Mach.Function) : String :=
  atom id ++ "() {\n" ++ String.intercalate "" (f.fn_code.map print_instruction) ++ "}\n\n"

/-- `PrintMach.print_program`, omitting external functions and variables. -/
def print_program (atom : Ident → String) (prog : Mach.program) : String :=
  prog.prog_defs.foldl (fun out (id, gd) =>
    match gd with
    | .Gfun (.Internal f) => out ++ print_function atom id f
    | _ => out) ""

/-- Pure replacement for CompCert's file-writing `print_if`. -/
def print_if (destination : Option String) (prog : Mach.program) :
    Option (String × String) :=
  destination.map (fun file => (file, print_program identText prog))

end PrintMach
end LCC
