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

private def ros (atom : Ident → String) : Sum mreg Ident → String
  | .inl r => reg r
  | .inr id => "\"" ++ atom id ++ "\""

private def jump_cases (n : Nat) : List Mach.label → String
  | [] => ""
  | target :: rest =>
      s!"\t\tcase {n}: goto {target.toNat}\n" ++ jump_cases (n + 1) rest

private def print_instruction (atom : Ident → String) : Mach.Instruction → String
  | .Mgetstack ofs ty dst => s!"\t{reg dst} = stack({I64.signed ofs}, {PrintAST.name_of_type ty})\n"
  | .Msetstack src ofs ty => s!"\tstack({I64.signed ofs}, {PrintAST.name_of_type ty}) = {reg src}\n"
  | .Mgetparam ofs ty dst => s!"\t{reg dst} = param({I64.signed ofs}, {PrintAST.name_of_type ty})\n"
  | .Mop op args res =>
      s!"\t{reg res} = {PrintOp.print_operation reg atom (op, args)}\n"
  | .Mload chunk addr args dst =>
      s!"\t{reg dst} = {PrintAST.name_of_chunk chunk}[{PrintOp.print_addressing reg atom (addr, args)}]\n"
  | .Mstore chunk addr args src =>
      s!"\t{PrintAST.name_of_chunk chunk}[{PrintOp.print_addressing reg atom (addr, args)}] = {reg src}\n"
  | .Mcall _ fn => s!"\tcall {ros atom fn}\n"
  | .Mtailcall _ fn => s!"\ttailcall {ros atom fn}\n"
  | .Mbuiltin ef args res =>
      s!"\t{PrintAST.print_builtin_res reg atom res} = {PrintAST.name_of_external atom ef}({PrintAST.print_builtin_args reg atom args})\n"
  | .Mlabel lbl => s!"{PrintAST.padNat 5 lbl.toNat}:"
  | .Mgoto lbl => s!"\tgoto {lbl.toNat}\n"
  | .Mcond cond args lbl =>
      s!"\tif ({PrintOp.print_condition reg (cond, args)}) goto {lbl.toNat}\n"
  | .Mjumptable arg table =>
      s!"\tjumptable ({reg arg})\n" ++ jump_cases 0 table
  | .Mreturn => "\treturn\n"

/-- `PrintMach.print_function`, returning the textual Mach dump. -/
def print_function (atom : Ident → String) (id : Ident) (f : Mach.Function) : String :=
  atom id ++ "() {\n" ++
    String.intercalate "" (f.fn_code.map (print_instruction atom)) ++ "}\n\n"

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

/-! ## Executable parity guards -/

private def parityAtom (id : Ident) : String := "sym" ++ toString id.toNat

private def parityFunction (code : Mach.code) : Mach.Function :=
  { fn_sig := signature_main
    fn_code := code
    fn_stacksize := 0
    fn_link_ofs := 0
    fn_retaddr_ofs := 0 }

#guard print_function parityAtom (Pos.ofNat 9)
    (parityFunction [.Mcall signature_main (.inr (Pos.ofNat 2)), .Mreturn]) =
  "sym9() {\n\tcall \"sym2\"\n\treturn\n}\n\n"

#guard print_function parityAtom (Pos.ofNat 9)
    (parityFunction
      [.Mop (.Oindirectsymbol (Pos.ofNat 2)) [] .AX,
       .Mload .Mint32 (.Aglobal (Pos.ofNat 3) 0) [] .BX,
       .Mbuiltin (.EF_debug (Pos.ofNat 4) (Pos.ofNat 5) [])
         [.BA_addrglobal (Pos.ofNat 6) 0] .BR_none,
       .Mtailcall signature_main (.inr (Pos.ofNat 7))]) =
  "sym9() {\n\tEAX = &sym2\n\tEBX = int32[sym3 + 0]\n\t_ = debug4 \"sym5\"(&sym6 + 0)\n\ttailcall \"sym7\"\n}\n\n"

end PrintMach
end LCC
