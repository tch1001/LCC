/-
  LCC — Lean C Compiler
  Port of `backend/PrintLTL.ml` (OCaml, unverified glue).
-/
import LCC.Backend.LTL
import LCC.X86.PrintOp
import LCC.X86.Machregsaux
import LCC.Backend.PrintAST

namespace LCC
namespace PrintLTL

private def identText (id : Ident) : String := "$" ++ toString id.toNat

private def print_mreg (r : LCC.mreg) : String :=
  (Machregsaux.name_of_register r).getD "<unknown machreg>"

private def print_mregs (rs : List LCC.mreg) : String :=
  String.intercalate ", " (rs.map print_mreg)

private def print_slot (s : LCC.slot × Int × Typ) : String :=
  let (kind, ofs, ty) := s
  let prefixText := match kind with
    | .Local => "local"
    | .Incoming => "incoming"
    | .Outgoing => "outgoing"
  s!"{prefixText}({ofs},{PrintAST.name_of_type ty})"

private def print_loc : LCC.loc → String
  | .R r => print_mreg r
  | .S kind ofs ty => print_slot (kind, ofs, ty)

private def ros (atom : Ident → String) : Sum LCC.mreg Ident → String
  | .inl r => print_mreg r
  | .inr id => "\"" ++ atom id ++ "\""

private def print_succ (s : LTL.node) (defaultSucc : Nat) : String :=
  if s.toNat = defaultSucc then "" else s!"goto {s.toNat}"

private def jump_cases (n : Nat) : List LTL.node → String
  | [] => ""
  | target :: rest =>
      s!"\n\t\tcase {n}: goto {target.toNat}" ++ jump_cases (n + 1) rest

private def print_instruction (atom : Ident → String) (defaultSucc : Nat) :
    LTL.Instruction → String
  | .Lop op args res =>
      s!"{print_mreg res} = {PrintOp.print_operation print_mreg atom (op, args)}"
  | .Lload chunk addr args dst =>
      s!"{print_mreg dst} = {PrintAST.name_of_chunk chunk}[{PrintOp.print_addressing print_mreg atom (addr, args)}]"
  | .Lgetstack s ofs ty dst =>
      s!"{print_mreg dst} = {print_slot (s, ofs, ty)}"
  | .Lsetstack src s ofs ty =>
      s!"{print_slot (s, ofs, ty)} = {print_mreg src}"
  | .Lstore chunk addr args src =>
      s!"{PrintAST.name_of_chunk chunk}[{PrintOp.print_addressing print_mreg atom (addr, args)}] = {print_mreg src}"
  | .Lcall _ fn => s!"call {ros atom fn}"
  | .Ltailcall _ fn => s!"tailcall {ros atom fn}"
  | .Lbuiltin ef args res =>
      s!"{PrintAST.print_builtin_res print_mreg atom res} = {PrintAST.name_of_external atom ef}({PrintAST.print_builtin_args print_loc atom args})"
  | .Lbranch succ => print_succ succ defaultSucc
  | .Lcond cond args ifso ifnot =>
      s!"if ({PrintOp.print_condition print_mreg (cond, args)}) goto {ifso.toNat} else goto {ifnot.toNat}"
  | .Ljumptable arg table =>
      s!"jumptable ({print_mreg arg})" ++ jump_cases 0 table
  | .Lreturn => "return"

private def print_instructions (atom : Ident → String) (defaultSucc : Nat)
    (code : LTL.bblock) : String :=
  String.intercalate "; " (code.map (print_instruction atom defaultSucc))

private def print_block (atom : Ident → String) (pc : Nat) (code : LTL.bblock) : String :=
  s!"{PrintAST.padNat 5 pc}:\t{print_instructions atom (pc - 1) code}\n"

/-- `PrintLTL.print_function`, returning the textual LTL dump. -/
def print_function (atom : Ident → String) (id : Ident) (f : LTL.Function) : String :=
  let entries := List.mergeSort (PTree.elements f.fn_code)
    (fun a b => decide (b.1.toNat ≤ a.1.toNat))
  let blocks := String.intercalate ""
    (entries.map (fun (pc, code) => print_block atom pc.toNat code))
  let first := entries.head?.map (fun p => p.1.toNat) |>.getD 0
  atom id ++ "() {\n" ++ print_succ f.fn_entrypoint first ++ blocks ++ "}\n\n"

/-- `PrintLTL.print_program`, omitting external functions and variables. -/
def print_program (atom : Ident → String) (prog : LTL.program) : String :=
  prog.prog_defs.foldl (fun out (id, gd) =>
    match gd with
    | .Gfun (.Internal f) => out ++ print_function atom id f
    | _ => out) ""

/-- Pure replacement for CompCert's file-writing `print_if`. -/
def print_if (destination : Option String) (prog : LTL.program) :
    Option (String × String) :=
  destination.map (fun file => (file, print_program identText prog))

/-! ## Executable parity guards -/

private def parityAtom (id : Ident) : String := "sym" ++ toString id.toNat

private def parityFunction (code : LTL.bblock) : LTL.Function :=
  { fn_sig := signature_main
    fn_stacksize := 0
    fn_code := PTree.set (Pos.ofNat 7) code (PTree.empty _)
    fn_entrypoint := Pos.ofNat 7 }

#guard print_function parityAtom (Pos.ofNat 9)
    (parityFunction [.Lcall signature_main (.inr (Pos.ofNat 2)), .Lreturn]) =
  "sym9() {\n    7:\tcall \"sym2\"; return\n}\n\n"

#guard print_function parityAtom (Pos.ofNat 9)
    (parityFunction
      [.Lop (.Oindirectsymbol (Pos.ofNat 2)) [] .AX,
       .Lload .Mint32 (.Aglobal (Pos.ofNat 3) 0) [] .BX,
       .Lbuiltin (.EF_debug (Pos.ofNat 4) (Pos.ofNat 5) [])
         [.BA_addrglobal (Pos.ofNat 6) 0] .BR_none,
       .Lreturn]) =
  "sym9() {\n    7:\tEAX = &sym2; EBX = int32[sym3 + 0]; _ = debug4 \"sym5\"(&sym6 + 0); return\n}\n\n"

end PrintLTL
end LCC
