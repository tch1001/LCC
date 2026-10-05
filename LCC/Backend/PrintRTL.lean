/-
  LCC — Lean C Compiler
  Port of `backend/PrintRTL.ml` (OCaml, unverified glue).

  The CompCert printer writes to an OCaml formatter.  This port is pure:
  printer functions return the emitted text, which lets the eventual driver
  decide whether to display it, save it, or compare it with `ccomp -drtl`.
-/
import LCC.Backend.RTL
import LCC.X86.PrintOp
import LCC.Backend.PrintAsmaux

namespace LCC
namespace PrintRTL

private def join (sep : String) : List String → String
  | [] => ""
  | [x] => x
  | x :: xs => x ++ sep ++ join sep xs

private def identText (id : Ident) : String :=
  "$" ++ toString id.toNat

private def quote (s : String) : String :=
  "\"" ++ s ++ "\""

/-- `PrintAST.name_of_chunk`. -/
private def name_of_chunk : MemoryChunk → String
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

/-- `PrintAST.name_of_external`. -/
private def name_of_external (atom : Ident → String) : ExternalFunction → String
  | .EF_external name _ => "extern " ++ quote name
  | .EF_builtin name _ => "builtin " ++ quote name
  | .EF_runtime name _ => "runtime " ++ quote name
  | .EF_vload chunk => "volatile load " ++ name_of_chunk chunk
  | .EF_vstore chunk => "volatile store " ++ name_of_chunk chunk
  | .EF_malloc => "malloc"
  | .EF_free => "free"
  | .EF_memcpy sz al =>
      s!"memcpy size {sz} align {al} "
  | .EF_annot _ text _ => "annot " ++ quote text
  | .EF_annot_val _ text _ => "annot_val " ++ quote text
  | .EF_inline_asm text _ _ => "inline_asm " ++ quote text
  | .EF_debug kind text _ =>
      s!"debug{kind.toNat} {quote (atom text)}"

private def builtin_arg {A : Type} (reg : A → String) (atom : Ident → String) :
    BuiltinArg A → String
  | .BA x => reg x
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
      s!"splitlong({builtin_arg reg atom hi}, {builtin_arg reg atom lo})"
  | .BA_addptr a1 a2 =>
      s!"addptr({builtin_arg reg atom a1}, {builtin_arg reg atom a2})"

private def builtin_args {A : Type} (reg : A → String) (atom : Ident → String)
    (args : List (BuiltinArg A)) : String :=
  join ", " (args.map (builtin_arg reg atom))

private def builtin_res {A : Type} (reg : A → String) (atom : Ident → String) :
    BuiltinRes A → String
  | .BR x => reg x
  | .BR_none => "_"
  | .BR_splitlong hi lo =>
      s!"splitlong({builtin_res reg atom hi}, {builtin_res reg atom lo})"

private def print_reg (r : LCC.reg) : String :=
  "x" ++ toString r.toNat

private def regs (rs : List LCC.reg) : String :=
  join ", " (rs.map print_reg)

private def ros (atom : Ident → String) : Sum LCC.reg Ident → String
  | .inl r => print_reg r
  | .inr id => quote (atom id)

private def print_succ (s : RTL.node) (defaultSucc : Nat) : String :=
  if s.toNat = defaultSucc then "" else "\tgoto " ++ toString s.toNat ++ "\n"

private def jump_cases (n : Nat) : List RTL.node → String
  | [] => ""
  | target :: rest =>
      s!"\t\tcase {n}: goto {target.toNat}\n" ++ jump_cases (n + 1) rest

private def print_instruction (atom : Ident → String) (pc : Nat) : RTL.Instruction → String
  | .Inop succ =>
      (if succ.toNat + 1 = pc then "nop\n" else "goto " ++ toString succ.toNat ++ "\n")
  | .Iop op args dest succ =>
      s!"{print_reg dest} = {PrintOp.print_operation print_reg atom (op, args)}\n" ++
        print_succ succ (pc - 1)
  | .Iload chunk addr args dest succ =>
      s!"{print_reg dest} = {name_of_chunk chunk}[{PrintOp.print_addressing print_reg atom (addr, args)}]\n" ++
        print_succ succ (pc - 1)
  | .Istore chunk addr args src succ =>
      s!"{name_of_chunk chunk}[{PrintOp.print_addressing print_reg atom (addr, args)}] = {print_reg src}\n" ++
        print_succ succ (pc - 1)
  | .Icall _ fn args dest succ =>
      s!"{print_reg dest} = {ros atom fn}({regs args})\n" ++
        print_succ succ (pc - 1)
  | .Itailcall _ fn args =>
      s!"tailcall {ros atom fn}({regs args})\n"
  | .Ibuiltin ef args result succ =>
      s!"{builtin_res print_reg atom result} = {name_of_external atom ef}({builtin_args print_reg atom args})\n" ++
        print_succ succ (pc - 1)
  | .Icond cond args ifso ifnot =>
      s!"if ({PrintOp.print_condition print_reg (cond, args)}) goto {ifso.toNat} else goto {ifnot.toNat}\n"
  | .Ijumptable arg table =>
      s!"jumptable ({print_reg arg})\n" ++ jump_cases 0 table
  | .Ireturn none => "return\n"
  | .Ireturn (some arg) => s!"return {print_reg arg}\n"

/-- `PrintRTL.print_function`, returning the exact textual RTL dump. -/
def print_function (atom : Ident → String) (id : Ident) (f : RTL.Function) : String :=
  let entries := List.mergeSort (PTree.elements f.fn_code)
    (fun a b => decide (b.1.toNat ≤ a.1.toNat))
  let body := entries.map (fun (pc, instr) =>
    let pc := pc.toNat
    s!"{String.ofList (List.replicate (5 - (toString pc).length) ' ')}{pc}:\t" ++
      print_instruction atom pc instr) |> join ""
  let first := entries.head?.map (fun p => p.1.toNat) |>.getD 0
  atom id ++ "(" ++ regs f.fn_params ++ ") {\n" ++
    print_succ f.fn_entrypoint first ++ body ++ "}\n\n"

/-- `PrintRTL.print_program`, omitting external functions and variables. -/
def print_program (atom : Ident → String) (prog : RTL.program) : String :=
  prog.prog_defs.foldl (fun out (id, gd) =>
    match gd with
    | .Gfun (.Internal f) => out ++ print_function atom id f
    | _ => out) ""

/-- Pure replacement for `PrintRTL.print_if`.

    The optional destination returns the filename together with the content;
    filesystem output remains the driver's responsibility.
-/
def print_if (destination : Option String) (passno : Int) (prog : RTL.program) :
    Option (String × String) :=
  destination.map (fun file => (file ++ "." ++ toString passno, print_program identText prog))

/-! Focused guards for the atom resolver threaded through RTL instructions. -/

section Tests

private def testPos (n : Nat) : Pos := Pos.ofNat n

private def testAtom (id : Ident) : String :=
  "sym" ++ toString id.toNat

#guard print_instruction testAtom 2
    (.Iop (.Oindirectsymbol (testPos 10)) [] (testPos 1) (testPos 1)) =
  "x1 = &sym10\n"

#guard print_instruction testAtom 2
    (.Iload .Mint32 (.Aglobal (testPos 11) 0) [] (testPos 1) (testPos 1)) =
  "x1 = int32[sym11 + 0]\n"

#guard print_instruction testAtom 2
    (.Ibuiltin (.EF_debug (testPos 1) (testPos 12) [])
      [.BA_addrglobal (testPos 13) 0] .BR_none (testPos 1)) =
  "_ = debug1 \"sym12\"(&sym13 + 0)\n"

private def directCallFunction : RTL.Function :=
  { fn_sig := signature_main
    fn_params := []
    fn_stacksize := 0
    fn_code :=
      PTree.set (testPos 2)
          (.Icall signature_main (.inr (testPos 14)) [] (testPos 1) (testPos 1))
        (PTree.set (testPos 1) (.Ireturn none) (PTree.empty _))
    fn_entrypoint := testPos 2 }

#guard print_function testAtom (testPos 15) directCallFunction =
  "sym15() {\n    2:\tx1 = \"sym14\"()\n    1:\treturn\n}\n\n"

end Tests

end PrintRTL
end LCC
