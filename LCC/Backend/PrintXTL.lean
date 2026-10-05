/-
  LCC — Lean C Compiler
  Port of `backend/PrintXTL.ml` (OCaml, unverified diagnostic glue).

  The OCaml printer writes to a mutable formatter and consults two mutable
  references for allocation and liveness information.  This port keeps the
  same text format while making those inputs and `Camlcoq.extern_atom`
  explicit and returning a `String`.
-/
import LCC.Backend.XTL
import LCC.X86.PrintOp
import LCC.X86.Machregsaux
import LCC.Backend.PrintAST

namespace LCC
namespace PrintXTL

open XTL

private def identText (id : Ident) : String := "$" ++ toString id.toNat

/-- `PrintXTL.short_name_of_type`. -/
def short_name_of_type : Typ → Char
  | .Tint => 'i'
  | .Tfloat => 'f'
  | .Tlong => 'l'
  | .Tsingle => 's'
  | .Tany32 => 'w'
  | .Tany64 => 'd'

private def charText (c : Char) : String := String.ofList [c]

private def print_mreg (r : LCC.mreg) : String :=
  (Machregsaux.name_of_register r).getD "<unknown machreg>"

/-- `PrintXTL.loc`. -/
def loc : LCC.loc → String
  | .R r => print_mreg r
  | .S .Local ofs ty => s!"L{charText (short_name_of_type ty)}{ofs}"
  | .S .Incoming ofs ty => s!"I{charText (short_name_of_type ty)}{ofs}"
  | .S .Outgoing ofs ty => s!"O{charText (short_name_of_type ty)}{ofs}"

private abbrev Allocation := XTL.var → LCC.loc

private def render_reg (alloc : Option Allocation) (r : reg) (ty : Typ) : String :=
  let name := "x" ++ toString r.toNat
  match alloc with
  | none => name
  | some allocation => name ++ "{" ++ loc (allocation (.V r ty)) ++ "}"

private def render_var (alloc : Option Allocation) : XTL.var → String
  | .V r ty => render_reg alloc r ty
  | .L l => loc l

/-- Render a variable without allocation information, as used by allocator
    diagnostics and by the source-level `PrintXTL.var` API. -/
def var (v : XTL.var) : String := render_var none v

/-- Render a variable with optional register-allocation information. -/
def var_with_alloc (alloc : Option Allocation) (v : XTL.var) : String :=
  render_var alloc v

private def vars (alloc : Option Allocation) (vs : List XTL.var) : String :=
  String.intercalate ", " (vs.map (render_var alloc))

private def ros (atom : Ident → String) (alloc : Option Allocation) :
    Sum XTL.var Ident → String
  | .inl v => render_var alloc v
  | .inr id => "\"" ++ atom id ++ "\""

private def liveset (lv : XTL.VSet) : String :=
  let names := lv.elements.foldl (fun out v =>
    match v with
    | .V r _ => out ++ " x" ++ toString r.toNat
    | .L _ => out) ""
  "{" ++ names ++ " }"

private def print_succ (s : XTL.node) (defaultSucc : Nat) : String :=
  if s.toNat = defaultSucc then "" else s!"goto {s.toNat}"

private def jump_cases (n : Nat) : List XTL.node → String
  | [] => ""
  | target :: rest =>
      s!"\n\t\tcase {n}: goto {target.toNat}" ++ jump_cases (n + 1) rest

private def print_instruction (atom : Ident → String)
    (alloc : Option Allocation) (defaultSucc : Nat) : XTL.Instruction → String
  | .Xmove src dst => s!"{render_var alloc dst} = {render_var alloc src}"
  | .Xreload src dst => s!"{render_var alloc dst} =r {render_var alloc src}"
  | .Xspill src dst => s!"{render_var alloc dst} =s {render_var alloc src}"
  | .Xparmove srcs dsts itmp ftmp =>
      s!"({vars alloc dsts}) = ({vars alloc srcs}) using " ++
        s!"{render_var alloc itmp}, {render_var alloc ftmp}"
  | .Xop op args res =>
      s!"{render_var alloc res} = {PrintOp.print_operation (render_var alloc) atom (op, args)}"
  | .Xload chunk addr args dst =>
      s!"{render_var alloc dst} = {PrintAST.name_of_chunk chunk}[{PrintOp.print_addressing (render_var alloc) atom (addr, args)}]"
  | .Xstore chunk addr args src =>
      s!"{PrintAST.name_of_chunk chunk}[{PrintOp.print_addressing (render_var alloc) atom (addr, args)}] = {render_var alloc src}"
  | .Xcall _ fn args res =>
      s!"{vars alloc res} = call {ros atom alloc fn}({vars alloc args})"
  | .Xtailcall _ fn args =>
      s!"tailcall {ros atom alloc fn}({vars alloc args})"
  | .Xbuiltin ef args res =>
      s!"{PrintAST.print_builtin_res (render_var alloc) atom res} = " ++
        s!"{PrintAST.name_of_external atom ef}({PrintAST.print_builtin_args (render_var alloc) atom args})"
  | .Xbranch succ => print_succ succ defaultSucc
  | .Xcond cond args ifso ifnot =>
      s!"if ({PrintOp.print_condition (render_var alloc) (cond, args)}) goto {ifso.toNat} else goto {ifnot.toNat}"
  | .Xjumptable arg table =>
      s!"jumptable ({render_var alloc arg})" ++ jump_cases 0 table
  | .Xreturn args => s!"return {vars alloc args}"

private def print_instructions (atom : Ident → String)
    (alloc : Option Allocation) (defaultSucc : Nat) (code : XTL.block) : String :=
  String.intercalate "; " (code.map (print_instruction atom alloc defaultSucc))

private def print_block (atom : Ident → String) (alloc : Option Allocation)
    (live : Option (PMap.t XTL.VSet)) (pc : XTL.node) (code : XTL.block) : String :=
  let body :=
    s!"{PrintAST.padNat 5 pc.toNat}:\t{print_instructions atom alloc (pc.toNat - 1) code}\n"
  match live with
  | none => body
  | some liveness => body ++ liveset (PMap.get pc liveness) ++ "\n"

/-! `PrintXTL.print_function`, corresponding to the source printer's
    optional `alloc` and `live` arguments.  `atom` is the explicit form of
    the mutable `Camlcoq.extern_atom` table consulted by the OCaml printer. -/
def print_function (f : XTL.xfunction)
    (alloc : Option Allocation := none)
    (live : Option (PMap.t XTL.VSet) := none)
    (atom : Ident → String := identText) : String :=
  let entries := List.mergeSort (PTree.elements f.fn_code)
    (fun a b => decide (b.1.toNat ≤ a.1.toNat))
  let first := entries.head?.map (fun p => p.1.toNat) |>.getD 0
  let blocks := entries.foldl (fun out (pc, code) =>
    out ++ print_block atom alloc live pc code) ""
  "f() {\n" ++ print_succ f.fn_entrypoint first ++ blocks ++ "}\n\n"

private def symbolGuardId : Ident := .xH

private def symbolGuardVar : XTL.var := .V .xH .Tint

private def symbolGuardFunction : XTL.xfunction :=
  { fn_sig := signature_main
    fn_stacksize := 0
    fn_code := PTree.set .xH
      [ .Xop (.Oindirectsymbol symbolGuardId) [] symbolGuardVar
      , .Xload .Mint32 (.Aglobal symbolGuardId 0) [] symbolGuardVar
      , .Xbuiltin (.EF_debug .xH symbolGuardId [])
          [.BA_addrglobal symbolGuardId 0] .BR_none
      , .Xtailcall signature_main (.inr symbolGuardId) [] ]
      (PTree.empty _)
    fn_entrypoint := .xH }

#guard print_function symbolGuardFunction =
  "f() {\n    1:\tx1 = &$1; x1 = int32[$1 + 0]; _ = debug1 \"$1\"(&$1 + 0); tailcall \"$1\"()\n}\n\n"

#guard print_function symbolGuardFunction (atom := fun _ => "callee") =
  "f() {\n    1:\tx1 = &callee; x1 = int32[callee + 0]; _ = debug1 \"callee\"(&callee + 0); tailcall \"callee\"()\n}\n\n"

end PrintXTL
end LCC
