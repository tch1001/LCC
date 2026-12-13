import LCC.Target.Cminor

open LCC LCC.Cminor

#print axioms LCC.Target.Value.ptr_roundtrip
#print axioms LCC.Target.Value.ptr_roundtrip64
#print axioms LCC.Target.Cminor.offset_sound
#print axioms LCC.Target.Cminor.run_iff
#print axioms LCC.Target.Cminor.stuck_iff

private def exprTest (t : Target) : Bool := Id.run do
  let (m, b) := (Target.Memory.empty t).alloc 0 16
  let sp : Target.Value t := .ptr b 0
  let some m' := m.store .Mint32 b 4 (.int 0x0000002a) | return false
  let run := Target.Cminor.eval (fun id => if id = .xH then some b else none)
    sp (fun id => if id = .xH then some sp else none) m'
  let plus := if t.ptr64 then BinaryOperation.Oaddl else .Oadd
  let minus := if t.ptr64 then BinaryOperation.Osubl else .Osub
  let compare := if t.ptr64 then BinaryOperation.Ocmplu else .Ocmpu
  let four : Expr := .Econst (if t.ptr64 then .Olongconst 4 else .Ointconst 4)
  let addr : Expr := .Ebinop plus (.Evar .xH) four
  let last : Expr := .Econst (.Oaddrstack 16)
  let bad : Expr := .Econst (.Oaddrstack 17)
  let neq := run (.Ebinop (compare .Cne) bad last)
  return run (.Eload .Mint32 addr) == some (.int 42) &&
    run (.Eload .Mint32 (.Econst (.Oaddrsymbol .xH 4))) == some (.int 42) &&
    run (.Eload .Mint32 (.Econst (.Oaddrstack 4))) == some (.int 42) &&
    run (.Ebinop minus addr (.Evar .xH)) == run four &&
    run (.Ebinop (compare .Clt) addr last) == some (.int 1) &&
    neq == (if t.ptr64 then none else some .undef) &&
    (run (.Eload .Mint32 last)).isNone &&
    (run (.Eload .Mint32 (.Econst (.Oaddrsymbol (.xO .xH) 4)))).isNone &&
    (run (.Econst (.Oaddrstack 0x100000000))).isSome == t.ptr64 &&
    (run (.Ebinop .Odiv four (.Econst (.Ointconst 0)))).isNone &&
    (run (.Evar (.xI .xH))).isNone

#guard Target.all.all exprTest

private def addNan (t : Target) :=
  let x := LCC.Float.of_bits 0xfff800000000007f
  let y := LCC.Float.of_bits 0x7ff0000000000003
  let op : Expr := .Ebinop .Oaddf (.Econst (.Ofloatconst x)) (.Econst (.Ofloatconst y))
  match Target.Cminor.eval (fun _ => none) .undef (fun _ => none) (Target.Memory.empty t) op with
  | some (.float f) => some (LCC.Float.to_bits f)
  | _ => none

#guard addNan .rv32 == some 0x7ff8000000000000
#guard addNan (.aarch64 .linux) == some 0x7ff8000000000003
#guard addNan (.powerpc .e5500 .eabi) == some 0xfff800000000007f
