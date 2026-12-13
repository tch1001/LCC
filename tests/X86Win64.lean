import LCC.X86.Win64Decode

namespace LCC.X86_64.Win64.Tests
open Cminor.Expr

def leaf (args : List Xtype) (result : Xtype) (e : Cminor.Expr) : Cminor.Function :=
  { fn_sig := ⟨args, result, cc_default⟩
    fn_params := (List.range args.length).map fun n => Pos.ofNat (n+1)
    fn_vars := []
    fn_stackspace := 0
    fn_body := .Sreturn (some e) }

def x (n : Nat) := Evar (Pos.ofNat n)

def ints := leaf [.Xint, .Xfloat, .Xint, .Xint, .Xlong, .Xint] .Xint
  (Ebinop .Oxor (Ebinop .Osub (x 1) (x 3)) (Ebinop .Omul (x 4) (x 6)))

def floats := leaf [.Xfloat, .Xlong, .Xfloat, .Xfloat, .Xfloat] .Xfloat
  (Ebinop .Odivf (Ebinop .Osubf (x 1) (Ebinop .Omulf (x 3) (x 4))) (x 5))

def singles := leaf [.Xlong, .Xsingle, .Xint, .Xsingle, .Xint, .Xsingle] .Xsingle
  (Ebinop .Oaddfs (x 2) (Ebinop .Osubfs (x 4) (x 6)))

def words := leaf [.Xfloat, .Xlong, .Xint] .Xlong (x 2)
def stacked := leaf [.Xint, .Xint, .Xfloat, .Xfloat, .Xlong] .Xlong (x 5)

#guard home ints.fn_sig = some [
  .Pmovq_mr (X86_32.addr 2) .RCX, .Pmovsd_mf (X86_32.addr 4) .XMM1,
  .Pmovq_mr (X86_32.addr 6) .R8, .Pmovq_mr (X86_32.addr 8) .R9]
#guard types (proj_sig_args ints.fn_sig) =
  [.Tint, .Tint, .Tfloat, .Tint, .Tint, .Tint, .Tint, .Tlong, .Tint, .Tint]
#guard (compile {ints with fn_sig.sig_res := .Xptr}).isNone
#guard (compile {ints with fn_sig.sig_cc.cc_vararg := some 3}).isNone
#guard (compile {ints with fn_body := .Sskip}).isNone
#guard (emit "foo:" ints).isNone
#guard match emit "f" floats with
  | some text => text.contains "movsd" && text.contains "%rsp" &&
      !(text.contains "%esp") && !(text.contains "fldl")
  | none => false

def runTest (f : Cminor.Function) (args : List X86_32.Scalar) (expected : Val) : Bool := Id.run do
  let some g := compileAsm f | return false
  let pads := [0xa5a5, 0x5a5a, 1, 2, 3, 4]
  let ra : Int64 := 0x81abcdef12345678
  let shadow := [none, some 1, none, some 2, none, some 3, none, some 4]
  let tail := [some 1234, none]
  let s : X86_32.State := { stack := entryStack args pads ra shadow tail }
  let some (pc, v, rest) := runCode g (registers args pads) s | return false
  return pc == ra && decide (v = expected) &&
    rest == Win64.words args pads ++ (shadow.drop (2 * args.length) ++ tail)

#guard runTest ints [.int 25, .double (Float.of_bits 0x123456789), .int 12,
    .int 4, .long 17, .int 3] (.Vint 1)
#guard runTest words [.double (Float.of_bits 0x123456789), .long 0x1234567887654321, .int 2]
    (.Vlong 0x1234567887654321)
#guard runTest stacked [.int 1, .int 2, .double (Float.of_bits 0x123456789),
    .double (Float.of_bits 0x98765432), .long 0xabcdef0123456789] (.Vlong 0xabcdef0123456789)
#guard runTest (leaf [.Xsingle] .Xsingle (x 1))
    [.single (Float32'.of_bits 0x7fa12345)] (.Vsingle (Float32'.of_bits 0x7fa12345))
#guard runTest (leaf [] .Xint (.Econst (.Ointconst 42))) [] (.Vint 42)
#guard (prologue (fun _ => 0) [.Pmovq_mr (X86_32.addr 2) .RCX] [none, none, none]).isNone
#guard (prologue (fun _ => 0) [.Pmovq_mr (.Addrmode (some .RSP) none (.inl 1)) .RCX]
    [none, none, none]).isNone
#guard (prologue (fun _ => 0) [.Pmovq_mr (.Addrmode (some .RBP) none (.inl 0)) .RCX]
    [none, none, none]).isNone

#guard (decodeWiden (.Paddl_ri .RSP 8)).isNone
#guard (decodeWiden (.Psubl_ri .RSP 8)).isNone
#guard (decodeWiden (.Paddq_ri .RSP 8)) = some .add8
#guard (decodeWiden (.Psubq_ri .RSP 8)) = some .sub8
#guard (decodeWiden (.Paddq_ri .RSP 16)).isNone
#guard (decodeAsm ⟨ints.fn_sig, [.Pret]⟩).isNone
#guard (decodeAsm ⟨⟨[], .Xlong, cc_default⟩, [.Pret]⟩).isNone
#guard (decodeAsm ⟨⟨[], .Xlong, cc_default⟩, [.Psalq_ri .RDX 31, .Porq_rr .RAX .RDX, .Pret]⟩).isNone
#guard (decodeAsm ⟨⟨[], .Xint, cc_default⟩, [.Pret, .Pnop]⟩).isNone

#print axioms decode_widen
#print axioms decode_asm
#print axioms runCode_asm
#print axioms compileAsm_correct
#print axioms registers_incoming
#print axioms home_correct
#print axioms run_correct
#print axioms padded_env
#print axioms padded_length
#print axioms compile_spec
#print axioms body_correct

def output : IO String := do
  let mut text := ""
  for (name, f) in [("win_i", ints), ("win_d", floats), ("win_s", singles),
      ("win_reg", words), ("win_stack", stacked)] do
    let some asm := emit name f | throw (IO.userError name)
    text := text ++ asm
  return text

end LCC.X86_64.Win64.Tests

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "missing path")
  IO.FS.writeFile path (← LCC.X86_64.Win64.Tests.output)
