import LCC.X86.Win64Proof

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
