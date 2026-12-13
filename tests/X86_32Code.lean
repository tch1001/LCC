import LCC.X86_32.Print
import LCC.X86_32.Decode

namespace LCC.X86_32.Tests
open Cminor.Expr

def leaf (args : List Xtype) (result : Xtype) (e : Cminor.Expr) : Cminor.Function :=
  { fn_sig := ⟨args, result, cc_default⟩
    fn_params := (List.range args.length).map fun n => Pos.ofNat (n+1)
    fn_vars := []
    fn_stackspace := 0
    fn_body := .Sreturn (some e) }

def a := Evar (Pos.ofNat 1)
def b := Evar (Pos.ofNat 2)
def c := Evar (Pos.ofNat 3)
def d := Evar (Pos.ofNat 4)
def k (x : Int32) := Econst (.Ointconst x)

def ints := leaf [.Xint, .Xint, .Xint] .Xint
  (Ebinop .Oxor (Ebinop .Osub (Ebinop .Omul a b) (Ebinop .Oadd c (k 0x80000001)))
    (Ebinop .Oor (Ebinop .Oand a (k 0x0f0f0f0f)) b))

def singles := leaf [.Xsingle, .Xlong, .Xsingle, .Xsingle] .Xsingle
  (Ebinop .Odivfs (Ebinop .Oaddfs (Ebinop .Omulfs a c)
    (Econst (.Osingleconst (Float32'.of_int 11)))) (Ebinop .Osubfs d c))

def doubles := leaf [.Xint, .Xfloat, .Xfloat, .Xfloat] .Xfloat
  (Ebinop .Odivf (Ebinop .Osubf (Ebinop .Omulf b c)
    (Econst (.Ofloatconst (Float.of_int 7)))) (Ebinop .Oaddf c d))

def splitArg := leaf [.Xint, .Xfloat, .Xlong] .Xlong c
def splitConst := leaf [] .Xlong (Econst (.Olongconst 0x80000000ffffffff))

def cases : List (String × Cminor.Function) :=
  [("lcc_i", ints), ("lcc_s", singles), ("lcc_d", doubles),
   ("lcc_arg", splitArg), ("lcc_const", splitConst)]

#guard (compileTarget (.x86_64 .linux) ints).isNone
#guard (compileTarget .rv32 ints).isNone
#guard (emit (.x86_32 .linux) "bad\nname" ints).isNone
#guard (emit (.x86_32 .bsd) "good_name" singles).isSome
#guard (compile {ints with fn_body := .Sskip}).isNone
#guard (compile (leaf [.Xptr] .Xint a)).isNone
#guard (compile (leaf [.Xfloat] .Xint a)).isNone
#guard (compile (leaf [.Xint] .Xint (Ebinop .Oadd a b))).isNone
#guard (compile (leaf [.Xfloat, .Xint] .Xint (Ebinop .Oadd a b))).isNone
#guard (compile (leaf [.Xint] .Xint (Eload .Mint32 a))).isNone
#guard (compile (leaf [.Xint] .Xint (Ebinop .Odiv a a))).isNone
#guard (compile {ints with fn_sig.sig_cc.cc_vararg := some 3}).isNone
#guard (compile {ints with fn_stackspace := 4}).isNone
#guard !(Insn.loadD 536870912).encodable
#guard (step {stack := [none]} (.loadA 0)).isNone
#guard (step {stack := [some 1]} (.loadF 0)).isNone
#guard (step {stack := []} .add8).isNone
#guard (step {stack := [some 1, some 2]} .storeS).isNone

def checkRun : Bool := Id.run do
  let some f := compileAsm splitArg | return false
  let args := [Scalar.int 9, .double (Float.of_int 77), .long 0x12345678abcdef01]
  let tail : Stack := [some 7, none]
  let some (ra, s) := runCode f.fn_code {stack := initStack args 42 tail} | return false
  return ra == 42 && s.dx == 0x12345678 && s.ax == 0xabcdef01 &&
    s.stack == ((pack args).map some ++ tail)
#guard checkRun

#guard (decodeInsn (.Pmovl_rm .RAX (addr 0x20000000))).isNone
#guard (decodeInsn (.Pmovl_rm .RAX (.Addrmode (some .RSP) none (.inl 3)))).isNone
#guard (decodeInsn (.Pmovl_rm .RAX (.Addrmode (some .RSP) none (.inl (-4))))).isNone
#guard (decodeInsn (.Pmovl_rm .RAX (.Addrmode (some .RBP) none (.inl 4)))).isNone
#guard (decodeInsn (.Pmovl_rm .RCX (addr 2))).isNone
#guard (decodeInsn (.Pmovl_rm .RCX (addr 1))) = some .loadHighC
#guard (decodeInsn (.Pmovl_rm .RAX (addr 0x1fffffff))) = some (.loadA 0x1fffffff)
#guard (decodeInsn (.Paddl_ri .RSP 16)).isNone
#guard (decodeInsn (.Paddl_rr .RAX .RDX)).isNone
#guard (decodeInsn (.Pmovq_ri .RAX 1)).isNone
#guard (runCode [.Pret, .Pnop] {stack := [some 0]}).isNone
#guard (runCode [.Pmovl_ri .RAX 22] {stack := [some 0]}).isNone
#guard (runCode [.Pret] {stack := [none]}).isNone

#print axioms decodeInsn_iff
#print axioms runCode_asm
#print axioms compileAsm_correct
#print axioms lower_correct
#print axioms compile_spec
#print axioms compile_correct
#print axioms emit_spec

end LCC.X86_32.Tests

def main (argv : List String) : IO Unit := do
  let [path] := argv | throw (IO.userError "expected an assembly output path")
  let mut text := ""
  for (name, f) in LCC.X86_32.Tests.cases do
    let some asm := LCC.X86_32.emit (.x86_32 .linux) name f
      | throw (IO.userError s!"could not compile {name}")
    text := text ++ asm
  IO.FS.writeFile path text
