/- Run with lake env lean tests/ARMLtl.lean -/
import LCC.ARM.LtlBackend

namespace LCC.ARM.LtlTests

open LtlBackend Smallstep LTL
open LCC (NList link link_list)

def configs : List Config :=
  [⟨.armv6,false,.eabi,false,by decide⟩,⟨.armv7a,false,.hardfloat,false,by decide⟩,
   ⟨.armv7m,true,.hardfloat,true,by decide⟩,⟨.armv7r,true,.eabi,false,by decide⟩]

/-- Execution of the generated assembly, apart from the checker and its proof. -/
def runTarget (cfg : Config) (tp : Asm.Program) : Option Int32 := do
  Asm.run cfg (Genv.globalenv tp) 4096 (← Asm.initial_state cfg tp)

def runBoth (cfg : Config) (p : LTL.Program) : Option Int32 := do
  let (tp,n) ← check cfg p 2048
  if some n = runTarget cfg tp then some n else none

def everywhere (p : LTL.Program) (n : Int32) : Bool := configs.all fun cfg => runBoth cfg p == some n

/-- Block n of a test. As after register allocation, numbers decrease along
    the code; the order of blocks relies on it. -/
def node (n : Nat) : Node := Pos.ofNat (100 - n)

def function (sig : Signature) (size : Int) (blocks : List LTL.Block) : LTL.Function :=
  ⟨sig,size,(blocks.zipIdx 1).foldl (fun c (b,i) => PTree.set (node i) b c) (PTree.empty _),node 1⟩

def mainOnly (blocks : List LTL.Block) (size : Int := 0) : LTL.Program :=
  ⟨[(.xH,.Gfun (.Internal (function signature_main size blocks)))],[.xH],.xH⟩

def const (n : Int32) (r : Mreg) : Instruction := .Lop (.Ointconst n) [] r

/-! ## Control flow -/

/-- Add 1 to n. Blocks 2 and 6 only forward, block 7 is a conditional branch
    with one destination, and block 8 is unreachable. -/
def sum (n : Int32) : LTL.Program := mainOnly
  [[const 0 .R0,const n .R1,.Lbranch (node 2)],
   [.Lbranch (node 3)],
   [.Lcond (.Ccompimm .Cle 0) [.R1] (node 5) (node 4)],
   [.Lop .Oadd [.R0,.R1] .R0,.Lop (.Oaddimm (-1)) [.R1] .R1,.Lbranch (node 6)],
   [.Lreturn],
   [.Lbranch (node 7)],
   [.Lcond (.Ccompimm .Ceq 3) [.R1] (node 2) (node 3)],
   [const 99 .R0,.Lbranch (node 8)]]

#guard everywhere (sum 0) 0
#guard everywhere (sum 1) 1
#guard everywhere (sum 10) 55

def functions (p : LTL.Program) : List LTL.Function := p.prog_defs.filterMap fun
  | (_,.Gfun (.Internal f)) => some f
  | _ => none

/-! The three forwarding blocks all lead to block 3. -/
#guard (functions (sum 5)).all fun f => [2,6,7].all fun n =>
  UF.repr (Tunneling.record_gotos f) (node n) = node 3
#guard (functions (Tunneling.transf_program (sum 5))).all fun f =>
  PTree.get (node 4) f.fn_code ==
    some [.Lop .Oadd [.R0,.R1] .R0,.Lop (.Oaddimm (-1)) [.R1] .R1,.Lbranch (node 3)]

def linear (p : LTL.Program) : Option Linear.Code := do
  let .ok lp := Linearize.transf_program Linearizeaux.enumerate_aux (Tunneling.transf_program p) | none
  let (_,.Gfun (.Internal f)) ← (CleanupLabels.transf_program lp).prog_defs[0]? | none
  return f.fn_code

/-! The loop has one jump, two labels and neither forwarding nor dead code. -/
#guard linear (sum 5) == some
  [.Lop (.Ointconst 0) [] .R0,.Lop (.Ointconst 5) [] .R1,.Llabel (node 3),
   .Lcond (.Ccompimm .Cle 0) [.R1] (node 5),
   .Lop .Oadd [.R0,.R1] .R0,.Lop (.Oaddimm (-1)) [.R1] .R1,.Lgoto (node 3),
   .Llabel (node 5),.Lreturn]

/-- A loop of branches is kept, and never answers. -/
def forever : LTL.Program := mainOnly [[.Lbranch (node 2)],[.Lbranch (node 3)],[.Lbranch (node 2)]]
#guard configs.all fun cfg => (compile cfg forever matches .ok _) && (check cfg forever 500).isNone

def switch (n : Int32) : LTL.Program := mainOnly
  [[const n .R2,.Lcond (.Ccompuimm .Clt 4) [.R2] (node 2) (node 6)],
   [.Ljumptable .R2 [node 3,node 4,node 7,node 5]],
   [const 10 .R0,.Lreturn],[const 20 .R0,.Lreturn],[const 30 .R0,.Lreturn],
   [const 40 .R0,.Lreturn],[.Lbranch (node 4)]]
#guard everywhere (switch 0) 10
#guard everywhere (switch 1) 20
#guard everywhere (switch 2) 20
#guard everywhere (switch 3) 30
#guard everywhere (switch 9) 40

/-! ## Calls, stack data and the callee-saved registers -/

def intSig (n : Nat) : Signature := ⟨List.replicate n .Xint,.Xint,cc_default⟩
def factorial : Ident := .xO .xH

/-- factorial n = if n = 0 then 1 else n * factorial (n - 1); n survives the
    call in R4, and a copy in the frame. -/
def factorialUnit : LTL.Function := function (intSig 1) 8
  [[.Lop .Omove [.R0] .R4,.Lstore .Mint32 (.Ainstack 4) [] .R4,.Lbranch (node 2)],
   [.Lcond (.Ccompimm .Ceq 0) [.R4] (node 3) (node 4)],
   [const 1 .R0,.Lbranch (node 6)],
   [.Lop (.Oaddimm (-1)) [.R4] .R0,.Lcall (intSig 1) (.inr factorial),.Lbranch (node 5)],
   [.Lload .Mint32 (.Ainstack 4) [] .R1,.Lop .Omul [.R0,.R1] .R0,.Lbranch (node 6)],
   [.Lreturn]]

def callFactorial (n : Int32) (tail : Bool) : LTL.Function :=
  if tail then function signature_main 0 [[.Lbranch (node 2)],[const 0 .R0,.Lcond (.Ccompimm .Ceq 0) [.R0] (node 3) (node 4)],
    [.Ltailcall signature_main (.inr (.xI .xH))],[.Lreturn]]
  else function signature_main 0 [[const 7 .R4,const n .R0,.Lcall (intSig 1) (.inr factorial),
    .Lop .Oadd [.R0,.R4] .R0,.Lbranch (node 3)],[.Lbranch (node 1)],[.Lreturn]]

def program (n : Int32) : LTL.Program :=
  ⟨[(.xH,.Gfun (.Internal (callFactorial n false))),(factorial,.Gfun (.Internal factorialUnit))],[.xH],.xH⟩
#guard everywhere (program 0) 8
#guard everywhere (program 6) 727

def tailProgram (n : Int32) : LTL.Program :=
  ⟨[(.xH,.Gfun (.Internal (callFactorial n true))),(factorial,.Gfun (.Internal factorialUnit)),
    (.xI .xH,.Gfun (.Internal (callFactorial n false)))],[.xH],.xH⟩
#guard everywhere (tailProgram 5) 127

/-! ## Rejected blocks and unsuccessful runs -/

def rejected (p : LTL.Program) : Bool := configs.all fun cfg => compile cfg p matches .error _

/-! A reachable node without a block has undefined behavior, not an error:
    the evaluator and the machine both get stuck. -/
#guard configs.all fun cfg => (check cfg (mainOnly [[.Lbranch (node 9)]]) 100).isNone
/-! Orders that miss a reachable block or repeat one are refused. -/
#guard configs.all fun cfg => compileWith (fun _ _ => [node 1]) cfg (sum 3) matches .error _
#guard configs.all fun cfg =>
  compileWith (fun _ _ => [node 1,node 3,node 4,node 5,node 3]) cfg (sum 3) matches .error _
#guard configs.all fun cfg => compileWith (fun _ _ => [node 5,node 4,node 1,node 3]) cfg (sum 3) matches .ok _
/-! A function may not write its caller's argument area or misalign a slot. -/
#guard rejected (mainOnly [[.Lsetstack .R0 .Incoming 0 .Tint,.Lreturn]])
#guard rejected (mainOnly [[.Lsetstack .F0 .Local 1 .Tfloat,.Lreturn]])
#guard configs.all fun cfg => (check cfg (sum 10) 20).isNone

/-! ## Separate compilation -/

def units (n : Int32) : NList LTL.Program :=
  .ncons ⟨[(.xH,.Gfun (.Internal (callFactorial n false))),
      (factorial,.Gfun (.External (.EF_external "factorial" (intSig 1))))],[.xH,factorial],.xH⟩
    (.nbase ⟨[(factorial,.Gfun (.Internal factorialUnit))],[factorial],.xH⟩)

def runUnits (cfg : Config) (ps : NList LTL.Program) : Option Int32 := do
  let .ok ts := compile_units (compile cfg) ps | none
  let source ← LTL.run cfg (← link_list ps) 1000
  let actual ← runTarget cfg (← link_list ts)
  if source = actual then some actual else none

#guard configs.all fun cfg => runUnits cfg (units 6) == some 727
#guard configs.all fun cfg => (runUnits cfg (.ncons (program 3) (.nbase (program 3)))).isNone

/-! ## Theorems -/

example {ext : ExternalCall} (E : ExternalOk ext) (cfg : Config) (p : LTL.Program) (tp : Asm.Program)
    (tr : compile cfg p = .ok tp) (b : ProgramBehavior) (target : ProgramBehaves (Asm.semantics cfg ext tp) b) :
    ∃ b', ProgramBehaves (LTL.semantics cfg ext p) b' ∧ LCC.behavior_improves b' b :=
  (verified cfg E).behavior_improves E tr target

#print axioms Tunneling.record_gotos_correct
#print axioms Tunneling.transf_program_correct
#print axioms Linearize.transf_program_correct
#print axioms CleanupLabels.transf_program_correct
#print axioms LTL.semantics_receptive
#print axioms LTL.run_correct
#print axioms Verified.backward
#print axioms Verified.behavior_improves
#print axioms Verified.compile_link
#print axioms LtlBackend.verified
#print axioms LtlBackend.compile_forward
#print axioms LtlBackend.compile_backward
#print axioms LtlBackend.same_behaviors
#print axioms LtlBackend.separate_correct
#print axioms LtlBackend.check_correct

end LCC.ARM.LtlTests
