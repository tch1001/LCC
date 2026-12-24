/- Run with lake env lean tests/ARMCminor.lean -/
import LCC.ARM.ExpandedCminor
import LCC.ARM.ExpandedRun
import LCC.ARM.Upper.Inliningaux
import LCC.ARM.Upper.Selectionaux
import LCC.ARM.Upper.Syscalls

namespace LCC.ARM.CminorTests

open Smallstep Upper.Cminor
open Upper (Conf)

/-- Soft-float little-endian, hard-float little-endian, hard-float
    big-endian Thumb, and soft-float big-endian. -/
def configs : List Config :=
  [⟨.armv6, false, .eabi, false, by decide⟩,⟨.armv7a, false, .hardfloat, false, by decide⟩,
   ⟨.armv7m, true, .hardfloat, true, by decide⟩,⟨.armv7r, true, .eabi, false, by decide⟩]

abbrev Prog := ExpandedCminor.Program

instance : CompilerOptions := ⟨false,false,true,false,true,false,false,false,false,false⟩
/-- The first condition of a branch is the more likely one. -/
@[reducible] def branches : Upper.RTLgen.BranchPredictionOracle := ⟨fun _ _ _ => true⟩
/-- Every function that Inlining may expand is expanded. -/
@[reducible] def always : Upper.Inlining.InliningOracle := ⟨Unit,fun _ => (),fun _ _ _ => true⟩
@[reducible] def never : Upper.Inlining.InliningOracle := ⟨Unit,fun _ => (),fun _ _ _ => false⟩
attribute [instance] branches

def compile (cfg : Config) (inl : Upper.Inlining.InliningOracle) (p : Prog) : Res Asm.Program :=
  letI : Conf := ⟨cfg⟩
  letI := inl
  ExpandedCminor.compileWith Linearizeaux.enumerate_aux p

/-- The exit code of the expanded assembly in 64 KiB of stack, the same with
    and without inlining. -/
def exitCode (cfg : Config) (p : Prog) : Option Int32 := do
  let .ok a := compile cfg always p | none
  let .ok b := compile cfg never p | none
  let n ← Expanded.run cfg 65536 20000 a
  let n' ← Expanded.run cfg 65536 20000 b
  if n = n' then some n else none

def everywhere (p : Prog) (n : Int32) : Bool := configs.all fun cfg => exitCode cfg p == some n

/-! ## Notation -/

abbrev E := Expr
def id (n : Nat) : Ident := Pos.ofNat n
def v (n : Nat) : E := .Evar (id n)
def i (n : Int32) : E := .Econst (.Ointconst n)
def l (n : Int64) : E := .Econst (.Olongconst n)
def d (n : Int32) : E := .Eunop .Ofloatofint (i n)
def s (n : Int32) : E := .Eunop .Osingleofint (i n)
def bin (op : BinaryOperation) (a b : E) : E := .Ebinop op a b
def un (op : UnaryOperation) (a : E) : E := .Eunop op a
infix:40 " ⇐ " => fun (x : Nat) (e : E) => Stmt.Sassign (id x) e
infixr:30 " ;; " => Stmt.Sseq
def ret (e : E) : Stmt := .Sreturn (some e)

/-- The 64-bit runtime helpers, which selection asks for. -/
def helpers : List (Ident × Globdef fundef Unit) :=
  let sigs : List (String × Signature) :=
    ["dtos","dtou"].map (·,Upper.SplitLong.sig_f_l) ++ ["stod","utod"].map (·,Upper.SplitLong.sig_l_f) ++
    ["stof","utof"].map (·,Upper.SplitLong.sig_l_s) ++
    ["sdiv","udiv","smod","umod","umulh","smulh"].map (·,Upper.SplitLong.sig_ll_l) ++
    ["shl","shr","sar"].map (·,Upper.SplitLong.sig_li_l)
  (sigs.zip (List.range sigs.length)).map fun ((n,sg),k) =>
    (id (100+k),.Gfun (.External (.EF_runtime ("__compcert_i64_" ++ n) sg)))

def func (sig : Signature) (params vars : List Nat) (body : Stmt) (size : Int := 0) :
    Globdef fundef Unit := .Gfun (.Internal ⟨sig,params.map id,vars.map id,size,body⟩)
def f : Ident := id 9
def program (defs : List (Ident × Globdef fundef Unit)) (vars : List Nat) (body : Stmt) (size : Int := 0) :
    Prog := ⟨helpers ++ defs ++ [(id 1,func signature_main [] vars body size)],[id 1],id 1⟩
def main (vars : List Nat) (body : Stmt) (size : Int := 0) : Prog := program [] vars body size
def value (e : E) : Prog := main [] (ret e)

/-! ## 32-bit arithmetic -/

def loop (cond : E) (body : Stmt) : Stmt := .Sblock (.Sloop (.Sifthenelse cond body (.Sexit 0)))
/-- 1 + 2 + … + n -/
def sum (n : Int32) : Prog := main [2,3] (2 ⇐ i 0 ;; 3 ⇐ i n ;;
  loop (bin (.Ocmp .Cgt) (v 3) (i 0)) (2 ⇐ bin .Oadd (v 2) (v 3) ;; 3 ⇐ bin .Osub (v 3) (i 1)) ;; ret (v 2))
#guard everywhere (sum 10) 55

/-- A value that selection does not know. -/
def hide (x : Nat) (e : E) : Stmt := x ⇐ e ;; .Sblock (.Sloop (.Sexit 0))
def div (op : BinaryOperation) (a b : Int32) : Prog := main [2] (hide 2 (i a) ;; ret (bin op (v 2) (i b)))
#guard everywhere (div .Odiv (-100) 7) (-14)
#guard everywhere (div .Odivu (-100) 7) 613566742
#guard everywhere (div .Omod (-100) 7) (-2)
#guard everywhere (div .Omodu (-100) 7) 2
#guard everywhere (div .Odiv (-100) 8) (-12)
#guard everywhere (div .Omod (-100) 8) (-4)
#guard everywhere (div .Odivu (-1) 16) 268435455
#guard everywhere (div .Omul 7 (-9)) (-63)
#guard everywhere (div .Oxor 0x0ff0 0xff) 0x0f0f
#guard everywhere (div .Oshl 3 5) 96
#guard everywhere (div .Oshr (-96) 5) (-3)
#guard everywhere (div .Oshru (-96) 28) 15

/-! ## 64-bit arithmetic, in pairs of registers -/

def low (e : E) : E := un .Ointoflong e
def high (e : E) : E := low (bin .Oshrlu e (i 32))
def mix (e : E) : E := bin .Oadd (bin .Omul (high e) (i 31)) (low e)
def mixed (n : Int64) : Int32 := (n >>> 32).setWidth 32 * 31 + n.setWidth 32
def long (op : BinaryOperation) (a b : Int64) : Prog :=
  main [2,3] (hide 2 (l a) ;; hide 3 (l b) ;; 2 ⇐ bin op (v 2) (v 3) ;; ret (mix (v 2)))
def a : Int64 := 0x123456789abcdef0
def b : Int64 := -0x0fedcba987654321
#guard everywhere (long .Oaddl a b) (mixed (a+b))
#guard everywhere (long .Osubl a b) (mixed (a-b))
#guard everywhere (long .Omull a b) (mixed (a*b))
#guard everywhere (long .Oandl a b) (mixed (a &&& b))
#guard everywhere (long .Oorl a b) (mixed (a ||| b))
#guard everywhere (long .Oxorl a b) (mixed (a ^^^ b))
def longConst (op : BinaryOperation) (a : Int64) (e : E) : Prog :=
  main [2] (hide 2 (l a) ;; 2 ⇐ bin op (v 2) e ;; ret (mix (v 2)))
#guard everywhere (longConst .Oshll a (i 5)) (mixed (a <<< 5))
#guard everywhere (longConst .Oshll a (i 37)) (mixed (a <<< 37))
#guard everywhere (longConst .Oshrl b (i 5)) (mixed (b.sshiftRight 5))
#guard everywhere (longConst .Oshrl b (i 37)) (mixed (b.sshiftRight 37))
#guard everywhere (longConst .Odivl b (l 16)) (mixed (b.sdiv 16))
def compare (op : BinaryOperation) (a b : Int64) : Prog :=
  main [2,3] (hide 2 (l a) ;; hide 3 (l b) ;; ret (bin op (v 2) (v 3)))
#guard everywhere (compare (.Ocmpl .Clt) a b) 0
#guard everywhere (compare (.Ocmplu .Clt) a b) 1
#guard everywhere (compare (.Ocmpl .Cge) a b) 1
#guard everywhere (compare (.Ocmpl .Ceq) a a) 1
#guard everywhere (compare (.Ocmplu .Cne) a b) 1

/-! ## Floating point -/

#guard everywhere (value (un .Ointoffloat (bin .Odivf (bin .Oaddf (d 40) (d 5)) (d 2)))) 22
#guard everywhere (value (un .Ointofsingle (bin .Omulfs (s (-3)) (bin .Osubfs (s 9) (s 2))))) (-21)
#guard everywhere (value (bin (.Ocmpf .Clt) (d 1) (d 2))) 1
#guard everywhere (value (bin (.Ocmpfs .Cge) (s 1) (s 2))) 0

/-! ## Memory, switch, conditional moves, and calls -/

def slot (n : Int32) : E := .Econst (.Oaddrstack n)
def array : Prog := main [2,3] (2 ⇐ i 0 ;;
  loop (bin (.Ocmp .Clt) (v 2) (i 8)) (.Sstore .Mint32 (bin .Oadd (slot 0) (bin .Oshl (v 2) (i 2)))
    (bin .Omul (v 2) (v 2)) ;; 2 ⇐ bin .Oadd (v 2) (i 1)) ;;
  ret (bin .Oadd (.Eload .Mint32 (slot 28)) (.Eload .Mint32 (slot 12)))) 32
#guard everywhere array 58

/-- A dense switch, which becomes a jump table. -/
def choose (n : Int32) : Prog := main [2] (hide 2 (i n) ;;
  let cases := (List.range 8).map fun k => (Int.ofNat k,k)
  let table := Stmt.Sswitch false (v 2) cases 8
  .Sblock ((List.range 8).foldl (fun s k => .Sblock s ;; ret (i (BitVec.ofNat 32 (k*k+1)))) table) ;; ret (i 77))
#guard everywhere (choose 0) 1
#guard everywhere (choose 5) 26
#guard everywhere (choose 7) 50
#guard everywhere (choose 9) 77

def max (a b : Int32) : Prog := main [2,3,4] (hide 2 (i a) ;; hide 3 (i b) ;;
  .Sifthenelse (bin (.Ocmp .Clt) (v 2) (v 3)) (4 ⇐ v 3) (4 ⇐ v 2) ;; ret (v 4))
#guard everywhere (max 3 5) 5
#guard everywhere (max 6 5) 6

def sigIL : Signature := ⟨[.Xint,.Xlong,.Xfloat],.Xint,cc_default⟩
/-- An argument in memory with the soft-float convention, and a call that
    Inlining expands. -/
def call : Prog := program [(f,func sigIL [5,6,7] [] (ret (bin .Oadd (bin .Oadd (v 5) (mix (v 6)))
    (un .Ointoffloat (v 7)))))] [2]
  (.Scall (some (id 2)) sigIL (.Econst (.Oaddrsymbol f 0)) [i 3,l a,d (-9)] ;; ret (v 2))
#guard everywhere call (mixed a - 6)

/-! ## Complete programs, separate compilation and refusals -/

open LCC (NList link_list)

def bounded (p : Prog) (size : Int) : Bool := configs.all fun cfg =>
  letI : Conf := ⟨cfg⟩
  letI := never
  ExpandedCminor.buildWith Linearizeaux.enumerate_aux size p matches .ok _
#guard bounded (sum 10) 4096
#guard bounded call 4096
#guard !bounded (sum 10) 12

/-- `main` and the function in two units. -/
def units : NList Prog :=
  .ncons ⟨helpers ++ [(f,.Gfun (.External (.EF_external "f" sigIL)))] ++ call.prog_defs.drop 16,[id 1,f],id 1⟩
    (.nbase ⟨helpers ++ (call.prog_defs.drop 15).take 1,[f],id 1⟩)
def runUnits (cfg : Config) (ps : NList Prog) : Option Int32 :=
  letI : Conf := ⟨cfg⟩
  letI := never
  do
  let .ok ts := compile_units (ExpandedCminor.compileWith Linearizeaux.enumerate_aux) ps | none
  let .ok tp := ExpandedCminor.buildUnits Linearizeaux.enumerate_aux 4096 ps | none
  let n ← Expanded.run cfg 4096 8192 (← link_list ts)
  let n' ← Expanded.run cfg 4096 8192 tp
  if n = n' then some n else none
#guard configs.all fun cfg => runUnits cfg units == some (mixed a - 6)

/-- Without the helpers, selection fails. -/
def unhelped : Prog := ⟨(sum 10).prog_defs.drop 1,[id 1],id 1⟩
#guard configs.all fun cfg => compile cfg never unhelped matches .error _
/-- A program with a type error. -/
def wrong : Prog := value (bin .Oadd (i 1) (d 2))
#guard configs.all fun cfg => compile cfg never wrong matches .error _

/-! ## Theorems -/

/-- No premise about the program or its runs beside the accepted compilation.
    A function defined elsewhere is one event. -/
example [Conf] [Upper.Inlining.InliningOracle] (size : Int) (p : Prog) (tp : Asm.Program)
    (h : ExpandedCminor.buildWith Linearizeaux.enumerate_aux size p = .ok tp) :
    letI := Upper.syscalls
    BackwardSimulation (ExpandedCminor.semantics p)
      (Expanded.semantics Conf.cfg (Events.external_call Conf.cfg Events.syscalls) size tp) :=
  letI := Upper.syscalls
  ExpandedCminor.build_backward Upper.syscalls_agree Events.syscalls_ok h

#print axioms Upper.Selectionproof.transf_program_correct
#print axioms Upper.RTLgenproof.transf_program_correct
#print axioms Upper.Middle.lower_sound
#print axioms Upper.Bridge.link_eq
#print axioms ExpandedCminor.compile_forward
#print axioms ExpandedCminor.compile_backward
#print axioms ExpandedCminor.build_forward
#print axioms ExpandedCminor.build_backward
#print axioms ExpandedCminor.build_same_behaviors
#print axioms ExpandedCminor.separate_correct
#print axioms ExpandedCminor.buildUnits_correct

end LCC.ARM.CminorTests
