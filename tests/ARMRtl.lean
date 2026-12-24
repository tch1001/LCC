/- Run with lake env lean tests/ARMRtl.lean -/
import LCC.ARM.RtlExec
import LCC.ARM.Upper.Syscalls

namespace LCC.ARM.RtlTests

open Smallstep Upper.RTL
open Upper (Conf)

/-- Soft-float little-endian, hard-float little-endian, hard-float
    big-endian Thumb, and soft-float big-endian. -/
def configs : List Config :=
  [⟨.armv6, false, .eabi, false, by decide⟩,⟨.armv7a, false, .hardfloat, false, by decide⟩,
   ⟨.armv7m, true, .hardfloat, true, by decide⟩,⟨.armv7r, true, .eabi, false, by decide⟩]

abbrev Prog := ExpandedRtl.Program

/-- Run the source, and the expanded assembly in 64 KiB of stack. The program
    is also compiled with the static bound on its stack. -/
def runBoth (cfg : Config) (p : Prog) (bounded : Bool := true) : Option Int32 :=
  letI : Conf := ⟨cfg⟩
  match ExpandedRtl.compile p, ExpandedRtl.build 65536 p with
  | .ok xp, b => do
    if (b matches .ok _) != bounded then none
    let n ← ExpandedRtl.run p 4096
    let n' ← Expanded.run cfg 65536 8192 xp
    if n = n' then some n else none
  | _, _ => none

def everywhere (p : Prog) (n : Int32) (bounded : Bool := true) : Bool :=
  configs.all fun cfg => runBoth cfg p bounded == some n

/-! Pseudo-registers and nodes are written as numbers. The code starts at
   node 1. -/

def r (n : Nat) : reg := Pos.ofNat n
def code (l : List Instruction) : Upper.RTL.code :=
  (List.zip (List.range l.length) l).foldl (fun c (i,x) => PTree.set (Pos.ofNat (i+1)) x c) (PTree.empty _)

/-- Straight code: every instruction gets its successor. -/
def straight (l : List (Upper.RTL.node → Instruction)) : List Instruction :=
  (List.zip (List.range l.length) l).map fun (i,f) => f (Pos.ofNat (i+2))

def op (o : Operation) (args : List Nat) (d : Nat) : Upper.RTL.node → Instruction := .Iop o (args.map r) (r d)
def const (n : Int32) : Nat → Upper.RTL.node → Instruction := op (.Ointconst n) []
def ret (n : Nat) : Upper.RTL.node → Instruction := fun _ => .Ireturn (some (r n))

def fn (sig : Signature) (params : List Nat) (c : List Instruction) (size : Int := 0) : Function :=
  ⟨sig,params.map r,size,code c,Pos.ofNat 1⟩
def mainOnly (c : List Instruction) (size : Int := 0) : Prog :=
  ⟨[(.xH,.Gfun (.Internal (fn signature_main [] c size)))],[.xH],.xH⟩

/-! ## Loops, spilling, jump tables -/

/-- 1 + 2 + … + n -/
def sum (n : Int32) : Prog := mainOnly
  [const 0 1 (r 2),const n 2 (r 3),.Icond (.Ccompimm .Ceq 0) [r 2] (r 6) (r 4),
   op .Oadd [1,2] 1 (r 5),op (.Oaddimm (-1)) [2] 2 (r 3),.Ireturn (some (r 1))]
#guard everywhere (sum 10) 55

/-- More live values than registers. -/
def pressure (k : Nat) : Prog := mainOnly (straight
  ((List.range k).map (fun i => const (BitVec.ofNat 32 (i*i+1)) (i+1)) ++
   [const 0 100] ++ (List.range k).flatMap (fun i => [op .Oadd [100,100] 100,op .Oxor [100,i+1] 100]) ++ [ret 100]))
def pressed (k : Nat) : Int32 :=
  (List.range k).foldl (fun a i => (a+a) ^^^ BitVec.ofNat 32 (i*i+1)) 0
#guard [5,14,30].all fun k => everywhere (pressure k) (pressed k)

def floats (k : Nat) : Prog := mainOnly (straight
  ((List.range k).flatMap (fun i => [const (BitVec.ofNat 32 (i+1)) 200,op .Ofloatofint [200] (i+1)]) ++
   [const 0 200,op .Ofloatofint [200] 100] ++ (List.range k).map (fun i => op .Oaddf [100,i+1] 100) ++
   [op .Ointoffloat [100] 101,ret 101]))
#guard everywhere (floats 5) 15 && everywhere (floats 24) 300

def switch (n : Int32) : Prog := mainOnly
  [const n 1 (r 2),.Ijumptable (r 1) [r 3,r 5,r 7],const 10 2 (r 4),.Ireturn (some (r 2)),
   const 20 2 (r 6),.Ireturn (some (r 2)),const 30 2 (r 8),.Ireturn (some (r 2))]
#guard everywhere (switch 0) 10 && everywhere (switch 1) 20 && everywhere (switch 2) 30

/-! ## Memory, globals and 64-bit pairs -/

def table : Ident := Pos.ofNat 7
def globals (i : Int32) : Prog :=
  ⟨[(.xH,.Gfun (.Internal (fn signature_main [] (straight
      [const i 1,op (.Oaddrsymbol table 4) [] 2,op (.Oshift (.Slsl ⟨2,by decide⟩)) [1] 3,
       .Iload .Mint32 .Aindexed2 [r 2,r 3] (r 4),.Istore .Mint32 (.Ainstack 8) [] (r 4),
       .Iload .Mint16unsigned (.Ainstack 8) [] (r 5),.Istore .Mint16unsigned (.Ainstack 14) [] (r 5),
       .Iload .Mint16signed (.Ainstack 14) [] (r 6),ret 6]) 16))),
    (table,.Gvar ⟨(),[.Init_int32 1,.Init_int32 0x50005,.Init_int32 0x70007],true,false⟩)],[.xH],.xH⟩
#guard everywhere (globals 0) 5 && everywhere (globals 1) 7

def pairs : Prog := mainOnly (straight
  [const 5 1,const 6 2,op .Omakelong [1,2] 3,.Istore .Mint64 (.Ainstack 0) [] (r 3),
   .Iload .Mint64 (.Ainstack 0) [] (r 4),op .Olowlong [4] 5,op .Ohighlong [4] 6,
   op (.Orsubimm 100) [5] 5,op .Osub [5,6] 7,ret 7]) 8
#guard everywhere pairs 89

/-! ## Calls -/

def f : Ident := Pos.ofNat 9
def withMain (main : List Instruction) (g : Function) : Prog :=
  ⟨[(.xH,.Gfun (.Internal (fn signature_main [] main))),(f,.Gfun (.Internal g))],[.xH],.xH⟩

/-- Integers, floats and 64-bit integers, in registers and on the stack. -/
def mixedSig : Signature :=
  ⟨[.Xint,.Xfloat,.Xlong,.Xsingle,.Xint,.Xlong,.Xfloat,.Xint8signed],.Xint,cc_default⟩
def mixed : Function := fn mixedSig [1,2,3,4,5,6,7,8] (straight
  [op .Ointoffloat [2] 12,op .Olowlong [3] 13,op .Ohighlong [3] 23,op .Ointofsingle [4] 14,op .Olowlong [6] 16,
   op .Ohighlong [6] 26,op .Ointoffloat [7] 17,op .Omove [1] 30,
   op (.Oaddshift (.Slsl ⟨1,by decide⟩)) [12,30] 30,op (.Oaddshift (.Slsl ⟨1,by decide⟩)) [13,30] 30,
   op (.Oaddshift (.Slsl ⟨1,by decide⟩)) [23,30] 30,op (.Oaddshift (.Slsl ⟨1,by decide⟩)) [14,30] 30,
   op (.Oaddshift (.Slsl ⟨1,by decide⟩)) [5,30] 30,op (.Oaddshift (.Slsl ⟨1,by decide⟩)) [16,30] 30,
   op (.Oaddshift (.Slsl ⟨1,by decide⟩)) [26,30] 30,op (.Oaddshift (.Slsl ⟨1,by decide⟩)) [17,30] 30,
   op (.Oaddshift (.Slsl ⟨1,by decide⟩)) [8,30] 30,ret 30])
def callMixed : Prog := withMain (straight
  [const 1 1,const 2 12,op .Ofloatofint [12] 2,const 3 13,const 4 23,op .Omakelong [23,13] 3,const 5 14,
   op .Osingleofint [14] 4,const 6 5,const 7 16,const 8 26,op .Omakelong [26,16] 6,const 9 17,op .Ofloatofint [17] 7,
   const (-10) 8,.Icall mixedSig (.inr f) ([1,2,3,4,5,6,7,8].map r) (r 40),ret 40]) mixed
def weighted : Int32 := ([1,2,3,4,5,6,7,8,9,-10] : List Int32).foldl (fun a x => x + 2*a) 0
#guard everywhere callMixed weighted

/-- Recursion, with a live value across the call. The static bound on the
    stack does not exist. -/
def fib (n : Int32) : Prog := withMain
  (straight [const n 1,.Icall ⟨[.Xint],.Xint,cc_default⟩ (.inr f) [r 1] (r 2),ret 2])
  (fn ⟨[.Xint],.Xint,cc_default⟩ [1]
    [.Icond (.Ccompimm .Clt 2) [r 1] (r 2) (r 3),.Ireturn (some (r 1)),op (.Oaddimm (-1)) [1] 2 (r 4),
     .Icall ⟨[.Xint],.Xint,cc_default⟩ (.inr f) [r 2] (r 3) (r 5),op (.Oaddimm (-2)) [1] 4 (r 6),
     .Icall ⟨[.Xint],.Xint,cc_default⟩ (.inr f) [r 4] (r 5) (r 7),op .Oadd [3,5] 6 (r 8),.Ireturn (some (r 6))])
#guard everywhere (fib 7) 13 (bounded := false)

/-- A tail call through a register. -/
def tail : Prog := withMain
  (straight [const 40 1,op (.Oaddrsymbol f 0) [] 2,fun _ => .Itailcall ⟨[.Xint],.Xint,cc_default⟩ (.inl (r 2)) [r 1]])
  (fn ⟨[.Xint],.Xint,cc_default⟩ [1] (straight [op (.Oaddimm 2) [1] 1,ret 1]))
#guard everywhere tail 42

/-! ## Separate compilation -/

open LCC (NList link_list)

/-- `main` and the function in two units. -/
def units (p : Prog) (sig : Signature) : NList Prog :=
  .ncons ⟨(p.prog_defs.take 1) ++ [(f,.Gfun (.External (.EF_external "f" sig)))],[.xH,f],.xH⟩
    (.nbase ⟨p.prog_defs.drop 1,[f],.xH⟩)

def runUnits (cfg : Config) (ps : NList Prog) : Option Int32 :=
  letI : Conf := ⟨cfg⟩
  do
  let .ok ts := compile_units ExpandedRtl.compile ps | none
  let n ← ExpandedRtl.run (← link_list ps) 4096
  let n' ← Expanded.run cfg 65536 8192 (← link_list ts)
  if n = n' then some n else none

#guard configs.all fun cfg => runUnits cfg (units (fib 7) ⟨[.Xint],.Xint,cc_default⟩) == some 13
#guard configs.all fun cfg => runUnits cfg (units callMixed mixedSig) == some weighted
#guard configs.all fun cfg => (runUnits cfg (.ncons (sum 3) (.nbase (sum 3)))).isNone

/-! ## Refused programs -/

def refused (p : Prog) : Bool := configs.all fun cfg => @ExpandedRtl.compile ⟨cfg⟩ p matches .error _
/-! Ill-typed: a float where an integer is needed. -/
#guard refused (mainOnly (straight [const 1 1,op .Ofloatofint [1] 2,op .Oadd [1,2] 3,ret 3]))
/-! A wrong answer of the allocator is found. -/
@[reducible] def broken : Upper.Allocation.RegallocOracle := ⟨fun g => do
  let t ← @Upper.Regalloc.regalloc ⟨⟨.armv7a,false,.hardfloat,false,by decide⟩⟩ g
  let wrong : LTL.Instruction → LTL.Instruction := fun
    | .Lop (.Ointconst n) args d => .Lop (.Ointconst (n+1)) args d
    | i => i
  return {t with fn_code := PTree.map1 (·.map wrong) t.fn_code}⟩
#guard
  letI : Conf := ⟨⟨.armv7a,false,.hardfloat,false,by decide⟩⟩
  (@ExpandedRtl.compileWith _ broken Linearizeaux.enumerate_aux (sum 10) matches .error _) &&
    (ExpandedRtl.compile (sum 10) matches .ok _)

/-! ## Theorems -/

/-- No premise about the program or its runs beside the accepted compilation.
    A function defined elsewhere is one event. -/
example [Conf] (size : Int) (p : Prog) (xp : Asm.Program) (h : ExpandedRtl.build size p = .ok xp) :
    letI := Upper.syscalls
    ForwardSimulation (ExpandedRtl.semantics p)
      (Expanded.semantics Conf.cfg (Events.external_call Conf.cfg Events.syscalls) size xp) ∧
    BackwardSimulation (ExpandedRtl.semantics p)
      (Expanded.semantics Conf.cfg (Events.external_call Conf.cfg Events.syscalls) size xp) :=
  letI := Upper.syscalls
  ⟨ExpandedRtl.build_forward Upper.syscalls_agree Events.syscalls_ok h,
   ExpandedRtl.build_backward Upper.syscalls_agree Events.syscalls_ok h⟩

#print axioms Upper.external_call_spec
#print axioms Upper.syscall_ok
#print axioms Upper.syscalls_agree
#print axioms Upper.Bridge.external_call_mem
#print axioms Upper.Bridge.Ltl.forward
#print axioms Upper.Allocproof.transf_program_correct
#print axioms ExpandedRtl.run_correct
#print axioms ExpandedRtl.compile_forward
#print axioms ExpandedRtl.compile_backward
#print axioms ExpandedRtl.build_forward
#print axioms ExpandedRtl.build_backward
#print axioms ExpandedRtl.build_same_behaviors
#print axioms ExpandedRtl.separate_correct

end LCC.ARM.RtlTests
