/- Run with lake env lean tests/ARMExpanded.lean -/
import LCC.ARM.ExpandCheck

namespace LCC.ARM.ExpandedTests

open Smallstep Asm

/-- Soft-float little-endian, hard-float little-endian, hard-float
    big-endian Thumb, and soft-float big-endian. -/
def v6 : Config := ⟨.armv6, false, .eabi, false, by decide⟩
def v7a : Config := ⟨.armv7a, false, .hardfloat, false, by decide⟩
def v7m : Config := ⟨.armv7m, true, .hardfloat, true, by decide⟩
def v7r : Config := ⟨.armv7r, true, .eabi, false, by decide⟩
def configs : List Config := [v6,v7a,v7m,v7r]

/-- Run the expanded program in 64 KiB of stack, next to the source. -/
def lower (cfg : Config) (p : Linear.Program) : Res Asm.Program := do
  Asmexpand.expand_program cfg (← LinearBackend.compile cfg p)

def runBoth (cfg : Config) (p : Linear.Program) : Option Int32 := do
  let .ok xp := lower cfg p | none
  let n ← Linear.run cfg p 2048
  let n' ← Expanded.run cfg 65536 4096 xp
  if n = n' then some n else none

def everywhere (p : Config → Linear.Program) (n : Int32) : Bool :=
  configs.all fun cfg => runBoth cfg (p cfg) == some n

def mainOnly (code : Linear.Code) (size : Int := 0) : Linear.Program :=
  ⟨[(.xH,.Gfun (.Internal ⟨signature_main,size,code⟩))],[.xH],.xH⟩

/-! ## Calls with every kind of argument location -/

abbrev Arg := Xtype × Int32

def sigOf (args : List Arg) (vararg : Option Int := none) : Signature :=
  ⟨args.map (·.1),.Xint,{cc_default with cc_vararg := vararg}⟩

/-- Put an argument in its location. A 64-bit integer is n·2^32 + (n+1). -/
def putWord (ty : Typ) (n : Int32) : Loc → Linear.Code
  | .R r =>
    match ty with
    | .Tfloat => [.Lop (.Ointconst n) [] .R12,.Lop .Ofloatofint [.R12] r]
    | .Tsingle => [.Lop (.Ointconst n) [] .R12,.Lop .Osingleofint [.R12] r]
    | _ => [.Lop (.Ointconst n) [] r]
  | .S sl ofs t =>
    match ty with
    | .Tfloat => [.Lop (.Ointconst n) [] .R12,.Lop .Ofloatofint [.R12] .F7,.Lsetstack .F7 sl ofs t]
    | .Tsingle => [.Lop (.Ointconst n) [] .R12,.Lop .Osingleofint [.R12] .F7,.Lsetstack .F7 sl ofs t]
    | _ => [.Lop (.Ointconst n) [] .R12,.Lsetstack .R12 sl ofs t]

def putArg (a : Arg) : Rpair Loc → Linear.Code
  | .One l => putWord (proj_xtype a.1) a.2 l
  | .Twolong hi lo => putWord .Tint a.2 hi ++ putWord .Tint (a.2 + 1) lo

/-- Accumulate an argument in R5: twice the accumulator plus the value. -/
def getWord (ty : Typ) (l : Loc) : Linear.Code :=
  let move (r : Mreg) : Linear.Code × Mreg :=
    match l with
    | .R s => ([],s)
    | .S _ ofs t => ([.Lgetstack .Incoming ofs t r],r)
  let (load,r) : Linear.Code × Mreg :=
    match ty with
    | .Tfloat => let (c,r) := move .F15; (c ++ [.Lop .Ointoffloat [r] .R12],.R12)
    | .Tsingle => let (c,r) := move .F15; (c ++ [.Lop .Ointofsingle [r] .R12],.R12)
    | _ => move .R12
  load ++ [.Lop .Oadd [.R5,.R5] .R5,.Lop .Oadd [.R5,r] .R5]

def getArg (a : Arg) : Rpair Loc → Linear.Code
  | .One l => getWord (proj_xtype a.1) l
  | .Twolong hi lo => getWord .Tint hi ++ getWord .Tint lo

def onStack : Rpair Loc → Bool
  | .One (.S ..) | .Twolong (.S ..) _ => true
  | _ => false

def callee (cfg : Config) (sg : Signature) (args : List Arg) : Linear.Function :=
  ⟨sg,16,[.Lop (.Ointconst 0) [] .R5,.Lop (.Oaddrstack 8) [] .R12,.Lstore .Mint32 (.Aindexed 0) [.R12] .R5] ++
    (args.zip (loc_arguments cfg sg)).flatMap (fun (a,l) => getArg a l) ++
    [.Lop (.Ointconst 77) [] .R4,.Lop .Ofloatofint [.R4] .F8,.Lop .Omove [.R5] .R0,.Lreturn]⟩

/-- The caller keeps live values in R4 and F8, both used by the callee. -/
def caller (cfg : Config) (sg : Signature) (args : List Arg) (indirect : Bool) : Linear.Function :=
  let places := args.zip (loc_arguments cfg sg)
  let put := fun ps : List (Arg × Rpair Loc) => ps.flatMap fun (a,l) => putArg a l
  let call : Linear.Code := if indirect
    then [.Lop (.Oaddrsymbol (.xO .xH) 0) [] .R6,.Lcall sg (.inl .R6)]
    else [.Lcall sg (.inr (.xO .xH))]
  ⟨signature_main,0,[.Lop (.Ointconst 1000) [] .R4,.Lop .Ofloatofint [.R4] .F8,
      .Lop .Oaddf [.F8,.F8] .F8,.Lsetstack .F8 .Local 0 .Tfloat] ++
    put (places.filter (onStack ·.2)) ++ put (places.filter (!onStack ·.2)) ++ call ++
    [.Lop .Oadd [.R0,.R4] .R0,.Lop .Ointoffloat [.F8] .R3,.Lop .Oadd [.R0,.R3] .R0,
     .Lgetstack .Local 0 .Tfloat .F1,.Lop .Ointoffloat [.F1] .R3,.Lop .Oadd [.R0,.R3] .R0,.Lreturn]⟩

def callProgram (args : List Arg) (indirect : Bool) (vararg : Option Int := none)
    (cfg : Config) : Linear.Program :=
  let sg := sigOf args vararg
  ⟨[(.xH,.Gfun (.Internal (caller cfg sg args indirect))),
    (.xO .xH,.Gfun (.Internal (callee cfg sg args)))],[.xH],.xH⟩

def expected (args : List Arg) : Int32 :=
  5000 + args.foldl (init := 0) fun acc (t,n) =>
    if t = .Xlong then 2 * (2 * acc + n) + (n + 1) else 2 * acc + n

def ints : List Arg := (List.range 7).map fun n => (.Xint,3 * BitVec.ofNat 32 n + 1)
def mixed : List Arg :=
  [(.Xint,11),(.Xfloat,-3),(.Xlong,5),(.Xsingle,17),(.Xint,2),(.Xlong,40),(.Xsingle,9),(.Xfloat,6)]
def floats : List Arg := (List.range 5).map fun n => (.Xfloat,BitVec.ofNat 32 (n + 2))

#guard everywhere (callProgram ints false) (expected ints)
#guard everywhere (callProgram ints true) (expected ints)
#guard everywhere (callProgram mixed false) (expected mixed)
#guard everywhere (callProgram mixed true) (expected mixed)
#guard everywhere (callProgram floats false) (expected floats)
#guard everywhere (callProgram mixed false (some 1)) (expected mixed)
#guard everywhere (callProgram [] true) (expected [])

/-! A 64-bit result comes back in the register pair of the byte order. -/
def longResult (cfg : Config) : Linear.Program :=
  let sg : Signature := ⟨[],.Xlong,cc_default⟩
  let pair := match loc_result cfg sg with
    | .Twolong hi lo => (hi,lo)
    | .One r => (r,r)
  ⟨[(.xH,.Gfun (.Internal ⟨signature_main,0,[.Lcall sg (.inr (.xO .xH)),
      .Lop (.Oaddshift (.Slsl (mk_shift_amount 4))) [pair.2,pair.1] .R0,.Lreturn]⟩)),
    (.xO .xH,.Gfun (.Internal ⟨sg,0,[.Lop (.Ointconst 3) [] pair.1,.Lop (.Ointconst 9) [] pair.2,
      .Lreturn]⟩))],[.xH],.xH⟩
#guard everywhere longResult 57

/-! ## Loops, memory, tables, floating point and tail calls -/

def sum (x : Int32) : Linear.Program :=
  mainOnly [.Lop (.Ointconst x) [] .R1,.Lop (.Ointconst 0) [] .R4,
    .Llabel .xH,.Lop .Oadd [.R4,.R1] .R4,.Lop (.Oaddimm I32.mone) [.R1] .R1,
    .Lsetstack .R4 .Local 0 .Tint,.Lcond (.Ccompimm .Cgt 0) [.R1] .xH,
    .Lgetstack .Local 0 .Tint .R0,.Lreturn]

def memoryProgram : Linear.Program :=
  mainOnly [.Lop (.Ointconst 271) [] .R1,.Lop (.Oaddrstack 8) [] .R2,
    .Lstore .Mint32 (.Aindexed 0) [.R2] .R1,.Lload .Mint32 (.Ainstack 8) [] .R0,
    .Lop (.Oaddrsymbol .xH 0) [] .R3,.Lstore .Mint32 (.Ainstack 0) [] .R3,
    .Lstore .Mint32 (.Ainstack 4) [] .R2,.Lload .Mint32 (.Ainstack 4) [] .R5,
    .Lload .Mint32 (.Aindexed 0) [.R5] .R5,.Lcond (.Ccomp .Cne) [.R5,.R0] .xH,
    .Lload .Mint32 (.Ainstack 0) [] .R4,.Lcond (.Ccompu .Cne) [.R4,.R3] .xH,
    .Lreturn,.Llabel .xH,.Lop (.Ointconst 0) [] .R0,.Lreturn] 16

/-- The first byte of a stored word shows the byte order. -/
def byteOrder : Linear.Program :=
  mainOnly [.Lop (.Ointconst 0x01020304) [] .R1,.Lstore .Mint32 (.Ainstack 4) [] .R1,
    .Lload .Mint8unsigned (.Ainstack 4) [] .R0,.Lreturn] 8

def tableProgram : Linear.Program :=
  mainOnly [.Lop (.Ointconst 1) [] .R1,.Ljumptable .R1 [.xH,.xO .xH],
    .Llabel .xH,.Lop (.Ointconst 3) [] .R0,.Lreturn,
    .Llabel (.xO .xH),.Lop (.Ointconst 91) [] .R0,.Lreturn]

def floatProgram : Linear.Program :=
  mainOnly [.Lop (.Ointconst 11) [] .R1,.Lop .Ofloatofint [.R1] .F8,
    .Lop .Omulf [.F8,.F8] .F9,.Lsetstack .F9 .Local 0 .Tany64,.Lop .Osingleoffloat [.F8] .F10,
    .Lsetstack .F10 .Local 2 .Tsingle,.Lgetstack .Local 0 .Tany64 .F0,.Lgetstack .Local 2 .Tsingle .F1,
    .Lop .Ofloatofsingle [.F1] .F1,.Lop .Oaddf [.F0,.F1] .F0,.Lop .Ointoffloat [.F0] .R0,.Lreturn]

def tailProgram : Linear.Program :=
  ⟨[(.xH,.Gfun (.Internal ⟨signature_main,8,[.Lop (.Ointconst 47) [] .R0,
      .Lop (.Ointconst 63) [] .R4,.Ltailcall signature_main (.inr (.xO .xH))]⟩)),
    (.xO .xH,.Gfun (.Internal ⟨signature_main,0,[.Lop (.Oaddimm 9) [.R0] .R0,.Lreturn]⟩))],
    [.xH],.xH⟩


#guard everywhere (fun _ => sum 17) 153
#guard everywhere (fun _ => memoryProgram) 271
#guard everywhere (fun _ => tableProgram) 91
#guard everywhere (fun _ => floatProgram) 132
#guard everywhere (fun _ => tailProgram) 56

/-! ## The whole-program check -/

def ltl : LTL.Program :=
  let node (n : Nat) : Pos := Pos.ofNat (10 - n)
  ⟨[(.xH,.Gfun (.Internal ⟨signature_main,8,
    [[.Lop (.Ointconst 5) [] .R0,.Lcall (sigOf [(.Xint,5)]) (.inr (.xO .xH)),.Lbranch (node 2)],
     [.Lreturn]].zipIdx 1 |>.foldl (fun c (b,i) => PTree.set (node i) b c) (PTree.empty _),node 1⟩)),
    (.xO .xH,.Gfun (.Internal ⟨sigOf [(.Xint,5)],0,PTree.set .xH
      [.Lop (.Oaddimm 37) [.R0] .R0,.Lreturn] (PTree.empty _),.xH⟩))],[.xH],.xH⟩

#guard configs.all fun cfg => (ExpandCheck.check cfg 1024 ltl 100).map (·.2) == some 42
/-! With too little stack the expanded program gets stuck. -/
#guard configs.all fun cfg => (ExpandCheck.check cfg 8 ltl 100).isNone
#guard configs.all fun cfg => (ExpandCheck.check cfg 1024 ltl 3).isNone

/-! ## Values that the physical convention loses

   Before expansion a call passes all registers unchanged. The machine
   packs arguments first, so a program that reads a register which holds
   no argument may behave differently after expansion. Such programs are
   the reason why the simulation needs a condition on register use. -/

def leak (arg : List Xtype) (setup read : Linear.Code) : Linear.Program :=
  let sg : Signature := ⟨arg,.Xint,cc_default⟩
  ⟨[(.xH,.Gfun (.Internal ⟨signature_main,0,setup ++ [.Lcall sg (.inr (.xO .xH)),.Lreturn]⟩)),
    (.xO .xH,.Gfun (.Internal ⟨sg,0,read ++ [.Lreturn]⟩))],[.xH],.xH⟩

/-- F0 holds a double at a call whose first two arguments are singles. The
    second one is moved into the upper half of D0. -/
def leakDouble : Linear.Program := leak [.Xsingle,.Xsingle]
  [.Lop (.Ofloatconst (Float.of_bits 0x4010000000000000)) [] .F0,
   .Lop (.Osingleconst (Float32'.of_bits 0x40a00000)) [] .F1] [.Lop .Ointoffloat [.F0] .R0]
#guard configs.all fun cfg => Linear.run cfg leakDouble 20 == some 4
#guard configs.all fun cfg => (runBoth cfg leakDouble).isNone

/-- R0 holds an integer at a call whose only argument is a single. -/
def leakInteger : Linear.Program := leak [.Xsingle]
  [.Lop (.Ointconst 3) [] .R0,.Lop (.Osingleconst (Float32'.of_bits 0x40a00000)) [] .F0] []
#guard configs.map (runBoth · leakInteger) == [none,some 3,some 3,none]

/-! ## Theorems -/

example {ext : ExternalCall} (E : ExternalOk ext) (cfg : Config) (size : Int) (p : Asm.Program) :=
  Expanded.semantics_determinate (cfg := cfg) (size := size) E p

#print axioms Expanded.semantics_determinate
#print axioms Expanded.run_correct
#print axioms ExpandCheck.check_correct

end LCC.ARM.ExpandedTests
