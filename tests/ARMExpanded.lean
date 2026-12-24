/- Run with lake env lean tests/ARMExpanded.lean -/
import LCC.ARM.ExpandedLtl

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

/-! ## The verified backend

   It accepts the programs above, with a static bound on their stack, and
   gives the code of the unchecked compiler. The leaks do not pass. -/

def built (cfg : Config) (size : Int) (p : Linear.Program) : Bool :=
  match ExpandedBackend.build cfg size p, lower cfg p with
  | .ok xp, .ok xp' => decide (xp.prog_defs.length = xp'.prog_defs.length) &&
      (Expanded.run cfg size 4096 xp).isSome && Expanded.run cfg size 4096 xp == Linear.run cfg p 2048
  | _, _ => false

def accepted (p : Config → Linear.Program) (size : Int := 1024) : Bool :=
  configs.all fun cfg => built cfg size (p cfg)

/-- A tail call that states its argument, unlike `tailProgram`. -/
def tailCall : Linear.Program :=
  ⟨[(.xH,.Gfun (.Internal ⟨signature_main,8,[.Lop (.Ointconst 47) [] .R0,
      .Lop (.Ointconst 63) [] .R4,.Ltailcall (sigOf [(.Xint,0)]) (.inr (.xO .xH))]⟩)),
    (.xO .xH,.Gfun (.Internal ⟨sigOf [(.Xint,0)],0,[.Lop (.Oaddimm 9) [.R0] .R0,.Lreturn]⟩))],
    [.xH],.xH⟩

def compiles (cfg : Config) (p : Linear.Program) : Bool := ExpandedBackend.compile cfg p matches .ok _

#guard accepted (callProgram ints false)
#guard accepted (callProgram ints true)
#guard accepted (callProgram mixed false)
#guard accepted (callProgram mixed true)
#guard accepted (callProgram floats false)
#guard accepted longResult
#guard accepted fun _ => sum 17
#guard accepted fun _ => memoryProgram
#guard accepted fun _ => tableProgram
#guard accepted fun _ => floatProgram
#guard accepted fun _ => tailCall

/-! Definitions of variadic functions are outside of the theorem. -/
#guard configs.all fun cfg => !compiles cfg (callProgram mixed false (some 1) cfg)
#guard configs.all fun cfg => !compiles cfg leakDouble && !compiles cfg leakInteger && !compiles cfg tailProgram

/-! Floating point results. In the base EABI a float returns in R0. A
    result of the wrong type, or none at all, is not accepted. -/

def result (ty : Xtype) (code : Linear.Code) (back : Operation) : Linear.Program :=
  let sg : Signature := ⟨[],ty,cc_default⟩
  ⟨[(.xH,.Gfun (.Internal ⟨signature_main,0,[.Lcall sg (.inr (.xO .xH)),.Lop back [.F0] .R0,.Lreturn]⟩)),
    (.xO .xH,.Gfun (.Internal ⟨sg,0,code ++ [.Lreturn]⟩))],[.xH],.xH⟩
def seven : Linear.Code := [.Lop (.Ointconst 7) [] .R3]
#guard accepted fun _ => result .Xsingle (seven ++ [.Lop .Osingleofint [.R3] .F0]) .Ointofsingle
#guard accepted fun _ => result .Xfloat (seven ++ [.Lop .Ofloatofint [.R3] .F0]) .Ointoffloat
/-! The type of the signature counts under the hard-float convention too,
    although F0 is not copied there: callers rely on it. -/
#guard configs.all fun cfg =>
  !compiles cfg (result .Xsingle (seven ++ [.Lop .Ofloatofint [.R3] .F0]) .Ointoffloat)
/-! A caller cannot read the result register of a function without a result. -/
#guard configs.all fun cfg => !compiles cfg (result .Xvoid seven .Ointoffloat)

/-! A value of a known kind through a loop, a spill and a register that the
    callee saves. -/
def loop : Linear.Program :=
  let sg : Signature := ⟨[.Xsingle],.Xsingle,cc_default⟩
  ⟨[(.xH,.Gfun (.Internal ⟨signature_main,0,[.Lop (.Ointconst 5) [] .R4,.Lop .Osingleofint [.R4] .F8,
      .Llabel .xH,.Lop .Omove [.F8] .F0,.Lcall sg (.inr (.xO .xH)),.Lsetstack .F0 .Local 0 .Tsingle,
      .Lgetstack .Local 0 .Tsingle .F1,.Lop .Omove [.F1] .F8,.Lop (.Oaddimm I32.mone) [.R4] .R4,
      .Lcond (.Ccompimm .Cgt 0) [.R4] .xH,.Lop .Ointofsingle [.F8] .R0,.Lreturn]⟩)),
    (.xO .xH,.Gfun (.Internal ⟨sg,0,[.Lop .Oaddfs [.F0,.F0] .F0,.Lreturn]⟩))],[.xH],.xH⟩
#guard accepted fun _ => loop
#guard Linear.run v6 loop 200 == some 160

/-! ### Stack bounds -/

def boundOf (cfg : Config) (p : Linear.Program) : Option Int := do
  let .ok mp := ExpandedBackend.toMach cfg p | none
  StackNeed.bound mp

#guard configs.all fun cfg => boundOf cfg (sum 4) == some 16
#guard configs.all fun cfg => match boundOf cfg (callProgram mixed true none cfg) with
  | some n => built cfg n (callProgram mixed true none cfg) && !built cfg (n-8) (callProgram mixed true none cfg) &&
      !built cfg (n+4) (callProgram mixed true none cfg)
  | none => false

/-- Recursion: compiled, but without a static bound. -/
def countdown : Linear.Program :=
  let sg := sigOf [(.Xint,0)]
  ⟨[(.xH,.Gfun (.Internal ⟨signature_main,0,[.Lop (.Ointconst 5) [] .R0,.Lcall sg (.inr (.xO .xH)),.Lreturn]⟩)),
    (.xO .xH,.Gfun (.Internal ⟨sg,0,[.Lcond (.Ccompimm .Ceq 0) [.R0] .xH,.Lop (.Oaddimm I32.mone) [.R0] .R0,
      .Lcall sg (.inr (.xO .xH)),.Llabel .xH,.Lreturn]⟩))],[.xH],.xH⟩
#guard configs.all fun cfg => compiles cfg countdown && (boundOf cfg countdown).isNone && !built cfg 1024 countdown
/-- A call through a register may reach every function of its signature. -/
def selfPointer : Linear.Program :=
  mainOnly [.Lop (.Oaddrsymbol .xH 0) [] .R12,.Lcall signature_main (.inl .R12),.Lreturn]
#guard configs.all fun cfg => compiles cfg selfPointer && (boundOf cfg selfPointer).isNone

/-! `main` has to exist and to return an integer. -/
#guard configs.all fun cfg => !ExpandedBackend.complete cfg ⟨[],[],.xH⟩
#guard configs.map (ExpandedBackend.complete ·
  ⟨[(.xH,.Gfun (.Internal ⟨⟨[],.Xfloat,cc_default⟩,0,[.Lreturn]⟩))],[.xH],.xH⟩) == [false,true,true,false]

/-! ### From LTL, and separate units -/

#guard configs.all fun cfg => match ExpandedLtl.build cfg 1024 ltl with
  | .ok xp => Expanded.run cfg 1024 200 xp == some 42
  | .error _ => false
#guard configs.all fun cfg => ExpandedLtl.build cfg 8 ltl matches .error _

def units (cfg : Config) : NList Linear.Program :=
  let p := callProgram mixed false none cfg
  let name := Pos.xO .xH
  let stub : Linear.Fundef := .External (.EF_external "helper" (sigOf mixed))
  .ncons ⟨p.prog_defs.take 1 ++ [(name,.Gfun stub)],[.xH,name],.xH⟩ (.nbase ⟨p.prog_defs.drop 1,[name],.xH⟩)
#guard configs.all fun cfg =>
  match compile_units (ExpandedBackend.compile cfg) (units cfg) with
  | .ok ts => (do Expanded.run cfg 1024 400 (← link_list ts)) == some (expected mixed) &&
      ((link_list (units cfg)).map (ExpandedBackend.complete cfg)) == some true
  | .error _ => false

/-! ## Builtins

   The program with a semantics and the printed program both run, except
   that a kept builtin has no run without the outside world. -/

def words (p : Asm.Program) : List (Option Asm.Function) := p.prog_defs.map fun
  | (_,.Gfun (.Internal f)) => some f
  | _ => none

/-- The compiler accepts `p`, prints the code of `Asmexpand` and both forms
    return `n`. -/
def inlined (cfg : Config) (p : Linear.Program) (n : Option Int32) (machine text : Bool := true) : Bool :=
  match ExpandedBackend.build cfg 1024 p, lower cfg p with
  | .ok xp, .ok xp' => n.isSome && decide (words (Inline.renderProgram cfg xp) = words xp') &&
      (!machine || Expanded.run cfg 1024 4096 xp == n) && (!text || Expanded.run cfg 1024 4096 xp' == n)
  | _, _ => false

def longs (n : Nat) : Signature := ⟨List.replicate n .Xlong,.Xlong,cc_default⟩
def pairArg (hi lo : Mreg) : BuiltinArg Loc := .BA_splitlong (.BA (.R hi)) (.BA (.R lo))

/-- Both halves of a 64-bit result, for operands in registers that the
    result may overwrite. -/
def longBuiltin (name : String) (sg : Signature) (regs : List (Mreg × Int32)) (args : List (BuiltinArg Loc))
    (hi lo : Mreg) (value : Int64) : Bool :=
  configs.all fun cfg => [(hi,I64.hiword value),(lo,I64.loword value)].all fun (r,n) =>
    inlined cfg (mainOnly (regs.map (fun (r,n) => .Lop (.Ointconst n) [] r) ++
      [.Lbuiltin (.EF_builtin name sg) args (.BR_splitlong (.BR hi) (.BR lo)),.Lop .Omove [r] .R0,.Lreturn])) (some n)
      (text := !(name == "__builtin_negl" && cfg.thumb))

def operands : List (Mreg × Int32) := [(.R0,0x01234567),(.R1,0x89abcdef),(.R2,0x7edcba98),(.R3,0x89abcdf0)]
def left : Int64 := I64.ofwords 0x01234567 0x89abcdef
def right : Int64 := I64.ofwords 0x7edcba98 0x89abcdf0
def results : List (Mreg × Mreg) := [(.R4,.R5),(.R0,.R1),(.R1,.R0),(.R2,.R0),(.R3,.R2),(.R5,.R2)]
def fourRegs : List (BuiltinArg Loc) := [pairArg .R0 .R1,pairArg .R2 .R3]

#guard results.all fun (h,l) => longBuiltin "__builtin_addl" (longs 2) operands fourRegs h l (left + right)
#guard results.all fun (h,l) => longBuiltin "__builtin_subl" (longs 2) operands fourRegs h l (left - right)
#guard results.all fun (h,l) => longBuiltin "__builtin_negl" (longs 1) operands [pairArg .R0 .R1] h l (-left)
#guard results.all fun (h,l) => longBuiltin "__builtin_bswap64" (longs 1) operands [pairArg .R0 .R1] h l
  (I64.ofwords 0xefcdab89 0x67452301)
#guard results.all fun (h,l) => longBuiltin "__builtin_mull" ⟨[.Xint,.Xint],.Xlong,cc_default⟩ operands
  [.BA (.R .R1),.BA (.R .R2)] h l (I64.repr (0x89abcdef * 0x7edcba98))
#guard configs.all fun cfg => inlined cfg (mainOnly [.Lop (.Ointconst 0x01020304) [] .R1,
  .Lbuiltin (.EF_builtin "__builtin_bswap32" ⟨[.Xint],.Xint,cc_default⟩) [.BA (.R .R1)] (.BR .R0),.Lreturn])
  (some 0x04030201)
#guard configs.all fun cfg => inlined cfg (mainOnly [.Lop (.Ointconst 144) [] .R1,.Lop .Ofloatofint [.R1] .F1,
  .Lbuiltin (.EF_builtin "__builtin_fsqrt" ⟨[.Xfloat],.Xfloat,cc_default⟩) [.BA (.R .F1)] (.BR .F2),
  .Lop .Ointoffloat [.F2] .R0,.Lreturn]) (some 12)

/-! ### Block copies

   The expected value is that of byte loads and stores. -/

def at4 (base : Int32) (n : Nat) : List Int32 := (List.range n).map fun i => base + 4 * BitVec.ofNat 32 i

/-- Copy `sz` bytes from offset 8 to offset 88 of the frame. -/
def copying (cfg : Config) (sz : Nat) (copy : Linear.Code) : Linear.Program :=
  mainOnly ((at4 8 ((sz+3)/4 + 1)).flatMap (fun a => [.Lop (.Ointconst (0x01050b17 * a + 0x40302010)) [] .R1,
      .Lstore .Mint32 (.Ainstack a) [] .R1,.Lstore .Mint32 (.Ainstack (a+80)) [] .R1]) ++
    (at4 88 ((sz+3)/4 + 1)).flatMap (fun a => [.Lop (.Ointconst (0x35791 * a)) [] .R1,
      .Lstore .Mint32 (.Ainstack a) [] .R1]) ++ copy ++ [.Lop (.Ointconst 0) [] .R0] ++
    (at4 88 ((sz+3)/4 + 1)).flatMap (fun a => [.Lload .Mint32 (.Ainstack a) [] .R1,
      .Lop .Omul [.R0,.R5] .R0,.Lop .Oadd [.R0,.R1] .R0]) ++ [.Lreturn]) (if cfg.thumb then 176 else 168)

def byBytes (sz : Nat) : Linear.Code := .Lop (.Ointconst 31) [] .R5 :: (List.range sz).flatMap fun i =>
  [.Lload .Mint8unsigned (.Ainstack (8 + BitVec.ofNat 32 i)) [] .R1,
   .Lstore .Mint8unsigned (.Ainstack (88 + BitVec.ofNat 32 i)) [] .R1]

def place (r : Option Mreg) (a : Int32) : Linear.Code × BuiltinArg Loc :=
  match r with
  | some r => ([.Lop (.Oaddrstack a) [] r],.BA (.R r))
  | none => ([],.BA_addrstack a)

def block (sz al : Nat) (dst src : Option Mreg) : Linear.Code :=
  let (a,d) := place dst 88
  let (b,s) := place src 8
  [.Lop (.Ointconst 31) [] .R5] ++ a ++ b ++ [.Lbuiltin (.EF_memcpy sz al) [d,s] .BR_none]

def copies (sz al : Nat) (dst src : Option Mreg) : Bool :=
  configs.all fun cfg => inlined cfg (copying cfg sz (block sz al dst src))
    (Linear.run cfg (copying cfg sz (byBytes sz)) 4096)

def homes : List (Option Mreg × Option Mreg) :=
  [(none,none),(some .R2,none),(none,some .R3),(some .R2,some .R3),(some .R3,some .R2),(some .R4,some .R12),
   (some .R12,some .R4)]
#guard homes.all fun (d,s) => copies 12 4 d s && copies 32 8 d s
#guard homes.all fun (d,s) => copies 40 8 d s && copies 36 2 d s
#guard [(0,1),(0,4),(1,1),(3,1),(6,2),(7,1),(28,4),(30,2),(32,1),(33,1),(48,4),(64,8)].all fun (sz,al) =>
  copies sz al none none && copies sz al (some .R4) (some .R0)
/-! A size that is no multiple of the alignment. -/
#guard configs.all fun cfg => !compiles cfg (copying cfg 6 (block 6 4 none none))

/-! ### Volatile accesses and annotated values

   The machine keeps an access as an event. The printed loads and stores
   run like those of a memory that is not volatile. -/

def volatile (c : MemoryChunk) (addr : BuiltinArg Loc) (setup : Linear.Code) : Linear.Program :=
  mainOnly (setup ++ [.Lop (.Ointconst 0x0181) [] .R1,
    .Lbuiltin (.EF_vstore c) [addr,.BA (.R .R1)] .BR_none,.Lbuiltin (.EF_vload c) [addr] (.BR .R0),.Lreturn]) 5000
def addresses : List (Linear.Code × BuiltinArg Loc) :=
  [([],.BA_addrstack 16),([],.BA_addrstack 4800),([.Lop (.Oaddrstack 24) [] .R3],.BA (.R .R3)),
   ([.Lop (.Oaddrstack 24) [] .R3],.BA_addptr (.BA (.R .R3)) (.BA_int 8)),
   ([.Lop (.Oaddrstack 24) [] .R3],.BA_addptr (.BA (.R .R3)) (.BA_int 4720))]
def volatileRuns (c : MemoryChunk) (n : Int32) : Bool :=
  configs.all fun cfg => addresses.all fun (setup,a) =>
    match ExpandedBackend.build cfg 8192 (volatile c a setup), lower cfg (volatile c a setup) with
    | .ok xp, .ok xp' => decide (words (Inline.renderProgram cfg xp) = words xp') &&
        Expanded.run cfg 8192 100 xp' == some n && (Expanded.run cfg 8192 100 xp).isNone
    | _, _ => false
#guard volatileRuns .Mint32 0x181 && volatileRuns .Mint8unsigned 0x81 && volatileRuns .Mint8signed (-127) &&
  volatileRuns .Mint16unsigned 0x181 && volatileRuns .Mint16signed 0x181

/-- One name for two registers, and the same register. -/
def annotated (a b : Mreg) (ty : Typ) : Linear.Program :=
  mainOnly [.Lop (.Ointconst 5) [] .R0,.Lop (.Ointconst 6) [] .R1,.Lop .Ofloatofint [.R1] .F1,
    .Lbuiltin (.EF_annot_val .xH "value %1" ty) [.BA (.R a)] (.BR b),.Lreturn]
#guard configs.all fun cfg => [(.R0,.R0,.Tint),(.R1,.R0,.Tint),(.F1,.F0,.Tfloat)].all fun (a,b,ty) =>
  match ExpandedBackend.build cfg 64 (annotated a b ty), lower cfg (annotated a b ty) with
  | .ok xp, .ok xp' => decide (words (Inline.renderProgram cfg xp) = words xp')
  | _, _ => false

/-! `__builtin_bswap16` takes its argument modulo 2^16, which `rev16` does not. -/
def half (n : Int32) : Linear.Program :=
  mainOnly [.Lop (.Ointconst n) [] .R1,
    .Lbuiltin (.EF_builtin "__builtin_bswap16" ⟨[.Xint16unsigned],.Xint16unsigned,cc_default⟩) [.BA (.R .R1)] (.BR .R0),.Lreturn]
#guard configs.all fun cfg => [((0x1234 : Int32),(0x3412 : Int32)),(0x10000,0),(0xabcd0080,0x8000)].all fun (n,r) =>
  match ExpandedBackend.build cfg 64 (half n) with
  | .ok xp => Expanded.run cfg 64 64 xp == some r
  | _ => false
#guard Builtins.function v7a .BI_i16_bswap [.Vint 0x10000] == some (.Vint 0)

/-! Builtins without a meaning in CompCert are calls of external functions
    for the semantics. Their text is that of `Asmexpand`. -/
def one (name : String) (args : List (BuiltinArg Loc)) (res : BuiltinRes Mreg) : Linear.Program :=
  mainOnly [.Lop (.Ointconst 1) [] .R1,.Lop (.Ointconst 2) [] .R2,.Lbuiltin (.EF_builtin name ⟨args.map (fun | .BA _ => .Xint | _ => .Xlong),
    match res with | .BR_none => .Xvoid | _ => .Xint,cc_default⟩) args res,.Lop (.Ointconst 0) [] .R0,.Lreturn]
def externals : List (String × List (BuiltinArg Loc) × BuiltinRes Mreg) :=
  (["clz","clzl","ctz","ctzl","read16_reversed","read32_reversed"].map fun n => (n,[.BA (.R .R1)],.BR .R0)) ++
  (["clzll","ctzll"].map fun n => (n,[.BA_splitlong (.BA (.R .R1)) (.BA (.R .R2))],.BR .R3)) ++
  (["write16_reversed","write32_reversed"].map fun n => (n,[.BA (.R .R1),.BA (.R .R2)],.BR_none)) ++
  (["membar","dmb","dsb","isb","nop"].map fun n => (n,[],.BR_none))
#guard configs.all fun cfg => externals.all fun (n,args,res) =>
  let p := one ("__builtin_" ++ n) args res
  match ExpandedBackend.build cfg 64 p, lower cfg p with
  | .ok xp, .ok xp' => decide (words (Inline.renderProgram cfg xp) = words xp')
  | _, _ => false
/-! `va_start` and unknown builtins are refused. -/
#guard configs.all fun cfg => ["va_start","frobnicate"].all fun n =>
  !compiles cfg (one ("__builtin_" ++ n) [.BA (.R .R1)] .BR_none)

/-! ## Theorems -/

/-- No premise about the program or its runs beside the accepted compilation.
    External calls have the meaning that `Events` gives them. -/
example (cfg : Config) (size : Int) (p : LTL.Program) (xp : Asm.Program) (h : ExpandedLtl.build cfg size p = .ok xp) :
    ForwardSimulation (LTL.semantics cfg (Events.external_call cfg Events.syscalls) p)
      (Expanded.semantics cfg (Events.external_call cfg Events.syscalls) size xp) ∧
    BackwardSimulation (LTL.semantics cfg (Events.external_call cfg Events.syscalls) p)
      (Expanded.semantics cfg (Events.external_call cfg Events.syscalls) size xp) :=
  ⟨ExpandedLtl.events_forward Events.syscalls_ok h,ExpandedLtl.events_backward Events.syscalls_ok h⟩

/-- The text is that of the expansion after CompCert's `Asmexpand`. -/
example (cfg : Config) (p : LTL.Program) (xp : Asm.Program) (h : ExpandedLtl.compile cfg p = .ok xp) :
    ExpandCheck.compile cfg p = .ok (Inline.renderProgram cfg xp) := ExpandedLtl.compile_eq h

example {ext : ExternalCall} (E : ExternalOk ext) (cfg : Config) (size : Int) (p : Asm.Program) :=
  Expanded.semantics_determinate (cfg := cfg) (size := size) E p

#print axioms Expanded.semantics_determinate
#print axioms Expanded.run_correct
#print axioms ExpandCheck.check_correct
#print axioms Events.external_ok
#print axioms Events.external_known
#print axioms Expanded.arith_run
#print axioms Expanded.memcpy_run
#print axioms Expanded.inline_run
#print axioms Kinds.program_correct
#print axioms OneStack.program_correct
#print axioms StackNeed.fits
#print axioms Flat.expansion_correct
#print axioms ExpandedBackend.compile_forward
#print axioms ExpandedBackend.compile_backward
#print axioms ExpandedBackend.behavior_improves
#print axioms ExpandedBackend.same_behaviors
#print axioms ExpandedBackend.build_same_behaviors
#print axioms ExpandedBackend.separate_correct
#print axioms ExpandedLtl.compile_backward
#print axioms ExpandedLtl.build_forward
#print axioms ExpandedLtl.build_backward
#print axioms ExpandedLtl.build_same_behaviors
#print axioms ExpandedLtl.separate_correct
#print axioms ExpandedLtl.compile_eq
#print axioms ExpandedLtl.events_forward
#print axioms ExpandedLtl.events_backward
#print axioms ExpandedLtl.events_same_behaviors

end LCC.ARM.ExpandedTests
