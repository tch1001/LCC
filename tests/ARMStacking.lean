/- Run with lake env lean tests/ARMStacking.lean -/
import LCC.ARM.LinearLink

namespace LCC.ARM.StackingTests

open LinearBackend Smallstep

/-- Soft-float little-endian, hard-float little-endian, hard-float
    big-endian Thumb, and soft-float big-endian. -/
def v6 : Config := ⟨.armv6, false, .eabi, false, by decide⟩
def v7a : Config := ⟨.armv7a, false, .hardfloat, false, by decide⟩
def v7m : Config := ⟨.armv7m, true, .hardfloat, true, by decide⟩
def v7r : Config := ⟨.armv7r, true, .eabi, false, by decide⟩
def configs : List Config := [v6,v7a,v7m,v7r]

/-- Independent execution of the generated assembly. It is not used by
    LinearBackend.check or by its proof. -/
def runTarget (cfg : Config) (tp : Asm.Program) : Option Int32 := do
  Asm.run cfg (Genv.globalenv tp) 4096 (← Asm.initial_state cfg tp)

def runBoth (cfg : Config) (p : Linear.Program) : Option Int32 := do
  let (tp,n) ← check cfg p 2048
  let actual ← runTarget cfg tp
  if n = actual then some n else none

def everywhere (p : Config → Linear.Program) (n : Int32) : Bool :=
  configs.all fun cfg => runBoth cfg (p cfg) == some n

def compiles (cfg : Config) (p : Linear.Program) : Bool :=
  match compile cfg p with
  | .ok _ => true
  | .error _ => false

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

/-! The locations really differ between the ABIs and byte orders. -/
#guard (loc_arguments v7a (sigOf mixed)).countP onStack == 2
#guard (loc_arguments v6 (sigOf mixed)).countP onStack == 6
#guard (loc_arguments v7m (sigOf mixed (some 1))) == loc_arguments v7r (sigOf mixed)
#guard (loc_arguments v7a (sigOf mixed))[2]? == some (.Twolong (.R .R3) (.R .R2))
#guard (loc_arguments v7m (sigOf mixed))[2]? == some (.Twolong (.R .R2) (.R .R3))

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

def globalProgram : Linear.Program :=
  ⟨[(.xO .xH,.Gvar ⟨(),[.Init_int64 0x0000000500000009,.Init_addrof (.xO .xH) 4],false,false⟩),
    (.xH,.Gfun (.Internal ⟨signature_main,0,[.Lop (.Oaddrsymbol (.xO .xH) 0) [] .R1,
      .Lload .Mint32 (.Aindexed 8) [.R1] .R2,.Lload .Mint32 (.Aindexed 0) [.R2] .R0,.Lreturn]⟩))],
    [.xH],.xH⟩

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
#guard everywhere (fun _ => sum 42) 903
#guard everywhere (fun _ => memoryProgram) 271
#guard runBoth v6 byteOrder == some 4 && runBoth v7a byteOrder == some 4
#guard runBoth v7m byteOrder == some 1 && runBoth v7r byteOrder == some 1
#guard runBoth v7a globalProgram == some 5 && runBoth v7r globalProgram == some 9
#guard everywhere (fun _ => tableProgram) 91
#guard everywhere (fun _ => floatProgram) 132
#guard everywhere (fun _ => tailProgram) 56

/-! ## Rejected translations and runs -/

#guard configs.all fun cfg => !compiles cfg (mainOnly [.Lop .Oadd [.R0] .R0,.Lreturn])
#guard configs.all fun cfg => !compiles cfg (mainOnly [.Lsetstack .R1 .Incoming 0 .Tint,.Lreturn])
#guard configs.all fun cfg => !compiles cfg (mainOnly [.Lreturn] I32.max_unsigned)
#guard configs.all fun cfg => !compiles cfg (mainOnly [.Lgetstack .Local 1 .Tfloat .F0,.Lreturn])
/- As in CompCert, a 32-bit slot of unknown type is never loaded into a VFP register. -/
#guard configs.all fun cfg => !compiles cfg (mainOnly [.Lgetstack .Local 0 .Tany32 .F0,.Lreturn])
#guard !compiles v6 (mainOnly [.Ltailcall (sigOf ints) (.inr .xH)])
#guard (check v6 (sum 17) 8).isNone
#guard (check v7a (mainOnly [.Llabel .xH,.Lgoto .xH]) 70).isNone
#guard (check v7m (mainOnly [.Lgoto .xH]) 8).isNone
#guard (check v7r (mainOnly [.Lcall (sigOf ints) (.inr .xH)]) 30).isNone
#guard (check v7a (mainOnly [.Lreturn]) 12).isNone
#guard (check v7a (mainOnly [.Lload .Mint32 (.Ainstack 0) [] .R0,.Lreturn]) 7).isNone
#guard (check v7a (mainOnly [.Lop (.Ointconst 8) [] .R0,.Lreturn]) 0).isNone
#guard (check v7a ⟨[],[],.xH⟩ 20).isNone

def builtinOnly : Linear.Program :=
  mainOnly [.Lbuiltin (.EF_debug .xH .xH []) [] .BR_none,.Lop (.Ointconst 1) [] .R0,.Lreturn]
def callsUnknown : Linear.Program :=
  ⟨[(.xH,.Gfun (.Internal ⟨signature_main,0,[.Lcall signature_main (.inr (.xO .xH)),.Lreturn]⟩)),
    (.xO .xH,.Gfun (.External (.EF_external "unknown" signature_main)))],[.xH,.xO .xH],.xH⟩
#guard configs.all fun cfg => compiles cfg builtinOnly && (check cfg builtinOnly 20).isNone
#guard configs.all fun cfg => compiles cfg callsUnknown && (check cfg callsUnknown 20).isNone

/-! ## Separate compilation -/

/-- One unit declares the callee. The second unit supplies it. -/
def split (args : List Arg) (indirect : Bool) (cfg : Config) : NList Linear.Program :=
  let p := callProgram args indirect none cfg
  let name := Pos.xO .xH
  let stub : Linear.Fundef := .External (.EF_external "helper" (sigOf args))
  .ncons ⟨p.prog_defs.take 1 ++ [(name,.Gfun stub)],[.xH,name],.xH⟩
    (.nbase ⟨p.prog_defs.drop 1,[name],.xH⟩)

def runUnits (cfg : Config) (ps : NList Linear.Program) : Option Int32 := do
  let .ok ts := compile_units cfg ps | none
  let tp ← link_list ts
  let p ← link_list ps
  let source ← Linear.run cfg p 400
  let actual ← runTarget cfg tp
  if source = actual then some actual else none

#guard configs.all fun cfg => runUnits cfg (split mixed false cfg) == some (expected mixed)
#guard configs.all fun cfg => runUnits cfg (split ints true cfg) == some (expected ints)
#guard configs.all fun cfg => (runUnits cfg (.ncons tailProgram (.nbase tailProgram))).isNone
#guard (runUnits v7a (.ncons (sum 4) (.nbase ⟨[],[],.xO .xH⟩))).isNone

def dataUnit (init : List InitData) : Linear.Program := ⟨[(.xO .xH,.Gvar ⟨(),init,false,false⟩)],[.xO .xH],.xH⟩
def sizeOf (p q : Linear.Program) : Option Int := do
  let r ← link p q
  let (_,.Gvar v) ← r.prog_defs[0]? | none
  return init_data_list_size v.gvar_init
/-! An address takes four bytes, so a common symbol of eight is no match. -/
#guard sizeOf (dataUnit [.Init_space 4]) (dataUnit [.Init_addrof .xH 0]) == some 4
#guard sizeOf (dataUnit [.Init_space 8]) (dataUnit [.Init_addrof .xH 0]) == none
#guard sizeOf (dataUnit []) (dataUnit [.Init_int8 3]) == some 1
#guard sizeOf (dataUnit [.Init_int8 3]) (dataUnit [.Init_int8 3]) == none

/-! ## Theorems -/

example {ext : ExternalCall} (E : ExternalOk ext) (cfg : Config) (p : Linear.Program)
    (tp : Asm.Program) (tr : compile cfg p = .ok tp) :
    ForwardSimulation (Linear.semantics cfg ext p) (Asm.semantics cfg ext tp) ∧
    BackwardSimulation (Linear.semantics cfg ext p) (Asm.semantics cfg ext tp) :=
  ⟨compile_forward E tr,compile_backward E tr⟩

#print axioms Inject.storev
#print axioms Lineartyping.step_preserved
#print axioms Stacking.enter
#print axioms Stacking.leave
#print axioms Stacking.step_simulation
#print axioms Stacking.transf_program_correct
#print axioms Backward.forward_to_backward_simulation
#print axioms Linear.semantics_receptive
#print axioms Asm.semantics_determinate
#print axioms compile_forward
#print axioms compile_backward
#print axioms LinearBackend.behavior_improves
#print axioms same_behaviors
#print axioms Linear.advance_sound
#print axioms Linear.advance_unique
#print axioms Linear.run_correct
#print axioms check_correct
#print axioms transform_link
#print axioms compile_link
#print axioms separate_correct
#print axioms separate_execution

end LCC.ARM.StackingTests
