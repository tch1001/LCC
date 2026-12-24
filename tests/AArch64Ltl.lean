/- Run with lake env lean tests/AArch64Ltl.lean -/
import LCC.AArch64.LtlBackend
import LCC.AArch64.Linearizeaux

namespace LCC.AArch64
open LtlBackend Smallstep Target

@[reducible] private def options (g : Bool) : CompilerOptions where
  optimForSize := false
  propagateFloatConstants := true
  generateFloatConstants := true
  vaStrict := false
  optimTailcalls := false
  optimConstprop := false
  optimCSE := false
  optimRedundancy := false
  thumb := false
  debug := g

private def symbols : Asmgen.Symbols := { relocatable := fun _ => false, aligned := fun _ _ => true }

private def relocation := Asm.Relocation.ofLow fun _ _ ofs => I64.zero_ext 12 ofs

/-- Independent execution of the generated, unexpanded assembly. -/
private def runTarget (ge : Asm.Genv) (rs : Asm.Regset) (m : Mem) : Nat → Option Int32
  | 0 => none
  | fuel + 1 => do
    if rs .PC = Vnullptr then
      let .Vint n := rs (.IR .X0) | none
      if rs .SP = Vnullptr then some n else none
    else
      let .Vptr b ofs := rs .PC | none
      let some (.Internal f) := LCC.Genv.find_funct_ptr ge b | none
      let i ← Asm.find_instr (POfs.unsigned ofs) f.fn_code
      let .Next rs' m' := Asm.exec_instr relocation ge f i rs m | none
      runTarget ge rs' m' fuel

private def runTargetProgram (tp : Asm.Program) : Option Int32 := do
  let ge := LCC.Genv.globalenv tp
  let m ← LCC.Genv.init_mem tp
  let rs : Asm.Regset := fun
    | .PC => LCC.Genv.symbol_address ge tp.prog_main 0
    | .SP | .IR .X30 => Vnullptr
    | _ => .Vundef
  runTarget ge rs m 8192

/-- The Linear program obtained from LTL and the assembly obtained from it
    are executed by two unrelated interpreters. -/
private def run (a : Archi.AbiKind) (g : Bool) (p : LTL.program) : Option Int32 := do
  let _ : ABI := ⟨a⟩
  let _ : CompilerOptions := options g
  let .ok lp := lower p | none
  let .ok tp := compile symbols p | none
  let n ← Linear.run lp 2048
  let actual ← runTargetProgram tp
  if n = actual then some n else none

private def runAll (p : LTL.program) : Option Int32 := do
  let r ← run .AAPCS64 false p
  if [run .AAPCS64 true p, run .Apple false p, run .Apple true p].all (· == some r)
  then some r else none

private def node (n : Nat) : LTL.node := Pos.ofNat n

private def func (sg : Signature) (size : Int) (blocks : List (Nat × LTL.bblock)) :
    LTL.Function :=
  ⟨sg, size, blocks.foldl (fun t (n, b) => PTree.set (node n) b t) (PTree.empty _), node 1⟩

private def mainOnly (blocks : List (Nat × LTL.bblock)) (size : Int := 0) : LTL.program :=
  ⟨[(.xH, .Gfun (.Internal (func signature_main size blocks)))], [.xH], .xH⟩

/-- A loop whose blocks are numbered out of order, with branches to
    branches for Tunneling and an unreachable block. -/
private def sum (n : Int32) : LTL.program := mainOnly [
  (1, [.Lop (.Ointconst n) [] .R1, .Lop (.Ointconst 0) [] .R19, .Lbranch (node 9)]),
  (2, [.Lop .Oadd [.R19, .R1] .R19, .Lop (.Oaddimm I32.mone) [.R1] .R1, .Lbranch (node 7)]),
  (3, [.Lgetstack .Local 0 .Tint .R0, .Lreturn]),
  (4, [.Lcond (.Ccompimm .Cgt 0) [.R1] (node 2) (node 8)]),
  (5, [.Lop (.Ointconst 1) [] .R0, .Lreturn]),
  (6, [.Lbranch (node 4)]),
  (7, [.Lbranch (node 6)]),
  (8, [.Lsetstack .R19 .Local 0 .Tint, .Lbranch (node 3)]),
  (9, [.Lbranch (node 7)])]

/-- Both successors of the condition are the same after tunneling. -/
private def sameTargets : LTL.program := mainOnly [
  (1, [.Lop (.Ointconst 5) [] .R0, .Lcond (.Ccompimm .Ceq 5) [.R0] (node 2) (node 3)]),
  (2, [.Lbranch (node 3)]), (3, [.Lop (.Oaddimm 6) [.R0] .R0, .Lreturn])]

private def table (i : Int32) : LTL.program := mainOnly [
  (1, [.Lop (.Ointconst i) [] .R1, .Ljumptable .R1 [node 2, node 3, node 4, node 2]]),
  (2, [.Lop (.Ointconst 30) [] .R0, .Lbranch (node 5)]),
  (3, [.Lop (.Ointconst 31) [] .R0, .Lbranch (node 5)]),
  (4, [.Lop (.Ointconst 32) [] .R0, .Lbranch (node 5)]),
  (5, [.Lop (.Oaddimm 100) [.R0] .R0, .Lreturn])]

private def helperSig : Signature := ⟨[.Xint, .Xint], .Xint, cc_default⟩
private def helper : Ident := .xO .xH

/-- Recursive gcd with a tail call. -/
private def gcd : LTL.Function := func helperSig 0 [
  (1, [.Lcond (.Ccompimm .Ceq 0) [.R1] (node 2) (node 3)]),
  (2, [.Lreturn]),
  (3, [.Lop .Odiv [.R0, .R1] .R2, .Lop .Omulsub [.R0, .R2, .R1] .R3,
    .Lop .Omove [.R1] .R0, .Lop .Omove [.R3] .R1, .Ltailcall helperSig (.inr helper)])]

private def gcdMain : LTL.Function := func signature_main 0 [
  (1, [.Lop (.Ointconst 1071) [] .R0, .Lop (.Ointconst 462) [] .R1,
    .Lop (.Ointconst 1000) [] .R20, .Lcall helperSig (.inr helper), .Lbranch (node 2)]),
  (2, [.Lop .Oadd [.R0, .R20] .R0, .Lreturn])]

private def gcdProgram : LTL.program :=
  ⟨[(.xH, .Gfun (.Internal gcdMain)), (helper, .Gfun (.Internal gcd))], [.xH], .xH⟩

#guard runAll (sum 17) == some 153
#guard runAll (sum 0) == some 0
#guard runAll sameTargets == some 11
#guard runAll (table 0) == some 130
#guard runAll (table 2) == some 132
#guard runAll (table 3) == some 130
#guard (runAll (table 4)).isNone
#guard runAll gcdProgram == some 1021

/-- One unit declares a helper. The second unit supplies its implementation. -/
private def split : NList LTL.program :=
  .ncons ⟨[(.xH, .Gfun (.Internal gcdMain)),
      (helper, .Gfun (.External (.EF_external "gcd" helperSig)))], [.xH, helper], .xH⟩
    (.nbase ⟨[(helper, .Gfun (.Internal gcd))], [helper], .xH⟩)

private def runUnits (a : Archi.AbiKind) (ps : NList LTL.program) : Option Int32 := do
  let _ : ABI := ⟨a⟩
  let _ : CompilerOptions := options true
  let .ok ts := compileUnits (compile symbols) ps | none
  runTargetProgram (← link_list ts)

#guard runUnits .AAPCS64 split == some 1021
#guard runUnits .Apple split == some 1021
#guard (runUnits .Apple (.ncons (sum 3) (.nbase (sum 3)))).isNone

/-- An enumeration that forgets a reachable block or repeats one is refused. -/
private def rejects (e : LTL.Function → List LTL.node) : Bool :=
  letI : ABI := ⟨.AAPCS64⟩
  match @Linearize.transf_program ⟨fun f _ => e f⟩ (sum 3) with
  | .ok _ => false
  | .error _ => true

#guard rejects fun _ => [node 1, node 2]
#guard rejects fun _ => [1, 2, 3, 4, 6, 7, 8, 9, 1].map node
#guard !rejects fun _ => [1, 2, 3, 4, 6, 7, 8, 9].map node

example [abi : ABI] [CompilerOptions] [Linearize.EnumerationOracle] [ExternalCalls]
    (syms : Asmgen.Symbols) (rel : Asm.Relocation) (p : LTL.program) (tp : Asm.Program)
    (h : compile syms p = .ok tp) :
    ForwardSimulation (LTL.semantics p) (Asm.semantics abi.kind rel tp) ∧
    BackwardSimulation (LTL.semantics p) (Asm.semantics abi.kind rel tp) :=
  ⟨compile_forward rel h, compile_backward rel h⟩

#print axioms eval_operation_lessdef
#print axioms Tunnelingproof.transf_program_correct
#print axioms Linearizeproof.transf_program_correct
#print axioms CleanupLabelsproof.transf_program_correct
#print axioms Debugvarproof.transf_program_correct
#print axioms LTL.semantics_receptive
#print axioms lower_verified
#print axioms LtlBackend.verified
#print axioms LtlBackend.compile_forward
#print axioms LtlBackend.compile_backward
#print axioms LtlBackend.separate_correct

end LCC.AArch64
