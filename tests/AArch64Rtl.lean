/- Run with lake env lean tests/AArch64Rtl.lean -/
import LCC.AArch64.AsmRun
import LCC.AArch64.LinearRun
import LCC.AArch64.Linearizeaux
import LCC.AArch64.Regalloc
import LCC.AArch64.Inliningaux
import LCC.AArch64.OptBackend
import LCC.AArch64.RtlRun

namespace LCC.AArch64
open RtlBackend Smallstep Target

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

/-- Run RTL, the allocated Linear code and the assembly in three evaluators
    with separate semantics and require the same result. -/
private def run (a : Archi.AbiKind) (g : Bool) (p : RTL.program) : Option Int32 := do
  let _ : ABI := ⟨a⟩
  let _ : CompilerOptions := options g
  let .ok ltl := Allocation.transf_program p | none
  let .ok linear := LtlBackend.lower ltl | none
  let .ok asm := compile symbols p | none
  let n ← (RTL.evaluator p).run 20000
  if Linear.run linear 60000 = some n ∧ (Asm.evaluator relocation asm).run 60000 = some n
  then some n else none

private def runAll (p : RTL.program) : Option Int32 := do
  let r ← run .AAPCS64 false p
  if run .Apple true p = some r then some r else none

private def pos (n : Nat) : Pos := Pos.ofNat n

private def func (sg : Signature) (params : List Nat) (size : Int)
    (code : List (Nat × RTL.Instruction)) : RTL.Function :=
  ⟨sg, params.map pos, size,
    code.foldl (fun t (n, i) => PTree.set (pos n) i t) (PTree.empty _), pos 1⟩

private def program (fs : List RTL.Function) : RTL.program :=
  ⟨fs.zipIdx.map fun (f, i) => (pos (i + 1), .Gfun (.Internal f)),
    (List.range fs.length).map fun i => pos (i + 1), pos 1⟩

private def int (n : Int32) (r succ : Nat) : RTL.Instruction :=
  .Iop (.Ointconst n) [] (pos r) (pos succ)
private def op (o : Operation) (args : List Nat) (r succ : Nat) : RTL.Instruction :=
  .Iop o (args.map pos) (pos r) (pos succ)
private def ret (r : Nat) : RTL.Instruction := .Ireturn (some (pos r))
private def cond (c : Condition) (args : List Nat) (yes no : Nat) : RTL.Instruction :=
  .Icond c (args.map pos) (pos yes) (pos no)

private def sig (n : Nat) (t : Xtype := .Xint) (r : Xtype := t) : Signature :=
  ⟨List.replicate n t, r, cc_default⟩

/-- Doubly recursive, with values that live across calls. -/
private def fib : RTL.program := program [
  func signature_main [] 0 [(1, int 13 1 2),
    (2, .Icall (sig 1) (.inr (pos 2)) [pos 1] (pos 2) (pos 3)), (3, ret 2)],
  func (sig 1) [1] 0 [(1, cond (.Ccompimm .Clt 2) [1] 2 3), (2, ret 1),
    (3, op (.Oaddimm (-1)) [1] 2 4),
    (4, .Icall (sig 1) (.inr (pos 2)) [pos 2] (pos 3) (pos 5)),
    (5, op (.Oaddimm (-2)) [1] 4 6),
    (6, .Icall (sig 1) (.inr (pos 2)) [pos 4] (pos 5) (pos 7)),
    (7, op .Oadd [3, 5] 6 8), (8, ret 6)]]

/-- Defines n variables in a row and then adds all of them: more than there
    are registers, so that the allocator has to spill. -/
private def pressure (n : Nat) : RTL.program :=
  let defs := (List.range n).map fun (i : Nat) => (i + 1, int (I32.repr (i * i + 1)) (i + 2) (i + 2))
  let sums := (List.range n).map fun i =>
    (n + i + 2, op (.Oaddshift .Slsl ⟨1, by decide⟩) [1, i + 2] 1 (n + i + 3))
  program [func signature_main [] 0 (defs ++ (n + 1, int 0 1 (n + 2)) :: sums ++ [(2 * n + 2, ret 1)])]

/-- The same with double-precision variables that live across a call. -/
private def floatPressure (n : Nat) : RTL.program :=
  let defs := (List.range n).map fun (i : Nat) =>
    (2 * i + 1, int (I32.repr (3 * i + 1)) 1 (2 * i + 2)) ::
      [(2 * i + 2, op .Ofloatofint [1] (i + 5) (2 * i + 3))]
  let k := 2 * n
  let sums := (List.range n).map fun i => (k + i + 3, op .Oaddf [3, i + 5] 3 (k + i + 4))
  program [
    func signature_main [] 0 (defs.flatten ++ [
      (k + 1, .Icall (sig 0 .Xfloat) (.inr (pos 2)) [] (pos 3) (pos (k + 2))),
      (k + 2, .Inop (pos (k + 3)))] ++ sums ++
      [(k + n + 3, op .Ointoffloat [3] 2 (k + n + 4)), (k + n + 4, ret 2)]),
    func (sig 0 .Xfloat) [] 0 [(1, op (.Ofloatconst (Float.of_int 1000)) [] 1 2), (2, ret 1)]]

/-- Twelve parameters, of which the last ones are passed on the stack. The
    recursive call rotates them, a parallel move with a cycle. -/
private def rotate : RTL.program :=
  let regs := (List.range 12).map (· + 1)
  let sg := sig 12
  program [
    func signature_main [] 0 ((regs.map fun (r : Nat) => (r, int (I32.repr r) r (r + 1))) ++
      [(13, .Icall sg (.inr (pos 2)) (regs.map pos) (pos 13) (pos 14)), (14, ret 13)]),
    func sg (regs) 0 [
      (1, cond (.Ccompimm .Ceq 5) [1] 2 4),
      (2, op (.Oshift .Slsl ⟨4, by decide⟩) [12] 13 3), (3, op .Oadd [13, 9] 14 6),
      (4, .Icall sg (.inr (pos 2)) ((regs.drop 1 ++ [1]).map pos) (pos 15) (pos 5)),
      (5, op .Oadd [15, 12] 14 6),
      (6, ret 14)]]

/-- Euclid's algorithm on 64-bit integers as a tail call swapping parameters. -/
private def gcd : RTL.program :=
  let sg := sig 2 .Xlong
  program [
    func signature_main [] 0 [(1, op (.Olongconst 1836311903000) [] 1 2),
      (2, op (.Olongconst 1134903170000) [] 2 3),
      (3, .Icall sg (.inr (pos 2)) [pos 1, pos 2] (pos 3) (pos 4)),
      (4, op .Olowlong [3] 4 5), (5, ret 4)],
    func sg [1, 2] 0 [(1, cond (.Ccomplimm .Ceq 0) [2] 2 3), (2, ret 1),
      (3, op .Odivl [1, 2] 3 4), (4, op .Omullsub [1, 3, 2] 4 5),
      (5, .Itailcall sg (.inr (pos 2)) [pos 2, pos 4])]]

/-- Fills an array in the stack frame and folds it through an indirect call. -/
private def array : RTL.program := program [
  func signature_main [] 80 [(1, int 0 1 2), (2, op (.Oaddrstack 0) [] 2 3),
    (3, op .Omul [1, 1] 3 4),
    (4, .Istore .Mint64 (.Aindexed2ext .Xsgn32 ⟨3, by decide⟩) [pos 2, pos 1] (pos 9) (pos 5)),
    (5, op (.Oaddimm 1) [1] 1 6), (6, cond (.Ccompimm .Clt 10) [1] 7 8), (7, .Inop (pos 3)),
    (8, op (.Oaddrsymbol (pos 2) 0) [] 5 9),
    (9, .Icall ⟨[.Xptr, .Xint], .Xint, cc_default⟩ (.inl (pos 5)) [pos 2, pos 1] (pos 6) (pos 10)),
    (10, ret 6)],
  func ⟨[.Xptr, .Xint], .Xint, cc_default⟩ [1, 2] 0 [(1, int 0 3 2),
    (2, cond (.Ccompimm .Cgt 0) [2] 3 6), (3, op (.Oaddimm (-1)) [2] 2 4),
    (4, .Iload .Mint32 (.Aindexed2ext .Xuns32 ⟨3, by decide⟩) [pos 1, pos 2] (pos 4) (pos 5)),
    (5, op .Omuladd [3, 4, 2] 3 2), (6, ret 3)]]

/-- As above with 64-bit elements of the right type. -/
private def arrayProgram : RTL.program :=
  { array with prog_defs := array.prog_defs.map fun
      | (i, .Gfun (.Internal f)) =>
        (i, .Gfun (.Internal { f with fn_code := match PTree.get (pos 4) f.fn_code with
          | some (.Istore _ a rs _ s) =>
            PTree.set (pos 3) (op .Omul [1, 1] 3 20)
              (PTree.set (pos 20) (op (.Oextend .Xsgn32 ⟨0, by decide⟩) [3] 9 4)
                (PTree.set (pos 4) (.Istore .Mint64 a rs (pos 9) s) f.fn_code))
          | _ => f.fn_code }))
      | d => d }

private def table (i : Int32) : RTL.program := program [
  func signature_main [] 0 [(1, int i 1 2),
    (2, .Ijumptable (pos 1) [pos 3, pos 4, pos 5, pos 3]),
    (3, int 30 2 6), (4, int 31 2 6), (5, int 32 2 6),
    (6, op (.Oshrximm 2) [2] 3 7), (7, op .Oadd [2, 3] 4 8), (8, ret 4)]]

#guard runAll fib == some 233
#guard runAll (pressure 20) == some 4980
#guard runAll (pressure 40) == some 41160
#guard runAll (floatPressure 30) == some 2335
#guard runAll rotate == some 83
#guard runAll gcd == some 1000
#guard runAll arrayProgram == some 2025
#guard runAll (table 1) == some 38
#guard runAll (table 3) == some 37
#guard (runAll (table 4)).isNone

-- A program that is not well typed is refused before allocation.
#guard (runAll array).isNone

private def main (p : RTL.program) : Option RTL.Function :=
  p.prog_defs.findSome? fun
    | (_, .Gfun (.Internal f)) => some f
    | _ => none

/-- The number of stack slot accesses the allocator inserted. -/
private def spills (p : RTL.program) : Option Nat := do
  let _ : ABI := ⟨.AAPCS64⟩
  let .ok f := Allocation.transf_function (← main p) | none
  some ((PTree.elements f.fn_code).map fun (_, b) => b.countP fun
    | .Lgetstack .. | .Lsetstack .. => true
    | _ => false).sum

#guard spills (pressure 20) == some 0
#guard (spills (pressure 40)).any (· > 10)
#guard (spills (floatPressure 30)).any (· > 20)

/-- Allocations changed after the fact are refused by the validator. -/
private def accepts (p : RTL.program) (change : LTL.Function → LTL.Function) : Option Bool := do
  let _ : ABI := ⟨.AAPCS64⟩
  let f ← main p
  let .ok tf := Regalloc.regalloc f | none
  match @Allocation.transf_function _ ⟨fun _ => .ok (change tf)⟩ f with
  | .ok _ => some true
  | .error _ => some false

private def mapCode (g : LTL.Instruction → LTL.Instruction) (f : LTL.Function) : LTL.Function :=
  { f with fn_code := PTree.map1 (List.map g) f.fn_code }

#guard accepts (table 1) id == some true
#guard accepts (table 1) (mapCode fun
  | .Lop (.Ointconst 31) [] r => .Lop (.Ointconst 30) [] r | i => i) == some false
#guard accepts (table 1) (mapCode fun
  | .Lop .Oadd [a, _] r => .Lop .Oadd [a, a] r | i => i) == some false
#guard accepts (table 1) (mapCode fun
  | .Lop (.Oshrximm n) [_] r => .Lop (.Oshrximm n) [.R17] r | i => i) == some false
#guard accepts (table 1) (mapCode fun
  | .Ljumptable r ls => .Ljumptable r ls.reverse | i => i) == some false
#guard accepts (table 1) (fun f => { f with fn_stacksize := 8 }) == some false
#guard accepts (table 1) (fun f => { f with fn_entrypoint := pos 3 }) == some false
#guard accepts (pressure 40) (mapCode fun
  | .Lgetstack sl ofs ty r => .Lgetstack sl (ofs + 4) ty r | i => i) == some false

/-- The indirect callee and its caller come from different units. -/
private def split : NList RTL.program :=
  let defs := gcd.prog_defs
  let decl := (pos 2, Globdef.Gfun (.External (.EF_external "gcd" (sig 2 .Xlong))))
  .ncons { gcd with prog_defs := defs.take 1 ++ [decl] }
    (.nbase { gcd with prog_defs := defs.drop 1, prog_public := [pos 2] })

private def runUnits (a : Archi.AbiKind) (ps : NList RTL.program) : Option Int32 := do
  let _ : ABI := ⟨a⟩
  let _ : CompilerOptions := options true
  let .ok ts := compileUnits (compile symbols) ps | none
  (Asm.evaluator relocation (← link_list ts)).run 60000

#guard runUnits .AAPCS64 split == some 1000
#guard runUnits .Apple split == some 1000
#guard (runUnits .Apple (.ncons fib (.nbase fib))).isNone

/-! ## RTL to RTL passes -/

/-- Expand every direct call that the depth limit of Inlining allows. -/
@[reducible] private def inlineAll : Inlining.InliningOracle := ⟨Unit, fun _ => (), fun _ _ _ => true⟩

/-- The result of the program after the RTL passes and as assembly. -/
private def optimized (inl : Inlining.InliningOracle) (p : RTL.program) :
    Option (RTL.program × Int32) := do
  let _ : ABI := ⟨.AAPCS64⟩
  let _ : CompilerOptions := { options false with optimTailcalls := true }
  let .ok q := OptBackend.optimize symbols p | none
  let .ok asm := OptBackend.compile symbols p | none
  let n ← (RTL.evaluator p).run 20000
  if (RTL.evaluator q).run 20000 = some n ∧ (Asm.evaluator relocation asm).run 60000 = some n
  then some (q, n) else none

private def agrees (p : RTL.program) (n : Int32) (inl : Inlining.InliningOracle := inlineAll) :
    Bool :=
  (optimized inl p).any (·.2 = n)

private def count (f : RTL.Instruction → Bool) (p : RTL.program) : Nat :=
  (p.prog_defs.map fun
    | (_, .Gfun (.Internal f')) => (PTree.elements f'.fn_code).countP (f ·.2)
    | _ => 0).sum

/-- A chain of calls in tail position with unused functions and variables. -/
private def chain : RTL.program :=
  let sg := sig 1
  let next (i : Nat) : RTL.Function := func sg [1] 0 [(1, op (.Oaddimm 7) [1] 2 2),
    (2, .Icall sg (.inr (pos i)) [pos 2] (pos 3) (pos 3)), (3, op .Omove [3] 4 4), (4, ret 4)]
  let p := program [
    func signature_main [] 0 [(1, int 5 1 2),
      (2, .Icall sg (.inr (pos 2)) [pos 1] (pos 2) (pos 3)), (3, ret 2)],
    next 3, next 4, func sg [1] 0 [(1, op (.Oshift .Slsl ⟨3, by decide⟩) [1] 2 2), (2, ret 2)],
    next 6, next 5]
  { p with
    prog_public := [pos 1]
    prog_defs := p.prog_defs ++ [(pos 7, .Gvar ⟨(), [.Init_addrof (pos 5) 0], true, false⟩)] }

#guard agrees chain 152
#guard agrees chain 152 Inliningaux.instInliningOracle
#guard agrees fib 233
#guard agrees rotate 83
#guard agrees gcd 1000
#guard agrees arrayProgram 2025
#guard agrees (table 1) 38

private def isCall : RTL.Instruction → Bool
  | .Icall .. => true
  | _ => false

private def isTail : RTL.Instruction → Bool
  | .Itailcall .. => true
  | _ => false

private def shape (inl : Inlining.InliningOracle) (p : RTL.program) : Option (Nat × Nat × Nat) :=
  (optimized inl p).map fun (q, _) => (q.prog_defs.length, count isCall q, count isTail q)

-- Definitions, calls and tail calls: the unused definitions disappear, the
-- calls become tail calls or are expanded.
#guard (chain.prog_defs.length, count isCall chain, count isTail chain) == (7, 5, 0)
#guard shape Inliningaux.instInliningOracle chain == some (4, 0, 3)
#guard shape inlineAll chain == some (1, 0, 0)

private def runOptimizedUnits (ps : NList RTL.program) : Option Int32 := do
  let _ : ABI := ⟨.AAPCS64⟩
  let _ : CompilerOptions := { options true with optimTailcalls := true }
  let _ := inlineAll
  let .ok ts := compileUnits (OptBackend.compile symbols) ps | none
  (Asm.evaluator relocation (← link_list ts)).run 60000

#guard runOptimizedUnits split == some 1000

example [abi : ABI] [CompilerOptions] [Linearize.EnumerationOracle] [Allocation.RegallocOracle]
    [ExternalCalls] (syms : Asmgen.Symbols) (rel : Asm.Relocation) (p : RTL.program)
    (tp : Asm.Program) (h : compile syms p = .ok tp) :
    ForwardSimulation (RTL.semantics p) (Asm.semantics abi.kind rel tp) ∧
    BackwardSimulation (RTL.semantics p) (Asm.semantics abi.kind rel tp) :=
  ⟨compile_forward rel h, compile_backward rel h⟩

#print axioms Allocproof.transf_program_correct
#print axioms RTLtyping.type_function_correct
#print axioms RTL.semantics_receptive
#print axioms RtlBackend.verified
#print axioms RtlBackend.compile_forward
#print axioms RtlBackend.compile_backward
#print axioms RtlBackend.separate_correct
#print axioms OptBackend.optimize_sound
#print axioms OptBackend.compile_forward
#print axioms OptBackend.compile_backward
#print axioms OptBackend.separate_correct
#print axioms RTL.run_correct
#print axioms Asm.run_correct

end LCC.AArch64
