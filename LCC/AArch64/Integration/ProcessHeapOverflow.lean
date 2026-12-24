/-
  Programs that use `putchar`, `exit`, `malloc` and `free`, as processes with
  any stack.

  `process_heap` is about a process whose stack is large enough, `process_any`
  about programs without a heap. Here nothing is known about the stack or the
  arena. The process writes the bytes that the program writes and ends with
  its status, or it writes the first ones of them and then faults, since it
  needs memory just below its stack or since `malloc` finds no room
  (`linear_heap_any`, `process_heap_any`).
-/
import LCC.AArch64.ExecutableHeapOverflow
import LCC.AArch64.Integration.ProcessHeap

namespace LCC.AArch64.Integration
open Smallstep Machine Expand Executable Target

variable [abi : ABI] [CompilerOptions] [SimplExpr.FreshIdentOracle]
  [Selection.IfConversionHeuristic] [RTLgen.BranchPredictionOracle] [Inlining.InliningOracle]
  [Linearize.EnumerationOracle] [Allocation.RegallocOracle]

/-- `anyLinear` for programs that need `malloc` and `free` too. -/
def anyHeapLinear (syms : Asmgen.Symbols) (N : Nat) (q : Linear.program) : Res (ByteArray × Nat) :=
  (Stacking.transf_program (abi := ⟨abi.kind⟩) q).bind fun mp =>
  (ofLinearHeap syms N q false).bind fun f =>
    if machServices mp isHeapService then
      match linearMargin abi.kind q with
      | some G => .ok (f, G)
      | none => .error (msg "AArch64: frames")
    else .error (msg "AArch64: undefined functions")

def anyHeap (syms : Asmgen.Symbols) (N : Nat) (p : Csyntax.program) : Res (ByteArray × Nat) :=
  (Compiler.lower syms p).bind (anyHeapLinear syms N)

variable {syms : Asmgen.Symbols} {N G : Nat} {p : Csyntax.program} {q : Linear.program} {f : ByteArray} {s : MState}
  {t : Trace} {r status : Int32} {bytes : List Int32} {b : ProgramBehavior}

omit [CompilerOptions] [SimplExpr.FreshIdentOracle] [Selection.IfConversionHeuristic] [RTLgen.BranchPredictionOracle]
  [Inlining.InliningOracle] [Linearize.EnumerationOracle] [Allocation.RegallocOracle] in
theorem anyHeapLinear_inv (h : anyHeapLinear syms N q = .ok (f, G)) :
    ofLinearHeap syms N q false = .ok f ∧ linearMargin abi.kind q = some G ∧
      ∀ mp, Stacking.transf_program (abi := ⟨abi.kind⟩) q = .ok mp → machServices mp isHeapService := by
  obtain ⟨mp, stacked, h⟩ := bind_ok.mp h
  obtain ⟨f', written, h⟩ := bind_ok.mp h
  split at h <;> try contradiction
  rename_i services
  split at h <;> try contradiction
  rename_i free
  cases h
  exact ⟨written, free, fun mp' h' => by cases stacked.symm.trans h'; exact services⟩

attribute [local instance] Elf.caller undefinedOrigin Complements.strategyDecisions in
/-- **A process with a heap and any stack.** The program writes `bytes` and
    ends with `status`. The process has `N` bytes of stack, and there are `G`
    bytes below that belong to nobody. With a kernel that writes every byte, the
    process does the same as the program, or it writes the first bytes only
    and ends where it needs more stack or more heap than it has. -/
theorem linear_heap_any (front : ForwardSimulation (@Cstrategy.semantics device.calls p) (@Linear.semantics ⟨abi.kind⟩ device.calls q))
    (h : anyHeapLinear syms N q = .ok (f, G)) (al : N % 16 = 0)
    (csem : ∀ b, ProgramBehaves (@Csem.semantics device.calls p) b ↔ b = .Terminates t r)
    (out : outcome r t = some (bytes, status)) (started : Elf.Started f (N + G) s) (symbols : Senv.T)
    (hb : ProgramBehaves (running (Elf.zones f N s.sp) symbols s) b) (possible : possible_behavior writing b) :
    b = .Terminates (writes bytes) status ∨ ∃ first rest u, bytes = first ++ rest ∧ b = .GoesWrong (writes first) ∧
      (running (Elf.zones f N s.sp) symbols s).Star s (writes first) u ∧ Exhausted f N (N + G) s.sp u := by
  obtain ⟨compiled, free, services⟩ := anyHeapLinear_inv h
  obtain ⟨mp, stacked, all⟩ := heap_mach (heap_resize compiled (by have := linearMargin_aligned free; omega) started) free
    (Nat.le_refl _) started symbols
  have source : ProgramBehaves (@mach _ device.calls abi.kind syms mp) (.Terminates t r) := by
    letI := device.calls
    have sim : BackwardSimulation (Csem.semantics p) (mach abi.kind syms mp) :=
      Compiler.c_backward p mach_determinate (compose_forward_simulations front (ExpandedBackend.stacking_correct syms stacked))
    exact ((Complements.Refines.of_backward sim).exact (beh := .Terminates t r) trivial csem _).mpr rfl
  letI := SystemCalls.externalCalls
  have D := ending_determinate (mach_determinate (abi := abi.kind) (syms := syms) (p := mp))
  have source := ending_outcome mach_determinate.sd_traces (mach_services (fun h c => heap_service_call h c) (services mp stacked) source) out
  obtain ⟨b', hb', cut⟩ := all b hb
  exact cut_outcome D source hb' cut possible

theorem process_heap_any (h : anyHeap syms N p = .ok (f, G)) (al : N % 16 = 0)
    (csem : ∀ b, ProgramBehaves (@Csem.semantics device.calls p) b ↔ b = .Terminates t r)
    (out : outcome r t = some (bytes, status)) (started : Elf.Started f (N + G) s) (symbols : Senv.T)
    (hb : ProgramBehaves (running (Elf.zones f N s.sp) symbols s) b) (possible : possible_behavior writing b) :
    b = .Terminates (writes bytes) status ∨ ∃ first rest u, bytes = first ++ rest ∧ b = .GoesWrong (writes first) ∧
      (running (Elf.zones f N s.sp) symbols s).Star s (writes first) u ∧ Exhausted f N (N + G) s.sp u :=
  let ⟨_, lowered, h⟩ := bind_ok.mp h
  letI := device.calls
  linear_heap_any ((Compiler.lower_sound syms).forward lowered) h al csem out started symbols hb possible

end LCC.AArch64.Integration
