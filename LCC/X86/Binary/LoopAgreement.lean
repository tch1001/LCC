/-
  Observable outcomes and exact PC sequences of accepted integer leaves.
  No source or compiler premise is needed to determine either execution.
-/
import LCC.X86.Binary.LoopRefinement
import LCC.X86.Binary.Loop.Witness

namespace LCC.Binary

/-- All behaviors of the full expanded semantics, independent of fuel. -/
theorem LoopTrace.Observed.only {u s pcs n} (h : LoopTrace.Observed u s pcs n)
    (b : ProgramBehavior) :
    ProgramBehaves (AsmexpandProof.semantics u.program) b ↔ b = .Terminates E0 n := by
  constructor
  · intro hb
    have hd := program_behaves_deterministic
      (AsmexpandProof.deterministic u.program) hb h.terminates
    cases b <;> simp_all only [same_behaviors]
  · rintro rfl
    exact h.terminates

namespace LoopRefinement

variable {fuel : Nat} {name : Ident → String} {q : Asm.program} {obj exe : ByteArray}

/-- For each valid caller, the set of projected byte returns for an
    accepted pair consists exactly of the checked PC sequence and the
    integer observable in expanded Asm. -/
theorem exact_return {u : Input} {s : Location} {pcs n}
    (obs : LoopTrace.Observed u s pcs n) (ret : Loop.Returns u.exe s.exe pcs n)
    {bias sp ra m} (entry : Machine.Entry u.exe s.exe bias sp ra m) (regs flags)
    (ps : List Nat) (v : Int32) :
    Loop.Returned m (bias+s.exe.addr) s.exe.size sp ra regs flags ps v ↔
      ps = pcs ∧ ProgramBehaves (AsmexpandProof.semantics u.program) (.Terminates E0 v) := by
  rw [ret.iff_returned entry regs flags, obs.only]
  simp [eq_comm]

/-- Observations retained by the projected machine after the actual RET.
    Infinite or wrong executions are not given a successful return. -/
def ByteBehavior (s : Elf.Symbol) (m : Machine.Mem) (bias sp ra : Nat)
    (regs : Loop.Reg → Int64) (flags : Machine.Flags) (b : ProgramBehavior) : Prop :=
  ∃ pcs n, Loop.Returned m (bias+s.addr) s.size sp ra regs flags pcs n ∧
    b = .Terminates E0 n

theorem equivalent {u : Input} {s : Location} {pcs n}
    (obs : LoopTrace.Observed u s pcs n) (ret : Loop.Returns u.exe s.exe pcs n)
    {bias sp ra m} (entry : Machine.Entry u.exe s.exe bias sp ra m) (regs flags)
    (b : ProgramBehavior) :
    ProgramBehaves (AsmexpandProof.semantics u.program) b ↔
      ByteBehavior s.exe m bias sp ra regs flags b := by
  rw [obs.only]
  constructor
  · intro hb
    exact ⟨pcs,n,ret _ _ _ _ entry regs flags,hb⟩
  · rintro ⟨ps,v,hv,rfl⟩
    obtain ⟨_,rfl⟩ := (ret.iff_returned entry regs flags).mp hv
    rfl

/-- Inhabited caller contract, full dynamic trace and behavioral
    equivalence in one theorem. The external register bank, flags and
    code placement need not be known to the checker. -/
theorem check_equivalent (hc : check fuel name q obj exe = true) :
    ∃ s pcs n, LoopTrace.Observed ⟨name,q,obj,exe⟩ s pcs n ∧
      (∀ ra < 2^64, ∃ sp m, sp % 16 = 8 ∧ Machine.Entry exe s.exe 0 sp ra m) ∧
      ∀ bias sp ra m, Machine.Entry exe s.exe bias sp ra m → ∀ regs flags,
        (∀ ps v, Loop.Returned m (bias+s.exe.addr) s.exe.size sp ra regs flags ps v ↔
          ps = pcs ∧ ProgramBehaves (AsmexpandProof.semantics q) (.Terminates E0 v)) ∧
        (∀ b, ProgramBehaves (AsmexpandProof.semantics q) b ↔
          ByteBehavior s.exe m bias sp ra regs flags b) := by
  obtain ⟨_,s,pcs,n,hl,_,ret,obs⟩ := paired hc
  refine ⟨s,pcs,n,obs,caller hl (check_iff.mp hc).1,?_⟩
  intro bias sp ra m entry regs flags
  exact ⟨exact_return obs ret entry regs flags, equivalent obs ret entry regs flags⟩

/-- Composition through the real expansion call. Validating the preceding
    Asm pair suffices even with an arbitrary source external-calls instance.
    Neither side receives a source result or a fixed iteration count. -/
theorem pre_expansion [ExternalCalls] [CompilerOptions] [Asmexpandaux.InternStringOracle]
    {p : Asm.program} {k : Nat}
    (he : Asmexpand.expand_program {} p = .ok q)
    (ha : AsmexpandProof.check k p q = true)
    (hc : check fuel name q obj exe = true) :
    Smallstep.BackwardSimulation (Asm.semantics p) (AsmexpandProof.semantics q) ∧
    ∃ s pcs n, LoopTrace.Observed ⟨name,q,obj,exe⟩ s pcs n ∧
      (∀ ra < 2^64, ∃ sp m, sp % 16 = 8 ∧ Machine.Entry exe s.exe 0 sp ra m) ∧
      ∀ bias sp ra m, Machine.Entry exe s.exe bias sp ra m → ∀ regs flags b,
        ProgramBehaves (Asm.semantics p) b ↔ ByteBehavior s.exe m bias sp ra regs flags b := by
  obtain ⟨s,pcs,n,obs,caller',h⟩ := check_equivalent hc
  refine ⟨AsmexpandProof.expand_program_correct he ha,s,pcs,n,obs,caller',?_⟩
  intro bias sp ra m entry regs flags b
  exact (AsmexpandProof.behaviors_eq (.inl ⟨k,ha⟩) b).trans
    ((h bias sp ra m entry regs flags).2 b)

end LoopRefinement
end LCC.Binary
