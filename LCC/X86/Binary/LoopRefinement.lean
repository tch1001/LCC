/-
  Closed single-function validation across expanded Asm and linked AMD64.
  Both machines execute independently. Neither receives an expected result
  or a branch oracle. The entire sequence of relative instruction PCs,
  including the prologue and RET, and the returned integer must coincide.
-/
import LCC.X86.Binary.LoopTrace
import LCC.X86.Binary.Loop

namespace LCC.Binary.LoopRefinement

abbrev TraceResult := List Nat × LCC.Int32

/-- Reject even matching failures, such as when both machines exhaust fuel. -/
def agree : Option TraceResult → Option TraceResult → Bool
  | some a, some b => decide (a = b)
  | _, _ => false

theorem agree_iff {a b : Option TraceResult} :
    agree a b = true ↔ ∃ pcs n, a = some (pcs,n) ∧ b = some (pcs,n) := by
  cases a <;> cases b <;> simp [agree, Prod.ext_iff]

/-- The file-size guard leaves room to construct a disjoint aligned caller
    stack in a 64-bit address space even for a symbol near address zero. -/
def check (fuel : Nat) (name : Ident → String) (q : Asm.program)
    (obj exe : ByteArray) : Bool :=
  decide (exe.size + 64 < 2^64) &&
    agree (LoopTrace.observe fuel ⟨name,q,obj,exe⟩)
      (Loop.evaluate fuel name q obj exe)

variable {fuel : Nat} {name : Ident → String} {q : Asm.program}
  {obj exe : ByteArray} {n : Int32}

theorem check_iff :
    check fuel name q obj exe = true ↔ exe.size + 64 < 2^64 ∧
      ∃ pcs n, LoopTrace.observe fuel ⟨name,q,obj,exe⟩ = some (pcs,n) ∧
        Loop.evaluate fuel name q obj exe = some (pcs,n) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, agree_iff]

/-- The same unique main symbol witnesses both executions. The Asm path
    supplies a checked site for every PC in the AMD64 execution. -/
theorem paired (hc : check fuel name q obj exe = true) :
    Valid name q obj exe ∧
    ∃ s pcs n, Located ⟨name,q,obj,exe⟩ q.prog_main s ∧ pcs.length ≤ fuel ∧
      Loop.Returns exe s.exe pcs n ∧ LoopTrace.Observed ⟨name,q,obj,exe⟩ s pcs n := by
  obtain ⟨_,pcs,r,ha,hb⟩ := check_iff.mp hc
  obtain ⟨valid,s,loc,ret⟩ := Loop.evaluate_sound hb
  obtain ⟨⟨t,obs⟩,bound⟩ := LoopTrace.observe_sound ha
  have eq : s = t := loc.unique obs.1
  subst t
  exact ⟨valid,s,pcs,r,loc,bound,ret,obs⟩

theorem check_sound (hc : check fuel name q obj exe = true)
    (hq : ∀ b, ProgramBehaves (AsmexpandProof.semantics q) b ↔ b = .Terminates E0 n) :
    Valid name q obj exe ∧
    ∃ s pcs, Located ⟨name,q,obj,exe⟩ q.prog_main s ∧
      Loop.Returns exe s.exe pcs n ∧ LoopTrace.Observed ⟨name,q,obj,exe⟩ s pcs n := by
  obtain ⟨valid,s,pcs,r,loc,_,ret,obs⟩ := paired hc
  have h : r = n := obs.result hq
  subst r
  exact ⟨valid,s,pcs,loc,ret,obs⟩

/-- Construct a caller at zero bias. Use low memory for the stack when
    the code is above it and otherwise align the stack after the symbol. -/
theorem caller {u : Input} {s : Location}
    (hl : Located u u.program.prog_main s) (hlen : u.exe.size + 64 < 2^64)
    (ra : Nat) (hra : ra < 2^64) :
    ∃ sp m, sp % 16 = 8 ∧ Machine.Entry u.exe s.exe 0 sp ra m := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, bound, hi, fit⟩ := hl.2.2.1
  have codeRange : 0 + s.exe.addr + s.exe.size ≤ 2^64 := by
    rw [Nat.zero_add]
    exact Nat.le_trans bound hi
  let sp := if 16 ≤ s.exe.addr then 8 else (s.exe.addr+s.exe.size+15)/16*16+8
  have room : sp % 16 = 8 ∧ 8 ≤ sp ∧ sp + 8 < 2^64 ∧
      Apart (sp - 8) 16 (0 + s.exe.addr) s.exe.size := by
    unfold sp Apart
    split <;> omega
  exact ⟨sp,_,room.1,Machine.image_entry codeRange room.2.1 room.2.2.1 hra room.2.2.2⟩

/-- The universal entry contract is inhabited for each caller address,
    independently of the chosen incoming register bank and flags. -/
theorem check_runs (hc : check fuel name q obj exe = true)
    (hq : ∀ b, ProgramBehaves (AsmexpandProof.semantics q) b ↔ b = .Terminates E0 n)
    (ra : Nat) (hra : ra < 2^64) :
    ∃ s pcs sp m, Located ⟨name,q,obj,exe⟩ q.prog_main s ∧
      LoopTrace.Observed ⟨name,q,obj,exe⟩ s pcs n ∧
      sp % 16 = 8 ∧ Machine.Entry exe s.exe 0 sp ra m ∧
      ∀ regs flags, Loop.Returned m s.exe.addr s.exe.size sp ra regs flags pcs n := by
  obtain ⟨_,s,pcs,hl,hr,ho⟩ := check_sound hc hq
  obtain ⟨sp,m,ha,he⟩ := caller hl (check_iff.mp hc).1 ra hra
  exact ⟨s,pcs,sp,m,hl,ho,ha,he,by simpa only [Nat.zero_add] using hr 0 sp ra m he⟩

end LCC.Binary.LoopRefinement
