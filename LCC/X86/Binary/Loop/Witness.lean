/- Determinacy of the checked dynamic trace and result, independently
   of how much fuel was used to find the execution. -/
import LCC.X86.Binary.Loop

namespace LCC.Binary.Loop

/-- At the frame restoration the register-only decoder cannot continue.
    In particular it cannot interpret ADD RSP as a register-only operation. -/
private theorem terminal {m base size s t}
    (bound : s.pc+5 = size) (last : Machine.Holds m (base+s.pc) epilogue)
    (one : step (Machine.fetch m (base+s.pc) (size-s.pc)) size s = some t) : False := by
  change Machine.fetch m (base+s.pc) 5 = epilogue at last
  have stop : step epilogue size s = none := rfl
  rw [show size - s.pc = 5 by omega,last,stop] at one
  contradiction

/-- Arbitrary finite prefixes may have different lengths. Paths reaching
    the terminal epilogue agree both on the trace and on the entire bank. -/
theorem Path.unique {m base size s pcs t pcs' t'}
    (a : Path m base size s pcs t)
    (bound : t.pc+5 = size) (last : Machine.Holds m (base+t.pc) epilogue)
    (b : Path m base size s pcs' t')
    (bound' : t'.pc+5 = size) (last' : Machine.Holds m (base+t'.pc) epilogue) :
    pcs = pcs' ∧ t = t' := by
  induction a generalizing pcs' t' with
  | done s =>
    cases b with
    | done => exact ⟨rfl,rfl⟩
    | more one _ => exact False.elim (terminal bound last one)
  | more one _ ih =>
    cases b with
    | done => exact False.elim (terminal bound' last' one)
    | more one' rest =>
      cases Option.some.inj (one.symm.trans one')
      obtain ⟨rfl,rfl⟩ := ih bound last rest bound' last'
      exact ⟨rfl,rfl⟩

theorem Returned.unique {m base size sp ra regs flags pcs n pcs' n'}
    (h : Returned m base size sp ra regs flags pcs n)
    (h' : Returned m base size sp ra regs flags pcs' n') : pcs = pcs' ∧ n = n' := by
  obtain ⟨_,_,_,_,_,_,path,rfl,bound,last,ax,rfl,_⟩ := h
  obtain ⟨_,_,_,_,_,_,path',rfl,bound',last',ax',rfl,_⟩ := h'
  obtain ⟨rfl,rfl⟩ := path.unique bound last path' bound' last'
  cases Option.some.inj (ax.symm.trans ax')
  exact ⟨rfl,rfl⟩

/-- Each compatible loaded entry has exactly the certified trace and low
    result word, including when the incoming registers and flags vary. -/
theorem Returns.iff_returned {exe s pcs n} (h : Returns exe s pcs n)
    {bias sp ra m} (entry : Machine.Entry exe s bias sp ra m)
    (regs flags) {ps v} :
    Returned m (bias+s.addr) s.size sp ra regs flags ps v ↔ pcs = ps ∧ n = v := by
  have one := h _ _ _ _ entry regs flags
  constructor
  · exact one.unique
  · rintro ⟨rfl,rfl⟩
    exact one

/-- An explicit file-backed memory realizing the execution at any valid
    symbol layout. Unrelated bytes may instead be supplied via Entry. -/
theorem Returns.image {exe s pcs n} (h : Returns exe s pcs n)
    {bias sp ra} (code : bias+s.addr+s.size ≤ 2^64) (lo : 8 ≤ sp)
    (hi : sp+8 < 2^64) (addr : ra < 2^64)
    (sep : Apart (sp-8) 16 (bias+s.addr) s.size) (regs flags) :
    Returned (Machine.image exe s bias sp ra) (bias+s.addr) s.size sp ra regs flags pcs n :=
  h _ _ _ _ (Machine.image_entry code lo hi addr sep) regs flags

end LCC.Binary.Loop
