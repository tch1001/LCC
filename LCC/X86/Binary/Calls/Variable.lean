/- Lines which access global variables or take their address. The variable
   is either named by the instruction, or its address is in registers that
   the certificate knows to be clean. Bounds follow from the Asm step: an
   access outside the variable has no permission there. -/
import LCC.X86.Binary.Calls.Access

namespace LCC.Binary.Calls

open Asm AsmexpandProof

theorem address_clean {w : World} {ge : genv} {rs : regset} {a : Addrmode} {x} (h : address a = some x)
    (hc : ∀ r ∈ parts a, Clean w (rs (.IR r))) : Clean w (eval_addrmode64 ge a rs) := by
  obtain ⟨b,i,c⟩ := a
  cases c with
  | inr => exact nomatch h
  | inl n => exact parts_clean hc

theorem Facts.read_step {E : Env} {ge : genv} (good : E.Good ge) {rs m s f k A e cs fn}
    {pc size : Nat} {i d ch a x rs' m'} (h : Facts E rs m s f k pc A e cs) (formed : A.Formed)
    (form : access i = some (.load d ch,a)) (place : address a = some x)
    (code : f.fetch pc = some ⟨size,loadOp ch (num d) x⟩) (clean : ∀ r ∈ parts a, num r ∈ A.clean)
    (sp : d ≠ .RSP) (next : f.Reaches (k+1) (A.fetched ch d) (pc+size))
    (hx : exec ge fn i rs m = .Next rs' m') (choices : Nat → Flags) :
    ∃ t, Steps E.Stop choices s ([pc].map fun p : Nat => E.at f p) t ∧ Match E (.State rs' m') t := by
  obtain ⟨hc,hex⟩ := access_load form
  rw [hex] at hx
  obtain ⟨v,hl,rfl,rfl⟩ := exec_load_inv hx
  exact h.data_load good formed hc sp code choices (loadOp_exec hc) (address_eval ge place h.regs)
    (address_clean place fun r hr => h.clean r (clean r hr)) hl next

theorem Facts.write_step {E : Env} {ge : genv} (good : E.Good ge) {rs m s f k A e cs fn}
    {pc size : Nat} {i r ch a x rs' m'} (h : Facts E rs m s f k pc A e cs) (formed : A.Formed)
    (form : access i = some (.store r ch,a)) (place : address a = some x)
    (code : f.fetch pc = some ⟨size,storeOp ch x (num r)⟩) (clean : ∀ r ∈ parts a, num r ∈ A.clean)
    (source : Calls.small ch = true ∨ num r ∈ A.clean) (next : f.Reaches (k+1) A (pc+size))
    (hx : exec ge fn i rs m = .Next rs' m') (choices : Nat → Flags) :
    ∃ t, Steps E.Stop choices s ([pc].map fun p : Nat => E.at f p) t ∧ Match E (.State rs' m') t := by
  obtain ⟨hc,hex⟩ := access_store form
  rw [hex] at hx
  obtain ⟨hst,rfl⟩ := exec_store_inv hx
  exact h.data_store good formed hc code choices (storeOp_exec hc) (address_eval ge place h.regs)
    (address_clean place fun r hr => h.clean r (clean r hr)) hst (source.imp_right (h.clean r)) next

/-- A symbol of Asm and the RIP-relative operand of the machine. -/
theorem symbol_known {E : Env} {ge : genv} (good : E.Good ge) {f : Fn} {id o} {pc size : Nat} {disp : Int}
    (h : Refers E.vars f id o (pc+size) disp) :
    Rel E.w (Genv.symbol_address ge id o) (E.at f (pc+size) + BitVec.ofInt 64 disp) ∧
      Clean E.w (Genv.symbol_address ge id o) := by
  obtain ⟨v,hv,rfl,he⟩ := h
  obtain ⟨hs,hp⟩ := good.known v hv
  have hb : v.block ≠ E.w.stk := by
    intro e
    rw [e, good.fits.own] at hp
    exact nomatch hp
  have ha : Genv.symbol_address ge v.id o = .Vptr v.block o := by
    unfold Genv.symbol_address
    rw [hs]
  constructor
  · rw [ha]
    intro a hor
    unfold World.origin at hor
    rw [if_neg hb, hp] at hor
    cases hor
    rw [E.at_disp]
    have e : (E.bias + f.addr + ((pc : Int) + (size : Int) + disp) : Int) =
      (E.bias : Int) + ((f.addr : Int) + ((pc + size : Nat) : Int) + disp) := by omega
    unfold Env.at
    rw [e, BitVec.ofInt_add, he, BitVec.ofInt_natCast, ← BitVec.add_assoc, ← BitVec.ofNat_add]
  · rw [ha]
    change (E.w.place v.block).isSome = true
    rw [hp]
    rfl

theorem symbol_place {E : Env} {ge : genv} (good : E.Good ge) {f : Fn} {id o} {pc size : Nat} {disp : Int}
    (h : Refers E.vars f id o (pc+size) disp) (rs : regset) :
    Rel E.w (eval_addrmode64 ge (.Addrmode none none (.inr (id,o))) rs)
        (E.at f (pc+size) + BitVec.ofInt 64 disp) ∧
      Clean E.w (eval_addrmode64 ge (.Addrmode none none (.inr (id,o))) rs) := by
  obtain ⟨rel,clean⟩ := symbol_known good h
  refine ⟨Rel.addl (x := 0) (y := 0 + (E.at f (pc+size) + BitVec.ofInt 64 disp)) ?_ rfl (Rel.addl rfl rfl rel),
    Clean.addl trivial (Clean.addl trivial clean)⟩
  exact ((BitVec.zero_add _).trans (BitVec.zero_add _)).symm

/-- LEA leaves the flags alone, unlike the moves. -/
theorem Facts.flagged {E : Env} {rs m s f k pc A e cs} (h : Facts E (nextinstr_nf rs) m s f k pc A e cs)
    (flags : FlagRel rs s.flags) : Facts E (nextinstr rs) m s f k pc A e cs :=
  ⟨h.table,h.pc,h.sp,h.rip,fun r => h.regs r,flags,h.mem,h.bounded,h.data,h.outside,h.stack,h.low,h.frame,
    ⟨h.kept.1,fun r hr => h.kept.2 r hr⟩,h.link,fun r hr => h.plain r hr,fun r hr => h.clean r hr⟩

theorem Facts.readVar_step {E : Env} {ge : genv} (good : E.Good ge) {rs m s f k A e cs fn}
    {pc size : Nat} {i d ch id o disp rs' m'} (h : Facts E rs m s f k pc A e cs) (formed : A.Formed)
    (form : access i = some (.load d ch,.Addrmode none none (.inr (id,o))))
    (code : f.fetch pc = some ⟨size,.rip (.load (piece ch).1 (piece ch).2 (num d)) disp⟩)
    (place : Refers E.vars f id o (pc+size) disp)
    (sp : d ≠ .RSP) (next : f.Reaches (k+1) (A.fetched ch d) (pc+size))
    (hx : exec ge fn i rs m = .Next rs' m') (choices : Nat → Flags) :
    ∃ t, Steps E.Stop choices s ([pc].map fun p : Nat => E.at f p) t ∧ Match E (.State rs' m') t := by
  obtain ⟨hc,hex⟩ := access_load form
  rw [hex] at hx
  obtain ⟨v,hl,rfl,rfl⟩ := exec_load_inv hx
  obtain ⟨ha,hcl⟩ := symbol_place good place rs
  exact h.data_load good formed hc sp code choices rfl ha hcl hl next

theorem Facts.writeVar_step {E : Env} {ge : genv} (good : E.Good ge) {rs m s f k A e cs fn}
    {pc size : Nat} {i r ch id o disp rs' m'} (h : Facts E rs m s f k pc A e cs) (formed : A.Formed)
    (form : access i = some (.store r ch,.Addrmode none none (.inr (id,o))))
    (code : f.fetch pc = some ⟨size,.rip (.store (piece ch).1 (num r)) disp⟩)
    (place : Refers E.vars f id o (pc+size) disp)
    (source : Calls.small ch = true ∨ num r ∈ A.clean) (next : f.Reaches (k+1) A (pc+size))
    (hx : exec ge fn i rs m = .Next rs' m') (choices : Nat → Flags) :
    ∃ t, Steps E.Stop choices s ([pc].map fun p : Nat => E.at f p) t ∧ Match E (.State rs' m') t := by
  obtain ⟨hc,hex⟩ := access_store form
  rw [hex] at hx
  obtain ⟨hst,rfl⟩ := exec_store_inv hx
  obtain ⟨ha,hcl⟩ := symbol_place good place rs
  exact h.data_store good formed hc code choices rfl ha hcl hst (source.imp_right (h.clean r)) next

theorem Facts.variable_step {E : Env} {ge : genv} (good : E.Good ge) {rs m s f k A e cs fn}
    {pc size : Nat} {d id o disp rs' m'} (h : Facts E rs m s f k pc A e cs) (formed : A.Formed)
    (code : f.fetch pc = some ⟨size,.rip (.lea (num d)) disp⟩)
    (place : Refers E.vars f id o (pc+size) disp) (sp : d ≠ .RSP)
    (next : f.Reaches (k+1) (A.fetched .Mint64 d) (pc+size))
    (hx : exec ge fn (.Pleaq d (.Addrmode none none (.inr (id,o)))) rs m = .Next rs' m')
    (choices : Nat → Flags) :
    ∃ t, Steps E.Stop choices s ([pc].map fun p : Nat => E.at f p) t ∧ Match E (.State rs' m') t := by
  cases hx
  obtain ⟨ha,hcl⟩ := symbol_place good place rs
  have hsmall : e + A.frame < 2^63 := Nat.lt_of_lt_of_le (h.small good formed) (by decide)
  refine ⟨_,run_one (choices := choices) good h.table hsmall code h.outside h.rip h.rsp_eq rfl,?_⟩
  exact ((h.fetched (ch := .Mint64) sp ha nofun hcl).flagged h.flags).arrive next

end LCC.Binary.Calls
