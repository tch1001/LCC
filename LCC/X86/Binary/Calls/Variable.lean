/- Lines which access global variables or take their address. The variable
   is either named by the instruction, or its address is in registers that
   the certificate knows to be clean. Bounds follow from the Asm step: an
   access outside the variable has no permission there. -/
import LCC.X86.Binary.Calls.Access

namespace LCC.Binary.Calls

open Asm AsmexpandProof

theorem address_known {w : World} {ge : genv} {rs : regset} {a : Addrmode} {x} (h : address a = some x)
    (hc : ∀ r ∈ parts a, Known w (rs (.IR r))) : Known w (eval_addrmode64 ge a rs) := by
  obtain ⟨b,i,c⟩ := a
  cases c with
  | inr => exact nomatch h
  | inl n => exact parts_known hc

theorem Facts.read_step {E : Env} {ge : genv} (good : E.Good ge) {rs m s f k A e cs fn}
    {pc size : Nat} {i d ch a x rs' m'} (h : Facts E rs m s f k pc A e cs) (formed : A.Formed)
    (form : access i = some (.load d ch,a)) (place : address a = some x)
    (code : f.fetch pc = some ⟨size,loadOp ch (num d) x⟩) (clean : ∀ r ∈ parts a, num r ∈ A.clean)
    (sp : d ≠ .RSP) (wide : Wide E rs m A e) (next : f.Flows (k+1) (A.fetched ch d) (pc+size))
    (hx : exec ge fn i rs m = .Next rs' m') (choices : Nat → Flags) :
    ∃ t, Steps E.Stop choices s ([pc].map fun p : Nat => E.at f p) t ∧ Match E (.State rs' m') t := by
  obtain ⟨hc,hex⟩ := access_load form
  rw [hex] at hx
  obtain ⟨v,hl,rfl,rfl⟩ := exec_load_inv hx
  exact h.data_load good formed hc sp code choices (loadOp_exec hc) (address_eval ge place h.regs)
    (address_known place fun r hr => (h.clean r (clean r hr)).1) hl wide next

theorem Facts.write_step {E : Env} {ge : genv} (good : E.Good ge)
    (len : ∀ f ∈ E.table, f.lines.length < 2^64) {rs m s f k A e cs fn}
    {pc size : Nat} {i r ch a x rs' m'} (h : Facts E rs m s f k pc A e cs) (formed : A.Formed)
    (form : access i = some (.store r ch,a)) (place : address a = some x)
    (code : f.fetch pc = some ⟨size,storeOp ch x (num r)⟩) (clean : ∀ r ∈ parts a, num r ∈ A.clean)
    (source : Calls.small ch = true ∨ num r ∈ A.clean) (wide : Wide E rs m A e)
    (next : f.Flows (k+1) A.fresh (pc+size))
    (hx : exec ge fn i rs m = .Next rs' m') (choices : Nat → Flags) :
    ∃ t, Steps E.Stop choices s ([pc].map fun p : Nat => E.at f p) t ∧ Match E (.State rs' m') t := by
  obtain ⟨hc,hex⟩ := access_store form
  rw [hex] at hx
  obtain ⟨hst,rfl⟩ := exec_store_inv hx
  exact h.data_store good len formed hc code choices (storeOp_exec hc) (address_eval ge place h.regs)
    (address_known place fun r hr => (h.clean r (clean r hr)).1) (h.regs r) hst (source.imp_right (h.clean r)) wide next

/-- The value of a symbol and its loaded address. -/
theorem named_clean {E : Env} {ge : genv} (good : E.Good ge) {id a} (h : Named E.table E.vars id a) (o : Ptrofs) :
    Clean E.w (Genv.symbol_address ge id o) (BitVec.ofNat 64 (E.bias + a) + o) := by
  unfold Genv.symbol_address
  rcases h with ⟨v,hv,rfl,rfl⟩ | ⟨g,hg,rfl,rfl⟩
  · obtain ⟨hs,hp⟩ := good.known v hv
    have hb : v.block ≠ E.w.stk := by
      intro e
      rw [e, good.fits.own] at hp
      exact nomatch hp
    rw [hs]
    refine Rel.clean ?_ fun b o e => ?_
    · intro x hx
      unfold World.origin at hx
      rw [if_neg hb, hp] at hx
      cases hx
      rfl
    · cases e
      rw [hp]
      rfl
  · obtain ⟨_,hs,_⟩ := good.found g hg
    have hb : g.block ≠ E.w.stk := by
      intro e
      have := good.entry g hg
      rw [e, good.fits.foreign] at this
      exact nomatch this
    have hp : E.w.place g.block = none := by
      have := good.foreign g hg
      unfold World.origin at this
      rw [if_neg hb] at this
      exact Option.map_eq_none_iff.mp this
    rw [hs]
    refine ⟨.inr (by rw [good.entry g hg]; rfl),?_⟩
    intro x hx
    unfold World.origin at hx
    rw [if_neg (show ¬ g.block = E.w.wide.stk from hb)] at hx
    change ((E.w.place g.block).or ((E.w.code g.block).map _)).map _ = _ at hx
    rw [hp, good.entry g hg] at hx
    cases hx
    rfl

/-- A symbol of Asm and the RIP-relative operand of the machine. -/
theorem symbol_known {E : Env} {ge : genv} (good : E.Good ge) {f : Fn} {id o} {pc size : Nat} {disp : Int}
    (h : Refers E.table E.vars f id o (pc+size) disp) :
    Clean E.w (Genv.symbol_address ge id o) (E.at f (pc+size) + BitVec.ofInt 64 disp) := by
  obtain ⟨a,ha,he⟩ := h
  have := named_clean good ha o
  have e : (E.bias + f.addr + ((pc : Int) + (size : Int) + disp) : Int) =
    (E.bias : Int) + ((f.addr : Int) + ((pc + size : Nat) : Int) + disp) := by omega
  rw [E.at_disp]
  unfold Env.at
  rwa [e, BitVec.ofInt_add, he, BitVec.ofInt_natCast, ← BitVec.add_assoc, ← BitVec.ofNat_add]

theorem symbol_place {E : Env} {ge : genv} (good : E.Good ge) {f : Fn} {id o} {pc size : Nat} {disp : Int}
    (h : Refers E.table E.vars f id o (pc+size) disp) (rs : regset) :
    Clean E.w (eval_addrmode64 ge (.Addrmode none none (.inr (id,o))) rs)
      (E.at f (pc+size) + BitVec.ofInt 64 disp) := by
  obtain ⟨known,rel⟩ := symbol_known good h
  refine ⟨Known.addl trivial (Known.addl trivial known),
    Rel.addl (x := 0) (y := 0 + (E.at f (pc+size) + BitVec.ofInt 64 disp)) ?_ rfl (Rel.addl rfl rfl rel)⟩
  exact ((BitVec.zero_add _).trans (BitVec.zero_add _)).symm

/-- LEA leaves the flags alone, unlike the moves. -/
theorem Facts.flagged {E : Env} {rs m s f k pc A e cs} (h : Facts E (nextinstr_nf rs) m s f k pc A e cs)
    {b : Bool} (flags : b = false → FlagRel (nextinstr rs) s.flags) :
    Facts E (nextinstr rs) m s f k pc { A with stale := b } e cs :=
  h.alike (fun r hr => by cases r <;> first | rfl | exact (hr _ rfl).elim) flags

theorem Wide.flagged {E : Env} {rs m A e} (h : Wide E (nextinstr_nf rs) m A e) (b : Bool) :
    Wide E (nextinstr rs) m { A with stale := b } e :=
  h.alike (fun r hr => by cases r <;> first | rfl | exact (hr _ rfl).elim) b

/-- The ranges after an assignment to `d`, as the facts of loads have them. -/
theorem Wide.fetched {E : Env} {rs m A e} {d : Ireg} {v : Val} {ch : MemoryChunk} (h : Wide E rs m A e) :
    Wide E (nextinstr_nf (Pregmap.set (.IR d) v rs)) m (A.fetched ch d) e :=
  h.assign rfl rfl fun x hx => ⟨(List.mem_filter.mp hx).1,of_decide_eq_true (List.mem_filter.mp hx).2⟩

theorem Facts.readVar_step {E : Env} {ge : genv} (good : E.Good ge) {rs m s f k A e cs fn}
    {pc size : Nat} {i d ch id o disp rs' m'} (h : Facts E rs m s f k pc A e cs) (formed : A.Formed)
    (form : access i = some (.load d ch,.Addrmode none none (.inr (id,o))))
    (code : f.fetch pc = some ⟨size,.rip (.load (piece ch).1 (piece ch).2 (num d)) disp⟩)
    (place : Refers E.table E.vars f id o (pc+size) disp)
    (sp : d ≠ .RSP) (wide : Wide E rs m A e) (next : f.Flows (k+1) (A.fetched ch d) (pc+size))
    (hx : exec ge fn i rs m = .Next rs' m') (choices : Nat → Flags) :
    ∃ t, Steps E.Stop choices s ([pc].map fun p : Nat => E.at f p) t ∧ Match E (.State rs' m') t := by
  obtain ⟨hc,hex⟩ := access_load form
  rw [hex] at hx
  obtain ⟨v,hl,rfl,rfl⟩ := exec_load_inv hx
  have hcl := symbol_place good place rs
  exact h.data_load good formed hc sp code choices rfl hcl.rel hcl.1 hl wide next

theorem Facts.writeVar_step {E : Env} {ge : genv} (good : E.Good ge)
    (len : ∀ f ∈ E.table, f.lines.length < 2^64) {rs m s f k A e cs fn}
    {pc size : Nat} {i r ch id o disp rs' m'} (h : Facts E rs m s f k pc A e cs) (formed : A.Formed)
    (form : access i = some (.store r ch,.Addrmode none none (.inr (id,o))))
    (code : f.fetch pc = some ⟨size,.rip (.store (piece ch).1 (num r)) disp⟩)
    (place : Refers E.table E.vars f id o (pc+size) disp)
    (source : Calls.small ch = true ∨ num r ∈ A.clean) (wide : Wide E rs m A e)
    (next : f.Flows (k+1) A.fresh (pc+size))
    (hx : exec ge fn i rs m = .Next rs' m') (choices : Nat → Flags) :
    ∃ t, Steps E.Stop choices s ([pc].map fun p : Nat => E.at f p) t ∧ Match E (.State rs' m') t := by
  obtain ⟨hc,hex⟩ := access_store form
  rw [hex] at hx
  obtain ⟨hst,rfl⟩ := exec_store_inv hx
  have hcl := symbol_place good place rs
  exact h.data_store good len formed hc code choices rfl hcl.rel hcl.1 (h.regs r) hst (source.imp_right (h.clean r)) wide next

theorem Facts.variable_step {E : Env} {ge : genv} (good : E.Good ge) {rs m s f k A e cs fn}
    {pc size : Nat} {d id o disp rs' m'} (h : Facts E rs m s f k pc A e cs) (formed : A.Formed)
    (code : f.fetch pc = some ⟨size,.rip (.lea (num d)) disp⟩)
    (place : Refers E.table E.vars f id o (pc+size) disp) (sp : d ≠ .RSP)
    (wide : Wide E rs m A e) (next : f.Flows (k+1) (A.located d) (pc+size))
    (hx : exec ge fn (.Pleaq d (.Addrmode none none (.inr (id,o)))) rs m = .Next rs' m')
    (choices : Nat → Flags) :
    ∃ t, Steps E.Stop choices s ([pc].map fun p : Nat => E.at f p) t ∧ Match E (.State rs' m') t := by
  cases hx
  have hcl := symbol_place good place rs
  have hsmall : e + A.frame < 2^63 := Nat.lt_of_lt_of_le (h.small good formed) (by decide)
  refine ⟨_,run_one (choices := choices) good h.table hsmall code h.outside h.rip h.rsp_eq rfl,?_⟩
  exact ((h.fetched (ch := .Mint64) sp hcl.rel nofun hcl fun e => absurd rfl e).flagged (b := A.stale)
    fun hb c n hn => h.flags hb c n hn).flow (wide.fetched.flagged A.stale) next

end LCC.Binary.Calls
