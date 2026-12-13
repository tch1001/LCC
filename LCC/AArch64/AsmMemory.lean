/- Loads and stores for all addressing modes accepted by Asmgen. -/
import LCC.AArch64.AsmAddress

namespace LCC.AArch64.Asmgen
open Asm Smallstep

set_option maxHeartbeats 600000 in
theorem transl_load_inv {syms : Symbols} {addr : AArch64.Addressing} {args : List Mreg}
    {chunk : MemoryChunk} {dst : Mreg} {k ac : Code}
    (tr : transl_load syms chunk addr args dst k = .ok ac) :
    ∃ ins size, transl_addressing syms size addr args ins k = .ok ac ∧
      Access true (preg_of dst) chunk ins := by
  cases chunk <;> cases hr : preg_of dst <;>
    simp only [transl_load, ireg_of, freg_of, hr, Res.bind_def, Res.bind] at tr <;> try contradiction
  all_goals
    refine ⟨_, _, tr, ?_, ?_⟩
    · intro a lbl h; cases h
    · intros; rfl

set_option maxHeartbeats 600000 in
theorem transl_store_inv {syms : Symbols} {addr : AArch64.Addressing} {args : List Mreg}
    {chunk : MemoryChunk} {src : Mreg} {k ac : Code}
    (tr : transl_store syms chunk addr args src k = .ok ac) :
    ∃ ins size, transl_addressing syms size addr args ins k = .ok ac ∧
      Access false (preg_of src) chunk ins := by
  cases chunk <;> cases hr : preg_of src <;>
    simp only [transl_store, ireg_of, freg_of, hr, Res.bind_def, Res.bind] at tr <;> try contradiction
  all_goals
    refine ⟨_, _, tr, ?_, ?_⟩
    · intro a lbl h; cases h
    · intros; rfl

theorem transl_load_steps [ExternalCalls] (abi : Archi.AbiKind) (rel : Relocation)
    {syms : Symbols} {addr : AArch64.Addressing} {args : List Mreg} {chunk : MemoryChunk}
    {ge : Mach.genv} {tge : Asm.Genv} {rs : Regset} {ms : Mach.regset} {m tm : Mem}
    {dst : Mreg} {k ac : Code} {sp a v : Val}
    (sym : ∀ id, LCC.Genv.find_symbol tge id = LCC.Genv.find_symbol ge id)
    (tr : transl_load syms chunk addr args dst k = .ok ac) (loc : Located tge rs ac)
    (hsp : rs .SP = sp) (agree : Agree ms rs) (ext : Mem.«extends» m tm)
    (eval : AArch64.eval_addressing ge sp addr (Mach.reglist ms args) = some a)
    (load : Mem.loadv chunk m a = some v) :
    ∃ t, Plus (Step abi rel) tge (.State rs tm) E0 (.State t tm) ∧
      Located tge t k ∧ t .SP = rs .SP ∧ SameBlock rs t ∧ Agree (Mach.Regmap.set dst v ms) t := by
  obtain ⟨ins, size, ht, access⟩ := transl_load_inv tr
  have plan := (address_plan rel tge rs ht).weaken (address_lessdef sym agree hsp eval)
  obtain ⟨t, ad, prep, next, same, tsp, kept, address⟩ := plan.prepare abi tm loc
  obtain ⟨v', load', le⟩ := Mem.loadv_extends ext load address
  let u := write t (preg_of dst) v'
  have step : Step abi rel tge (.State t tm) E0 (.State u tm) := by
    apply next.step abi
    intro f
    rw [access.execute, if_pos rfl, exec_load, load']
  have pc : u .PC = Val.offset_ptr (t .PC) POfs.one := by
    simp [u, write, nextinstr, Asm.set, Ne.symm (preg_not_reserved dst).2.2.2.2]
  refine ⟨u, star_plus_trans _ prep (plus_one _ step) rfl, next.next pc, ?_,
    fun fb h => same_block_next pc fb (same fb h), ?_⟩
  · simp [u, write, nextinstr, Asm.set, Ne.symm (preg_not_reserved dst).2.2.2.1, tsp]
  · intro r
    have hn := (preg_not_reserved r).2.2.2.2
    by_cases e : r = dst
    · subst r
      simpa [Mach.Regmap.set, u, write, nextinstr, Asm.set, hn] using le
    · have diff : preg_of r ≠ preg_of dst := fun eq => e (preg_of_injective eq)
      simpa [Mach.Regmap.set, e, u, write, nextinstr, Asm.set, hn, diff, kept] using agree r

theorem transl_store_steps [ExternalCalls] (abi : Archi.AbiKind) (rel : Relocation)
    {syms : Symbols} {addr : AArch64.Addressing} {args : List Mreg} {chunk : MemoryChunk}
    {ge : Mach.genv} {tge : Asm.Genv} {rs : Regset} {ms : Mach.regset} {m m' tm : Mem}
    {src : Mreg} {k ac : Code} {sp a : Val}
    (sym : ∀ id, LCC.Genv.find_symbol tge id = LCC.Genv.find_symbol ge id)
    (tr : transl_store syms chunk addr args src k = .ok ac) (loc : Located tge rs ac)
    (hsp : rs .SP = sp) (agree : Agree ms rs) (ext : Mem.«extends» m tm)
    (eval : AArch64.eval_addressing ge sp addr (Mach.reglist ms args) = some a)
    (store : Mem.storev chunk m a (ms src) = some m') :
    ∃ t tm', Plus (Step abi rel) tge (.State rs tm) E0 (.State t tm') ∧
      Located tge t k ∧ t .SP = rs .SP ∧ SameBlock rs t ∧ Agree ms t ∧ Mem.«extends» m' tm' := by
  obtain ⟨ins, size, ht, access⟩ := transl_store_inv tr
  have plan := (address_plan rel tge rs ht).weaken (address_lessdef sym agree hsp eval)
  obtain ⟨t, ad, prep, next, same, tsp, kept, address⟩ := plan.prepare abi tm loc
  obtain ⟨tm', store', ext'⟩ := Mem.storev_extends ext store address (agree src)
  have step : Step abi rel tge (.State t tm) E0 (.State (nextinstr t) tm') := by
    apply next.step abi
    intro f
    rw [access.execute, if_neg (by decide), exec_store, kept, store']
  refine ⟨nextinstr t, tm', star_plus_trans _ prep (plus_one _ step) rfl, next.next rfl, tsp,
    (fun fb h => same_block_next (rs := t) rfl fb (same fb h)), ?_, ext'⟩
  intro r
  simpa [nextinstr, Asm.set, (preg_not_reserved r).2.2.2.2, kept] using agree r

end LCC.AArch64.Asmgen
