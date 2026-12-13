/-
  Stack accesses with signed, scaled and materialized address offsets.
  The target memory may contain more defined values than the source.
-/
import LCC.AArch64.AsmStraight

namespace LCC.AArch64.Asmgen
open Asm Smallstep

/-- Characterization shared by every successful stack load or store,
    including integer, floating-point and untyped memory chunks. -/
structure Access (load : Bool) (r : Preg) (chunk : MemoryChunk) (ins : Asm.Addressing → Instruction) : Prop where
  no_label : ∀ a lbl, ins a ≠ .Plabel lbl
  execute : ∀ rel ge f a rs m, exec_instr rel ge f (ins a) rs m =
    if load then exec_load rel ge chunk (fun v => v) a r rs m
    else exec_store rel ge chunk a (rs r) rs m

theorem loadind_inv {base : Iregsp} {ofs : Ptrofs} {ty : Typ} {dst : Mreg} {k ac : Code}
    (tr : loadind base ofs ty dst k = .ok ac) :
    ∃ ins size, ac = indexed_memory_access ins size base ofs k ∧ Access true (preg_of dst) (chunk_of_type ty) ins := by
  cases ty <;> cases hr : preg_of dst <;>
    simp only [loadind, hr, Res.ok.injEq] at tr <;> try contradiction
  all_goals
    subst ac
    refine ⟨_, _, rfl, ?_, ?_⟩
    · intro a lbl h; cases h
    · intros; rfl

theorem storeind_inv {base : Iregsp} {ofs : Ptrofs} {ty : Typ} {src : Mreg} {k ac : Code}
    (tr : storeind src base ofs ty k = .ok ac) :
    ∃ ins size, ac = indexed_memory_access ins size base ofs k ∧ Access false (preg_of src) (chunk_of_type ty) ins := by
  cases ty <;> cases hr : preg_of src <;>
    simp only [storeind, hr, Res.ok.injEq] at tr <;> try contradiction
  all_goals
    subst ac
    refine ⟨_, _, rfl, ?_, ?_⟩
    · intro a lbl h; cases h
    · intros; rfl

theorem indexed_prepare [ExternalCalls] (abi : Archi.AbiKind) (rel : Relocation) (m : Mem)
    {ins : Asm.Addressing → Instruction} {size : Int} {k : Code}
    {ofs : Ptrofs} {ge : Asm.Genv} {rs : Regset} {b : Block} {p : Ptrofs}
    {base : Iregsp} (safe : preg_of_iregsp base ≠ .IR .X16)
    (loc : Located ge rs (indexed_memory_access ins size base ofs k))
    (sp : rs (preg_of_iregsp base) = .Vptr b p) :
    ∃ t a, Star (Step abi rel) ge (.State rs m) E0 (.State t m) ∧
      Located ge t (ins a :: k) ∧ SameBlock rs t ∧
      t .SP = rs .SP ∧ (∀ r, t (preg_of r) = rs (preg_of r)) ∧
      Asm.eval_addressing rel ge a t = Val.offset_ptr (.Vptr b p) ofs := by
  simp only [indexed_memory_access, POfs.to_int64_eq] at loc
  split at loc
  · refine ⟨rs, .ADimm base ofs, .refl _, loc, (fun _ h => h), rfl, (fun _ => rfl), ?_⟩
    change Val.addl (rs (preg_of_iregsp base)) (.Vlong ofs) = _
    rw [sp]
    simp only [Val.addl, LCC.Archi.ptr64, POfs.of_int64_eq, Val.offset_ptr, if_true]
  · obtain ⟨t, steps, next, same, eff⟩ := loadimm64_steps abi rel m loc
    have tsp := eff.preserved .SP (by decide) (by decide)
    refine ⟨t, .ADreg base .X16, plus_star _ steps, next, same, tsp,
      fun r => eff.preserved _ (preg_not_reserved r).2.2.2.2 (preg_not_reserved r).1, ?_⟩
    change Val.addl (t (preg_of_iregsp base)) (t (.IR .X16)) = _
    rw [eff.preserved _ (by cases base <;> simp [preg_of_iregsp]) safe, sp, eff.result]
    simp only [Val.addl, LCC.Archi.ptr64, POfs.of_int64_eq, Val.offset_ptr, if_true]

theorem loadind_steps [ExternalCalls] (abi : Archi.AbiKind) (rel : Relocation)
    {ge : Asm.Genv} {rs : Regset} {ms : Mach.regset} {m tm : Mem} {ofs : Ptrofs}
    {ty : Typ} {dst : Mreg} {k ac : Code} {b : Block} {p : Ptrofs} {v : Val}
    {base : Iregsp} (safe : preg_of_iregsp base ≠ .IR .X16)
    (tr : loadind base ofs ty dst k = .ok ac) (loc : Located ge rs ac)
    (sp : rs (preg_of_iregsp base) = .Vptr b p) (agree : Agree ms rs) (ext : Mem.«extends» m tm)
    (load : Mach.load_stack m (.Vptr b p) ty ofs = some v) :
    ∃ t, Plus (Step abi rel) ge (.State rs tm) E0 (.State t tm) ∧
      Located ge t k ∧ t .SP = rs .SP ∧ SameBlock rs t ∧
      (∀ r, r ≠ dst → t (preg_of r) = rs (preg_of r)) ∧ Agree (Mach.Regmap.set dst v ms) t := by
  obtain ⟨ins, size, rfl, access⟩ := loadind_inv tr
  obtain ⟨t, a, prep, next, same, tsp, kept, addr⟩ := indexed_prepare abi rel tm safe loc sp
  obtain ⟨v', load', le⟩ := Mem.loadv_extends ext load (.lessdef_refl _)
  let u := write t (preg_of dst) v'
  have step : Step abi rel ge (.State t tm) E0 (.State u tm) := by
    apply next.step abi
    intro f
    rw [access.execute, if_pos rfl, exec_load, addr, load']
  have pc : u .PC = Val.offset_ptr (t .PC) POfs.one := by
    simp [u, write, nextinstr, Asm.set, Ne.symm (preg_not_reserved dst).2.2.2.2]
  refine ⟨u, star_plus_trans _ prep (plus_one _ step) rfl, next.next pc, ?_,
    fun fb h => same_block_next pc fb (same fb h), ?_, ?_⟩
  · simp [u, write, nextinstr, Asm.set, Ne.symm (preg_not_reserved dst).2.2.2.1, tsp]
  · intro r ne
    have diff : preg_of r ≠ preg_of dst := fun eq => ne (preg_of_injective eq)
    simp [u, write, nextinstr, Asm.set, (preg_not_reserved r).2.2.2.2, diff, kept]
  · intro r
    have hn := (preg_not_reserved r).2.2.2.2
    by_cases e : r = dst
    · subst r
      simpa [Mach.Regmap.set, u, write, nextinstr, Asm.set, hn] using le
    · have diff : preg_of r ≠ preg_of dst := fun eq => e (preg_of_injective eq)
      simpa [Mach.Regmap.set, e, u, write, nextinstr, Asm.set, hn, diff, kept] using agree r

theorem storeind_steps [ExternalCalls] (abi : Archi.AbiKind) (rel : Relocation)
    {ge : Asm.Genv} {rs : Regset} {ms : Mach.regset} {m m' tm : Mem} {ofs : Ptrofs}
    {ty : Typ} {src : Mreg} {k ac : Code} {b : Block} {p : Ptrofs}
    (tr : storeind src .XSP ofs ty k = .ok ac) (loc : Located ge rs ac)
    (sp : rs .SP = .Vptr b p) (agree : Agree ms rs) (ext : Mem.«extends» m tm)
    (store : Mach.store_stack m (.Vptr b p) ty ofs (ms src) = some m') :
    ∃ t tm', Plus (Step abi rel) ge (.State rs tm) E0 (.State t tm') ∧
      Located ge t k ∧ t .SP = rs .SP ∧ SameBlock rs t ∧
      (∀ r, t (preg_of r) = rs (preg_of r)) ∧ Agree ms t ∧ Mem.«extends» m' tm' := by
  obtain ⟨ins, size, rfl, access⟩ := storeind_inv tr
  obtain ⟨t, a, prep, next, same, tsp, kept, addr⟩ := indexed_prepare abi rel tm (by decide) loc sp
  obtain ⟨tm', store', ext'⟩ := Mem.storev_extends ext store (.lessdef_refl _) (agree src)
  have step : Step abi rel ge (.State t tm) E0 (.State (nextinstr t) tm') := by
    apply next.step abi
    intro f
    rw [access.execute, if_neg (by decide), exec_store, addr, kept, store']
  refine ⟨nextinstr t, tm', star_plus_trans _ prep (plus_one _ step) rfl, next.next rfl, tsp,
    (fun fb h => same_block_next (rs := t) rfl fb (same fb h)), ?_, ?_, ext'⟩
  · intro r
    simp [nextinstr, Asm.set, (preg_not_reserved r).2.2.2.2, kept]
  intro r
  simpa [nextinstr, Asm.set, (preg_not_reserved r).2.2.2.2, kept] using agree r

theorem load_null_extends {m m' : Mem} {sp : Val} {ofs : Ptrofs} (ext : Mem.«extends» m m')
    (load : Mach.load_stack m sp Tptr ofs = some Vnullptr) :
    Mach.load_stack m' sp Tptr ofs = some Vnullptr := by
  obtain ⟨v, load', le⟩ := Mem.loadv_extends ext load (.lessdef_refl _)
  change Val.lessdef (.Vlong 0) v at le
  cases le
  exact load'

end LCC.AArch64.Asmgen
