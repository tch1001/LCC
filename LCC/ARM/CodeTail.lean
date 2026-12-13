/- Successful translation preserves continuations and introduces assembly
   labels precisely for Mach labels. -/
import LCC.ARM.LabelProof

namespace LCC.ARM.Asmgen

open Asm Asm.Ireg Asm.Instruction Asm.ShiftOp

variable {k tc c : Code} {cfg : Config} {f : Mach.Function}

theorem nolabel_access {op gen imm addr args}
    (hi : ∀ b n, isLabel (op b n) = false)
    (hg : ∀ g, gen = some g → ∀ b s, isLabel (g b s) = false) :
    Emits k (transl_memory_access cfg op gen imm addr args k) := by
  unfold transl_memory_access
  cases gen with
  | none =>
    split <;> repeat' first
      | exact Emits.error
      | refine Emits.ok ?_
      | (refine Emits.bind ?_; intro)
      | exact nolabel_indexed hi
  | some g =>
    split <;> repeat' first
      | exact Emits.error
      | refine Emits.ok ?_
      | (refine Emits.bind ?_; intro)
      | exact nolabel_indexed hi
      | exact .cons (hg g rfl _ _) .refl

theorem nolabel_int {op imm r addr args}
    (hi : ∀ d b so, isLabel (op d b so) = false) :
    Emits k (transl_memory_access_int cfg op imm r addr args k) := by
  unfold transl_memory_access_int
  refine Emits.bind ?_
  intro d
  refine nolabel_access (fun b n => hi d b (.SOimm n)) ?_
  intro g e
  cases e
  exact hi d

theorem nolabel_float {op r addr args}
    (hi : ∀ d b n, isLabel (op d b n) = false) :
    Emits k (transl_memory_access_float cfg op r addr args k) := by
  unfold transl_memory_access_float
  refine Emits.bind ?_
  intro d
  exact nolabel_access (hi d) (by intro g e; contradiction)

theorem nolabel_load {chunk addr args r} : Emits k (transl_load cfg chunk addr args r k) := by
  unfold transl_load
  cases chunk <;> first | exact Emits.error | exact nolabel_int (fun _ _ _ => rfl) |
    exact nolabel_float (fun _ _ _ => rfl)

theorem nolabel_store {chunk addr args r} : Emits k (transl_store cfg chunk addr args r k) := by
  unfold transl_store
  cases chunk <;> first | exact Emits.error | exact nolabel_int (fun _ _ _ => rfl) |
    exact nolabel_float (fun _ _ _ => rfl)

theorem nolabel_loadind {b ofs ty d} : Emits k (loadind cfg b ofs ty d k) := by
  unfold loadind
  dsimp only
  split <;> first | exact Emits.error | exact Emits.ok (nolabel_indexed (fun _ _ => rfl))

theorem nolabel_storeind {b ofs ty d} : Emits k (storeind cfg d b ofs ty k) := by
  unfold storeind
  dsimp only
  split <;> first | exact Emits.error | exact Emits.ok (nolabel_indexed (fun _ _ => rfl))

theorem transl_instr_labels {i : Mach.Instruction} {ep : Bool}
    (tr : transl_instr cfg f i ep k = .ok tc) :
    NoLabel k tc ∨ ∃ l, i = .Mlabel l ∧ tc = Plabel l :: k := by
  unfold transl_instr at tr
  split at tr
  · exact .inl (nolabel_loadind _ tr)
  · exact .inl (nolabel_storeind _ tr)
  · obtain ⟨out, h, e⟩ := Res.bind_inversion tr
    cases e
    have result := nolabel_loadind _ h
    cases ep
    · exact .inl (result.trans nolabel_loadind_int)
    · exact .inl result
  · exact .inl (nolabel_op _ tr)
  · exact .inl (nolabel_load _ tr)
  · exact .inl (nolabel_store _ tr)
  · obtain ⟨_,_,e⟩ := Res.bind_inversion tr
    cases e
    exact .inl (.cons rfl .refl)
  · cases tr; exact .inl (.cons rfl .refl)
  · obtain ⟨_,_,e⟩ := Res.bind_inversion tr
    cases e
    exact .inl ((NoLabel.cons rfl (.cons rfl .refl)).trans nolabel_loadind_int)
  · cases tr; exact .inl ((NoLabel.cons rfl (.cons rfl .refl)).trans nolabel_loadind_int)
  · cases tr; exact .inl (.cons rfl .refl)
  · cases tr; exact .inr ⟨_, rfl, rfl⟩
  · cases tr; exact .inl (.cons rfl .refl)
  · exact .inl ((NoLabel.cons rfl .refl).trans (nolabel_cond _ tr))
  · obtain ⟨_,_,e⟩ := Res.bind_inversion tr
    cases e
    exact .inl (.cons rfl .refl)
  · cases tr; exact .inl ((NoLabel.cons rfl (.cons rfl .refl)).trans nolabel_loadind_int)

theorem transl_instr_tail {i : Mach.Instruction} {ep : Bool}
    (tr : transl_instr cfg f i ep k = .ok tc) : k <:+ tc := by
  rcases transl_instr_labels tr with h | ⟨l,_,rfl⟩
  · exact h.suffix
  · exact ⟨[Plabel l], rfl⟩

theorem transl_code_tail {sub code : Mach.Code} {ep : Bool} (tail : sub <:+ code)
    (tr : transl_code cfg f code ep = .ok tc) :
    ∃ k p, transl_code cfg f sub p = .ok k ∧ k <:+ tc := by
  obtain ⟨pre,rfl⟩ := tail
  induction pre generalizing tc ep with
  | nil => exact ⟨tc,ep,tr,⟨[],rfl⟩⟩
  | cons i pre ih =>
    rw [List.cons_append, transl_code] at tr
    obtain ⟨_,h,g⟩ := Res.bind_inversion tr
    obtain ⟨k,p,hk,tail⟩ := ih h
    exact ⟨k,p,hk,tail.trans (transl_instr_tail g)⟩

theorem transf_function_tail {tf} (h : transf_function cfg f = .ok tf) :
    ∃ body, transl_code cfg f f.fn_code (save_lr_preserves_R12 cfg f.fn_retaddr_ofs) = .ok body ∧
      NoLabel body tf.fn_code := by
  obtain ⟨_,_,body,hb,code⟩ := transf_function_inv h
  rw [code]
  exact ⟨body,hb,.cons rfl ((NoLabel.cons rfl .refl).trans nolabel_save_lr)⟩

theorem return_address_exists {sg ros cont}
    (cfg : Config) (tail : Mach.Instruction.Mcall sg ros :: cont <:+ f.fn_code) :
    ∃ ra, return_address_offset cfg f cont ra := by
  cases h : transf_function cfg f with
  | error =>
    exact ⟨0, by intro _ _ tr; rw [h] at tr; contradiction⟩
  | ok tf =>
    obtain ⟨body,hb,code⟩ := transf_function_tail h
    obtain ⟨t,p,ht,t_tail⟩ := transl_code_tail tail hb
    rw [transl_code] at ht
    obtain ⟨k,hk,call⟩ := Res.bind_inversion ht
    change transl_code cfg f cont false = .ok k at hk
    obtain ⟨pre,hpre⟩ := (transl_instr_tail call).trans (t_tail.trans code.suffix)
    have size := (transf_function_inv h).2.1
    rw [← hpre, List.length_append] at size
    have len : (I32.repr (pre.length : Int)).toNat = pre.length := by
      change (BitVec.ofInt 32 (↑pre.length)).toNat = _
      rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
      unfold I32.max_unsigned at size
      omega
    refine ⟨I32.repr (pre.length : Int), ?_⟩
    intro g code' tr tc
    rw [h] at tr
    rw [hk] at tc
    cases tr
    cases tc
    rw [len, ← hpre]
    simp

end LCC.ARM.Asmgen
