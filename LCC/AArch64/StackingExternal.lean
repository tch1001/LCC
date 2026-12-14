/- Separation for AArch64 external calls, specializing the proof
   of Separation.external_call_parallel_rule to the target's builtins. -/
import LCC.AArch64.Events
import LCC.Common.Separation

namespace LCC.AArch64.Stackingproof
open Separation

theorem external_call_parallel [ExternalCalls]
    {F V : Type} {ef : ExternalFunction} {ge : Genv.T F V}
    {vargs₁ : List Val} {m₁ : Mem} {t : Trace} {vres₁ : Val} {m₁' m₂ : Mem}
    {j : Meminj} {P : Massert} {vargs₂ : List Val}
    (hcall : external_call ef (Genv.to_senv ge) vargs₁ m₁ t vres₁ m₁')
    (hsep : (sepconj (minjection j m₁)
      (sepconj (globalenv_inject ge j) P)).m_pred m₂)
    (hargs : Val.inject_list j vargs₁ vargs₂) :
    ∃ j' vres₂ m₂',
      external_call ef (Genv.to_senv ge) vargs₂ m₂ t vres₂ m₂' ∧
      Val.inject j' vres₁ vres₂ ∧
      (sepconj (minjection j' m₁')
        (sepconj (globalenv_inject ge j') P)).m_pred m₂' ∧
      inject_incr j j' ∧ inject_separated j j' m₁ m₂ := by
  have hsymbols := globalenv_inject_preserves_globals hsep.2.1.1
  obtain ⟨j', vres₂, m₂', hcall', hres, hinj', _hunch₁, hunch₂,
      hincr, hseparated⟩ :=
    (external_call_spec ef).ec_mem_inject (Genv.to_senv ge) (Genv.to_senv ge)
      vargs₁ m₁ t vres₁ m₁' j m₂ vargs₂ hsymbols hcall hsep.1 hargs
  have hglobalOld :
      (sepconj (globalenv_inject ge j') P).m_pred m₂ :=
    globalenv_inject_incr hincr hseparated hsep.2.1
  have hglobalNew : (globalenv_inject ge j').m_pred m₂' := by
    apply (globalenv_inject ge j').m_invar m₂ m₂' hglobalOld.1
    exact Mem.unchanged_on_implies (loc_out_of_reach j m₁)
      (globalenv_inject ge j').m_footprint m₂ m₂' hunch₂
      (fun _ _ hfalse _ => hfalse.elim)
  have hpNew : P.m_pred m₂' := by
    apply P.m_invar m₂ m₂' hsep.2.1.2.1
    apply Mem.unchanged_on_implies (loc_out_of_reach j m₁)
      P.m_footprint m₂ m₂' hunch₂
    intro b ofs hpfoot _
    intro b₀ delta hj hperm
    apply hsep.2.2 b ofs
    · exact ⟨b₀, delta, hj, hperm⟩
    · exact Or.inr hpfoot
  have hnewDisj : disjoint_footprint (minjection j' m₁')
      (sepconj (globalenv_inject ge j') P) := by
    intro b ofs himage hrest
    rcases hrest with hglobalFoot | hpfoot
    · exact hglobalFoot.elim
    · obtain ⟨b₀, delta, hj', hperm'⟩ := himage
      cases hjold : j b₀ with
      | some pair =>
          obtain ⟨bold, dold⟩ := pair
          have hjnew := hincr b₀ bold dold hjold
          have hpairs : (bold, dold) = (b, delta) :=
            Option.some.inj (hjnew.symm.trans hj')
          have hb : bold = b := congrArg Prod.fst hpairs
          have hd : dold = delta := congrArg Prod.snd hpairs
          subst bold
          subst dold
          have hvb := Mem.valid_block_inject_1 hjold hsep.1
          have hpold := (external_call_spec ef).ec_max_perm (Genv.to_senv ge) vargs₁
            m₁ t vres₁ m₁' b₀ (ofs - delta) .Nonempty hcall hvb hperm'
          apply hsep.2.2 b ofs
          · exact ⟨b₀, delta, hjold, hpold⟩
          · exact Or.inr hpfoot
      | none =>
          obtain ⟨_, htargetInvalid⟩ :=
            hseparated b₀ b delta hjold hj'
          exact htargetInvalid (P.m_valid m₂ b ofs hsep.2.1.2.1 hpfoot)
  have hglobalPDisj :
      disjoint_footprint (globalenv_inject ge j') P := by
    intro _ _ hfalse _
    exact hfalse.elim
  refine ⟨j', vres₂, m₂', hcall', hres, ?_, hincr, hseparated⟩
  exact ⟨hinj', ⟨hglobalNew, hpNew, hglobalPDisj⟩, hnewDisj⟩

end LCC.AArch64.Stackingproof
