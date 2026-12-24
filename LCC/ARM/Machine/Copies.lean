/- Copies between register banks. They are the only instructions that know the
   upper halves of D registers. -/
import LCC.ARM.Machine.IntegerStep

namespace LCC.ARM.A32
open Asm Preg
open Expanded (Regs)

variable {A : Place} {Z : Zones} {cfg : Config} {rs rs' : Regset} {r r' : Regs} {m m' : Mem} {s s' s₁ s₂ : MState}
  {v v₁ v₂ : Val} {w w₁ w₂ : BitVec 32} {i : Instruction} {t : Target} {l : List Item} {f : Freg} {q : Freg × Bool}

/-! ## S registers -/

theorem getS_eq (s : MState) (q : Freg × Bool) :
    s.getS (snum q) = if q.2 then high (s.d (fnum q.1)) else low (s.d (fnum q.1)) := by
  obtain ⟨f, b⟩ := q
  simp only [MState.getS, snum, parts_append]
  cases b <;> rfl

theorem putS_eq (s : MState) (q : Freg × Bool) (w : BitVec 32) : s.putS (snum q) w =
    if q.2 then s.setD (fnum q.1) (join w (low (s.d (fnum q.1)))) else s.setS (fnum q.1) w := by
  obtain ⟨f, b⟩ := q
  simp only [MState.putS, snum, parts_append]
  cases b <;> rfl

theorem Rep.word (h : Rep A v w) : Rep A (Expanded.word v) w := by cases v <;> first | exact h | trivial

theorem narrow_word (v : Val) : Narrow (Expanded.word v) := by cases v <;> trivial
theorem narrow_lower (v : Val) : Narrow (Expanded.lower v) := by cases v <;> trivial
theorem narrow_upper (v x : Val) : Narrow (Expanded.upper v x) := by cases v <;> cases x <;> trivial
theorem narrow_get (r : Regs) (q : Freg × Bool) : Narrow (r.get q) := by
  unfold Expanded.Regs.get; split
  · exact narrow_upper _ _
  · exact narrow_lower _

theorem upper_narrow (h : Narrow v) (x : Val) : Expanded.upper v x = Expanded.word x := by
  cases v <;> first | rfl | cases h

theorem Stands.get (h : Stands A r s) (q : Freg × Bool) : Rep A (r.get q) (s.getS (snum q)) := by
  obtain ⟨f, b⟩ := q
  rw [getS_eq]
  cases b
  · exact upper_lower (h.core.d f)
  · exact h.upper f

theorem get_true (r : Regs) (f : Freg) : r.get (f, true) = Expanded.upper (r.rs (.FR f)) (r.odd f) := rfl

theorem Stands.set (h : Stands A r s) (q : Freg × Bool) (hv : Rep A v w) (hn : Narrow v) :
    Stands A (r.set q v) (s.putS (snum q) w) := by
  obtain ⟨f, b⟩ := q
  rw [putS_eq]
  cases b
  · refine ⟨h.core.setS f hv hn, fun g => ?_⟩
    simp only [Bool.false_eq_true, if_false, get_true, Expanded.Regs.set, Expanded.Regs.setOdd, MState.setS, setD_d]
    by_cases e : g = f
    · subst e
      simp only [if_true, high_join, Asm.set]
      rw [upper_narrow hn]
      exact (h.upper g).word
    · simp only [e, if_false, Asm.set, Preg.FR.injEq]
      exact h.upper g
  · refine ⟨h.core.setD f (Rep.narrow (by rw [low_join]; exact upper_lower (h.core.d f)) (narrow_lower _)), fun g => ?_⟩
    simp only [if_true, get_true, Expanded.Regs.set, Expanded.Regs.setOdd, setD_d]
    by_cases e : g = f
    · subst e
      simp only [if_true, high_join, Asm.set]
      rw [upper_narrow (narrow_lower _)]
      exact hv.word
    · simp only [e, if_false, Asm.set, Preg.FR.injEq]
      exact h.upper g

/-- Changes that leave the D registers alone. -/
theorem Stands.congr (h : Stands A r s) {odd : Freg → Val} (ho : odd = r.odd) (core : Core A rs s') (hd : s'.d = s.d)
    (hr : ∀ f, rs (.FR f) = r.rs (.FR f)) : Stands A ⟨rs, odd⟩ s' := by
  subst ho
  refine ⟨core, fun f => ?_⟩
  rw [hd, get_true]
  change Rep A (Expanded.upper (rs (.FR f)) _) _
  rw [hr]
  exact h.upper f

theorem Stands.next (h : Stands A r s) : Stands A ⟨nextinstr r.rs, r.odd⟩ s.next :=
  h.congr rfl h.core.next rfl fun f => by simp [nextinstr, Asm.set]

theorem Rep.core (h : Rep A v w) : Rep A (Expanded.core v) w := by cases v <;> exact h

theorem Rep.vfp (h : Rep A v w) : Rep A (Expanded.vfp v) w := by
  cases v with
  | Vint n => rw [show w = _ from h]; simp only [Expanded.vfp, Rep, Float32'.to_of_bits]
  | _ => exact h.word

theorem narrow_vfp (v : Val) : Narrow (Expanded.vfp v) := by cases v <;> trivial

theorem RepD.pair (h₁ : Rep A v₁ w₁) (h₂ : Rep A v₂ w₂) : RepD A (Expanded.pair v₁ v₂) (join w₂ w₁) := by
  have low : RepD A (Expanded.vfp v₁) (join w₂ w₁) := Rep.narrow (by rw [low_join]; exact h₁.vfp) (narrow_vfp _)
  cases v₁ <;> cases v₂ <;> first | exact low | skip
  rw [show w₁ = _ from h₁, show w₂ = _ from h₂]
  simp only [Expanded.pair, RepD, Float.from_words, Float.to_of_bits, ofwords_join]

/-- One word that copies registers. -/
theorem Fits.copy {x : Inst} (st : Start A Z r m s) (hl : l = [always x]) (hw : words i = 1)
    (he : exec t x s = some s'.next) (hm : s'.mem = s.mem) (hpc : s'.pc = s.pc) (hc : Stands A r' s')
    (hr : Reads Z x s := by exact .none rfl) :
    Fits A Z t i l s ⟨⟨nextinstr r'.rs, r'.odd⟩, m⟩ := by
  subst hl
  refine ⟨_, .one he rfl ⟨fun x _ => congrFun hm x, hr⟩, ⟨hc.next, ?_, st.layout⟩, ?_⟩
  · exact (show s'.mem = s.mem from hm) ▸ st.mem
  · rw [hw, next_pc, hpc]; rfl

theorem putS_mem (s : MState) (q : Freg × Bool) (w : BitVec 32) :
    (s.putS (snum q) w).mem = s.mem ∧ (s.putS (snum q) w).pc = s.pc := by
  rw [putS_eq]; split <;> exact ⟨rfl, rfl⟩

theorem copy_step {e : Env} {ge : Symbols} {fn : Function} {st' : Expanded.State} (st : Start A Z r m s)
    (hi : r.move i = some r') (hl : lower e s.pc i = some l) (h : Expanded.exec cfg ge fn i ⟨r,m⟩ = some st') :
    Fits A Z cfg.target i l s st' := by
  have regs := st.regs
  have e' : st' = ⟨⟨nextinstr r'.rs, r'.odd⟩, m⟩ := by
    unfold Expanded.exec at h
    simp only [hi] at h
    exact (Option.some.inj h).symm
  subst e'
  cases i <;> first | (cases hi; done) | skip
  case Pfcpyd d a =>
    cases hi
    refine .copy (s' := s.setD (fnum d) (s.d (fnum a))) st (Option.some.inj hl).symm rfl rfl rfl rfl ⟨regs.core.setD d (regs.core.d a), fun g => ?_⟩
    simp only [get_true, Expanded.Regs.setOdd, setD_d]
    by_cases e : g = d
    · subst e
      simp only [if_true, Asm.set]
      exact regs.upper a
    · simp only [e, if_false, Asm.set, Preg.FR.injEq]
      exact regs.upper g
  case Pfcpy_sf d a =>
    cases hi
    exact .copy st (Option.some.inj hl).symm rfl rfl (putS_mem ..).1 (putS_mem ..).2 (regs.set _ (regs.get _) (narrow_get _ _))
  case Pfcpy_fs d a =>
    cases hi
    exact .copy st (Option.some.inj hl).symm rfl rfl (putS_mem ..).1 (putS_mem ..).2 (regs.set _ (regs.get _) (narrow_get _ _))
  case Pfcpy_if d a =>
    cases hi
    exact .copy (s' := s.setR (num d) (s.getS (snum (a,false)))) st (Option.some.inj hl).symm rfl (by simp [exec]) rfl rfl
      (regs.congr rfl (regs.core.setR d (regs.get (a,false)).core) rfl fun f => by simp [Asm.set])
  case Pfcpy_fi d a =>
    cases hi
    exact .copy (s' := s.putS (snum (d,false)) (s.x (num a))) st (Option.some.inj hl).symm rfl (by simp [exec]) (putS_mem ..).1 (putS_mem ..).2
      (regs.set _ (regs.core.x a).vfp (narrow_vfp _))
  case Pfcpy_iif lo top a =>
    cases hi
    have hl : (if lo = top then none else some [always (.core2 true (num lo) (num top) (fnum a))]) = some l := hl
    split at hl <;> cases hl
    rename_i hne
    have hne : num lo ≠ num top := fun h => hne (num_inj h)
    refine .copy (s' := (s.setR (num lo) (low (s.d (fnum a)))).setR (num top) (high (s.d (fnum a)))) st rfl rfl
      (by simp [exec, hne]) rfl rfl
      (regs.congr rfl ((regs.core.setR lo (Rep.core ?_)).setR top (Rep.core ?_)) rfl fun f => by simp [Asm.set])
    · have := regs.get (a,false); rwa [getS_eq] at this
    · exact regs.upper a
  case Pfcpy_fii d lo top =>
    cases hi
    refine .copy (s' := s.setD (fnum d) (join (s.x (num top)) (s.x (num lo)))) st (Option.some.inj hl).symm rfl (by simp [exec]) rfl rfl
      ⟨regs.core.setD d (.pair (regs.core.x lo) (regs.core.x top)), fun g => ?_⟩
    simp only [get_true, Expanded.Regs.setOdd, setD_d]
    by_cases e : g = d
    · subst e
      simp only [if_true, Asm.set, high_join]
      have h₁ := regs.core.x lo
      have h₂ := regs.core.x top
      generalize r.rs (.IR lo) = v₁ at h₁
      generalize r.rs (.IR top) = v₂ at h₂
      have other : ∀ v, Narrow v → Rep A (Expanded.upper v (Expanded.vfp v₂)) (s.x (num top)) := by
        intro v hv
        rw [upper_narrow hv]
        exact h₂.vfp.word
      cases v₁ <;> cases v₂ <;> first | exact other _ trivial | skip
      rename_i x y
      rw [show s.x (num top) = _ from h₂]
      simp only [Expanded.pair, Expanded.upper, Rep, Float32'.to_of_bits, Float.from_words, Float.to_of_bits, ofwords_join]
      exact (high_join y x).symm.trans (by simp [high, I64.hiword, BitVec.extractLsb'] <;> rfl)
    · simp only [e, if_false, Asm.set, Preg.FR.injEq]
      exact regs.upper g

end LCC.ARM.A32
