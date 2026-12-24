/-
  Functions and calls. The normal form of a function has more objects, for
  literals and for the results of calls (ObjectTempFrame).
-/
import LCC.Cparser.ObjectTempFrame
import LCC.Cparser.ObjectModel
import LCC.Cparser.ObjectPlaces

namespace LCC.Cparser.CSemantics.Objects.Temp
open Mem (Renaming perm valid_block)
open Scalars (Fits Target holds here asBlock)

variable {N : Names} {base : Plan} {f : C.fundef} {w u : World}

/-! ## The normal form of a function -/

theorem lower_nested : nested (lower N base f).fd_body = [] := by
  simp only [lower, nested_asBlock, passStmt_nested]

theorem mem_of_lookup {β : Type} : ∀ {l : List (Nat × β)} {i : Nat} {s : β},
    l.lookup i = some s → (i, s) ∈ l
  | [], _, _, h => by cases h
  | (j, t) :: l, i, s, h => by
      rw [List.lookup_cons] at h
      split at h
      · rename_i hi; rw [beq_iff_eq] at hi; cases h; simp [hi]
      · exact List.mem_cons_of_mem _ (mem_of_lookup h)

theorem lookup_absent {β : Type} {l : List (Nat × β)} {i : Nat} (h : i ∉ l.map (·.1)) :
    l.lookup i = none := by
  cases hl : l.lookup i with
  | none => rfl
  | some s => exact absurd (List.mem_map.mpr ⟨_, mem_of_lookup hl, rfl⟩) h

theorem nodup_same {α β : Type} {g : α → β} : ∀ {l : List α}, (l.map g).Nodup → ∀ {a b : α},
    a ∈ l → b ∈ l → g a = g b → a = b
  | x :: l, h, a, b, ha, hb, he => by
      simp only [List.map_cons, List.nodup_cons] at h
      rcases List.mem_cons.mp ha with h₁ | h₁ <;> rcases List.mem_cons.mp hb with h₂ | h₂
      · rw [h₁, h₂]
      · exact (h.1 (List.mem_map.mpr ⟨b, h₂, by rw [← he, h₁]⟩)).elim
      · exact (h.1 (List.mem_map.mpr ⟨a, h₁, by rw [he, h₂]⟩)).elim
      · exact nodup_same h.2 h₁ h₂ he

/-! ## Jumps and exit -/

variable {E : Block → Prop} {R : Ctypes.type}

theorem finish_simT {e e' : String → Mem → Option (Out Flow)} :
    ∀ {n n' : Nat}, n ≤ n' → ∀ (w : World), (∀ l, NextE E w FlowRel (e l) (e' l)) →
      ∀ {o o'}, LaterT E no w FlowRel o o' → SimT E no w World.rel (finish R e n o) (finish R e' n' o')
  | n, n', hn, w, he, (o, _, X), (o', _, X'), ⟨u, hu, h₁, h₂, hX, ho⟩ => by
      dsimp only at h₁ h₂; subst h₁ h₂
      have id : ∀ b, no b → no b := fun _ h => h
      cases ho with
      | normal =>
        simp only [finish]
        split
        · exact SimT.done hu hX (.val_inject_undef _)
        · exact .none
      | returned hv => simp only [finish]; exact SimT.done hu hX hv
      | broken => simp only [finish]; exact .none
      | continued => simp only [finish]; exact .none
      | jumped l =>
        cases n with
        | zero => exact .none
        | succ n =>
          cases n' with
          | zero => omega
          | succ n' =>
            simp only [finish]
            refine (he l u hu.le).bind fun _ _ ho => after_simT hu id id hX ?_
            exact finish_simT (Nat.le_of_succ_le_succ hn) u
              (fun l v hv => he l v (w.le_trans hu.le hv)) ho

/-! ## Activations -/

variable {φ ψ : Oracle} {Λ Λ' : Layout} {n n' : Nat}

/-- A function and its normal form, in related worlds. -/
theorem runFun_pass (hφ : OracleT w φ ψ) (hψ : base.late = true → ∃ calm, LocalOracle ψ calm) (hΛ : LayoutRel w Λ Λ')
    (hs : ∀ i b, Λ.symbol i = some b → i < base) (hsep : Λ.Distinct) (hf : placed N base f) (hn : n ≤ n')
    {vs vs' : List Val} (hvs : ListRel w vs vs') :
    SimT no no w World.rel (runFun N Λ φ n f vs w.left)
      (Objects.runFun N Λ' ψ n' (lower N base f) vs' w.right) := by
  simp only [placed, Bool.and_eq_true] at hf
  obtain ⟨⟨⟨hstamps, hsame⟩, htypes⟩, hsupply⟩ := hf
  have hsame := equalParams_eq hsame
  unfold runFun Objects.runFun
  refine guard_fits (fun h => h) fun _ => ?_
  change SimT no no w World.rel (_ >>= _) (N.type f.fd_ret >>= _)
  refine Fits.step fun R _ => ?_
  intro r hr
  obtain ⟨ds, hds, hr⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨is, his, hr⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨ds', hds', hd⟩ := sizes_rel true hds
  obtain ⟨is', his', hi⟩ := sizes_rel false his
  rw [hds] at hds'; cases hds'
  obtain ⟨fs, hfs, hlive⟩ := sizes_some htypes
  have hinner : sizes N false (nested (lower N base f).fd_body) = some [] := by rw [lower_nested]; rfl
  rw [hfs, hinner]
  simp only [Option.bind_eq_bind, Option.bind_some, List.append_nil]
  have hpos : ∀ d ∈ ds ++ is, 0 ≤ d.2.1 := fun d h => (List.mem_append.mp h).elim
    (sizes_pos true hds d) (sizes_pos false his d)
  have hlow : fs.filter (fun d => early base d.1) = ds ++ is' := by
    have := sizes_filter (p := early base) hfs
    rw [show (frame (lower N base f)).filter (fun q => early base q.1.stamp) = _ from hsame, sizes_append,
      hds, his'] at this
    exact (Option.some.inj this).symm
  have hold := allocate_fresh (ds ++ is) w.left
  -- the objects of the function, and the others only on the right
  obtain ⟨u, hu, hl, hr', hE, howned, hvacant⟩ := allocate_merge (p := early base) fs w
    (by rw [hlow]; exact forall2_append hd hi) hlive hpos
  have hfresh := allocate_fresh fs w.right
  have hstampsE := allocate_stamps fs w.right
  have hsited := fun Γ' hN h => supplied_sited (base := base) (N := N) (Γ' := Γ') hN (m := w.right) hfs h hsupply
  revert hr
  generalize ha : allocate (ds ++ is) w.left = p at *
  generalize ha' : allocate fs w.right = p' at *
  rcases p with ⟨E, m⟩
  rcases p' with ⟨E', m'⟩
  dsimp only at hl hr' hE hfresh hstampsE hsited howned hvacant hold
  subst hl hr'
  dsimp only
  intro hr
  have hlook : ∀ i : Nat, i < base → (E'.filter fun s => early base s.1).lookup i = E'.lookup i := fun i hi =>
    lookup_filter (decide_eq_true hi)
  have hslot : ∀ i s, E.lookup i = some s → i < base ∧ ∃ s', E'.lookup i = some s' ∧ SlotRel u (i, s) (i, s') := by
    intro i s h
    rcases hE.lookup i with ⟨h₁, _⟩ | ⟨t, s', h₁, h₂, hs'⟩
    · rw [h₁] at h; contradiction
    · rw [h₁] at h; cases h
      have hi : i < base := of_decide_eq_true (List.mem_filter.mp (mem_of_lookup h₂)).2
      exact ⟨hi, s', by rw [← hlook i hi, h₂], hs'⟩
  have hΓ : CtxT u ⟨N, Λ, φ, E⟩ ⟨N, Λ', ψ, E'⟩ := {
    names := rfl
    literal := (hΛ.mono hu).literal
    call := hφ.mono (.of hu)
    find := by
      intro i b hb
      simp only [Ctx.find] at hb ⊢
      cases h₁ : E.lookup i with
      | none =>
        rw [h₁] at hb
        have h₂ : E'.lookup i = none := by
          rw [← hlook i (hs i b hb)]
          rcases hE.lookup i with ⟨_, h₂⟩ | ⟨_, _, h₂, _⟩
          · exact h₂
          · rw [h₁] at h₂; contradiction
        rw [h₂]
        exact (hΛ.mono hu).symbol i b hb
      | some s =>
        rw [h₁] at hb
        obtain ⟨_, s', h₂, hs'⟩ := hslot i s h₁
        rw [h₂]
        cases hb
        exact ⟨_, rfl, hs'.2.1⟩
    room := by
      intro i s h
      obtain ⟨_, s', _, hs'⟩ := hslot i s h
      exact ⟨_, hs'.2.1, hs'.2.2.2⟩
    valid := fun i s h => (howned _ (mem_of_lookup h)).valid
    own := fun i s h => (howned _ (mem_of_lookup h)).own
    once := by
      intro i j s t h₁ h₂ he
      have := nodup_same hfresh.2.1 (mem_of_lookup h₁) (mem_of_lookup h₂) he
      exact congrArg (·.1) this
    solo := by
      intro i j b hi hj
      have old : ∀ k c, Λ.symbol k = some c → ∀ s ∈ E, s.2.1 ≠ c := fun k c hk s hs he => by
        obtain ⟨c', _, hc⟩ := hΛ.symbol k c hk
        exact hold.1 s hs (he ▸ Mem.valid_block_inject_1 hc w.inj)
      simp only [Ctx.find] at hi hj
      cases h₁ : E.lookup i with
      | none =>
        cases h₂ : E.lookup j with
        | none => rw [h₁] at hi; rw [h₂] at hj; exact hsep.symbols i j b hi hj
        | some t =>
          rw [h₁] at hi; rw [h₂] at hj; cases hj
          exact absurd rfl (old i _ hi _ (mem_of_lookup h₂))
      | some s =>
        cases h₂ : E.lookup j with
        | none =>
          rw [h₁] at hi; rw [h₂] at hj; cases hi
          exact absurd rfl (old j _ hj _ (mem_of_lookup h₁))
        | some t =>
          rw [h₁] at hi; rw [h₂] at hj; cases hi
          exact congrArg (·.1) (nodup_same hold.2.1 (mem_of_lookup h₁) (mem_of_lookup h₂) (Option.some.inj hj).symm)
    strings := by
      intro c i b hc hi
      simp only [Ctx.find] at hi
      cases h₁ : E.lookup i with
      | none => rw [h₁] at hi; exact hsep.strings c i b hc hi
      | some s =>
        rw [h₁] at hi; cases hi
        obtain ⟨c', _, hc⟩ := hΛ.literal c _ hc
        exact hold.1 _ (mem_of_lookup h₁) (Mem.valid_block_inject_1 hc w.inj) }
  let S := Sites ⟨N, Λ', ψ, E'⟩ base 0 (stmtTemps N f.fd_body).length
  have hS : ∀ b, S b → ∃ s ∈ E', early base s.1 = false ∧ s.2.1 = b := by
    rintro b ⟨i, s, _, _, h, rfl⟩
    exact ⟨_, mem_of_lookup h, decide_eq_false (by dsimp only; omega), rfl⟩
  have hR : Ready u ⟨N, Λ', ψ, E'⟩ base 0 (stmtTemps N f.fd_body) := by
    refine ⟨hsited _ rfl rfl, fun b hb c d => ?_, hψ⟩
    obtain ⟨s, hs, hsl, rfl⟩ := hS b hb; exact hvacant s hs hsl c d
  -- the parameters
  obtain ⟨m₂, hb, hr⟩ := Option.bind_eq_some_iff.mp hr
  have hbl := hb
  obtain ⟨m₂', hb', u₂, hu₂, rfl, rfl⟩ := bindParams_sim f.fd_params u hE (hvs.mono hu) _ hb
  have hparams : E'.map (·.1) = f.fd_params.map (·.1.stamp) ++
      ((lower N base f).fd_locals.map fun d => (d.id, d.ty)).map (·.1.stamp) := by
    rw [hstampsE, sizes_stamps hfs, frame, List.map_append]; rfl
  have hb' := bindParams_filter hparams (List.all_eq_true.mpr fun q hq =>
    List.all_eq_true.mp hstamps q (by simp [frame, hq])) hb'
  have hw₂ := w.le_trans hu hu₂
  have hR := hR.le hΓ hu₂
  have hΓ := hΓ.mono (.of hu₂)
  -- the body
  obtain ⟨o, ho, hr⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨⟨v, m₃, X⟩, hx, hr⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨m₄, hf, hr⟩ := Option.bind_eq_some_iff.mp hr
  cases hr
  have hS' : ∀ v, u ≤ v → ∀ b, S b → valid_block v.right b := by
    intro v hv b hb
    obtain ⟨s, hs, _, rfl⟩ := hS b hb
    exact hv.right (howned s hs).valid
  obtain ⟨o', ho', hoo⟩ := enclose_simT (E := S)
    (run_pass (R := R) hn f.fd_body 0 u₂ hΓ hR fun _ h => h) (hS' u₂ hu₂) (fun _ h => h) o ho
  have hj : ∀ l, NextE S u₂ FlowRel
      (fun m => enclose (resume ⟨N, Λ, φ, E⟩ R n (.label l) m f.fd_body))
      (fun m => Objects.resume ⟨N, Λ', ψ, E'⟩ R n' (.label l) m
        (asBlock (passStmt N base 0 f.fd_body))) := by
    intro l u₃ hu₃
    simp only [resume_pass_block]
    by_cases hh : holds (.label l) f.fd_body
    · exact enclose_simT (resume_pass hn f.fd_body (.label l) 0 hh u₃ (hΓ.mono (.of hu₃))
        (hR.le hΓ hu₃) fun _ h => h) (hS' u₃ (u.le_trans hu₂ hu₃)) fun _ h => h
    · rw [resume_none _ _ (by simpa using hh)]; exact .none
  obtain ⟨⟨v', _, X'⟩, hx', u₄, hu₄, h₁, rfl, hX, hv⟩ := finish_simT hn u₂ hj hoo _ hx
  dsimp only at h₁ hX hv
  subst h₁
  have hu₄ := hu₄.le
  have huu := u.le_trans hu₂ hu₄
  have hw₄ := w.le_trans hw₂ hu₄
  -- the end
  obtain ⟨z, hz, hzmap, hzl, hfree⟩ := leave_merge hw₄ (SlotsRel.mono huu hE) hfresh.2.1 hfresh.1
    (fun s hs => (howned s hs).mono huu)
    (fun s hs hp => vacant_le huu (howned s hs).valid (hvacant s hs hp)) ds.length hf
  have hlen' : E'.length = fs.length := hfresh.2.2
  refine ⟨(v', z.right, settle (before w.right.nextblock (paramReads N f.fd_params vs' ++ X'))), ?_, z, .of hz, hzl, rfl, ?_, ?_⟩
  · change (bindParams N f.fd_params E' vs' u.right).bind _ = _
    rw [hb', Option.bind_some]
    refine Option.bind_eq_some_iff.mpr ⟨o', by rw [← ho']; exact run_pass_block .., ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨_, hx', ?_⟩
    dsimp only
    rw [List.drop_of_length_le (by omega), List.take_of_length_le (by omega)]
    exact Option.bind_eq_some_iff.mpr ⟨z.right, hfree, rfl⟩
  · have := (LogSub.before hw₄ (fun b hb => by obtain ⟨s, hs, _, rfl⟩ := hS b hb; exact hfresh.1 s hs)
      ((LogSub.of (paramReads_rel f.fd_params hbl (hvs.mono hw₄))).append hX)).settle
    exact this.mono (fun _ h => h) fun {_ _} h => by
      simp only [World.maps, hzmap]; exact h
  · change Val.inject z.map v v'
    rw [hzmap]; exact hv

/-! ## Calls -/

def low (N : Names) (base : Plan) : Callee → Callee
  | .defined f => .defined (lower N base f)
  | .external name t => .external name t

/-- The functions on the right are the normal forms of those on the left. -/
def CodeT (N : Names) (base : Plan) (w : World) (code code' : Block → Option Callee) : Prop :=
  ∀ b c, code b = some c → (∃ b', w.maps b b' ∧ code' b' = some (low N base c)) ∧
    ∀ f, c = .defined f → placed N base f

theorem lower_type : funType N (lower N base f) = funType N f := rfl

theorem callWith_pass {X : Model} (hX : X.Natural) {calm : Calm} (hl : base.late = true → X.Local calm) {code code' : Block → Option Callee}
    (hc : CodeT N base w code code') (hΛ : LayoutRel w Λ Λ')
    (hs : ∀ i b, Λ.symbol i = some b → i < base) (hsep : Λ.Distinct)
    (hflat : ∀ b f, code' b = some (.defined f) → nested f.fd_body = []) : ∀ {n n' : Nat}, n ≤ n' →
      OracleT w (callWith X N Λ code n) (Objects.callWith X N Λ' code' n')
  | 0, _, _ => fun _ _ _ _ _ _ _ _ _ => .none
  | _+1, 0, h => by omega
  | n+1, n'+1, h => by
      intro u hu b b' hb t vs vs' hvs
      have hn := Nat.le_of_succ_le_succ h
      simp only [callWith, Objects.callWith]
      intro r hr
      obtain ⟨c, hc', hr⟩ := Option.bind_eq_some_iff.mp hr
      obtain ⟨⟨b₂, hb₂, hf'⟩, hp⟩ := hc b c hc'
      have := hb.symm.trans (hu.maps hb₂)
      cases this
      rw [hf']
      have hΛ' : LayoutRel u Λ Λ' :=
        ⟨fun i b e => let ⟨b', h', hb⟩ := hΛ.symbol i b e; ⟨b', h', hu.maps hb⟩,
          fun i b e => let ⟨b', h', hb⟩ := hΛ.literal i b e; ⟨b', h', hu.maps hb⟩⟩
      cases c with
      | defined f =>
        exact guard_fits (fun h => h) (fun _ => runFun_pass
          ((callWith_pass hX hl hc hΛ hs hsep hflat hn).mono hu) (fun h => ⟨calm, callWith_local (hl h) hflat _⟩) hΛ' hs hsep (hp f rfl) hn hvs) r hr
      | external name v =>
        refine guard_fits (fun h => h) (fun _ => ?_) r hr
        cases t <;> first | exact .none | exact SimT.of (hX _ _ _ _ _ hvs)

end LCC.Cparser.CSemantics.Objects.Temp
