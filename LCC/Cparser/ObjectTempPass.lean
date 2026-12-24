/-
  Expressions with structure results and compound literals, and their normal
  form. `pass_sim` is the simulation.
-/
import LCC.Cparser.ObjectTempScatter

namespace LCC.Cparser.CSemantics.Objects.Temp
open Mem (perm valid_block)
open Ctypes (access_mode)
open Scalars (Fits)

variable {E S T U : Block → Prop} {X Y : Log} {w u : World} {Γ Γ' : Ctx} {base : Plan} {k : Nat}

/-! ## The simulation of expressions -/

/-- A step of the left side only. -/
theorem Fits.step' {α β γ : Type _} {r : β → γ → Prop} {x : Option α} {f : α → Option β} {y : Option γ}
    (k : ∀ a, x = some a → Fits r (f a) y) : Fits r (x >>= f) y := by
  intro c hc
  obtain ⟨a, ha, hc⟩ := Option.bind_eq_some_iff.mp hc
  exact k a ha c hc

/-- An assignment that is not joined with a call. -/
theorem plain_sim {op : C.binary_operator} {a b : C.exp} {u t : C.typ} (h : CtxT w Γ Γ')
    (hR : Ready w Γ' base k (temps Γ.names b ++ temps Γ.names a))
    (sa : ∀ ta, Γ.type a = some ta → SimT no
      (Sites Γ' base (k + (temps Γ.names b).length) (temps Γ.names a).length) w ItemRel (eval Γ w.left a)
      (Objects.eval Γ' w.right (pass Γ.names base (k + (temps Γ.names b).length) a)))
    (sb : ∀ tb, Γ.type b = some tb → ∀ w', Ext w w' → Ready w' Γ' base k (temps Γ.names b) → SimT no
      (Sites Γ' base k (temps Γ.names b).length) w' ItemRel (eval Γ w'.left b)
      (Objects.eval Γ' w'.right (pass Γ.names base k b))) :
    SimT no (Sites Γ' base k (temps Γ.names b ++ temps Γ.names a).length) w ItemRel
      (eval Γ w.left (.mk (.EBinop op a b u) t))
      (Objects.eval Γ' w.right (.mk (.EBinop op (pass Γ.names base (k + (temps Γ.names b).length) a)
        (pass Γ.names base k b) u) t)) := by
  simp only [eval, Objects.eval, ← h.names, Ctx.type, pass_etyp]
  exact Fits.step fun ta hta => Fits.step fun tb htb => evalBinary_simT op (sa ta hta)
    (fun w' X hw => sb tb htb w' hw.toExt (hR.fst.later h hw (Sites.apart h (.inr (Nat.le_refl _)))))
    snd_sites fst_sites

theorem spot_parts {N : Names} : ∀ {e : C.exp} {q : Ptrofs}, spot N origin.stamp e = some q → parts e
  | .mk (.EVar id) _, q, h => by
      simp only [spot] at h
      split at h
      · rename_i hi; exact hi
      · contradiction
  | .mk (.EUnop op e) _, q, h => by
      cases op with
      | Odot f =>
        simp only [spot] at h
        split at h
        · rename_i ho _; exact spot_parts (e := e) ho
        · contradiction
      | _ => simp [spot] at h
  | .mk (.EBinop op e i u) _, q, h => by
      cases op with
      | Oindex =>
        rcases i with ⟨d, ti⟩
        cases d with
        | EConst c => cases c with
          | CInt n k w =>
            simp only [spot] at h
            split at h
            · rename_i ho _ _; simp only [parts, spot_parts ho, Bool.and_self]
            · contradiction
          | _ => simp [spot] at h
        | _ => simp [spot] at h
      | _ => simp [spot] at h
  | .mk (.EConst _) _, _, h | .mk (.ESizeof _) _, _, h | .mk (.EAlignof _) _, _, h
  | .mk (.ECast _ _) _, _, h | .mk (.EConditional _ _ _) _, _, h | .mk (.ECall _ _) _, _, h
  | .mk (.ECompound _ _) _, _, h => by simp [spot] at h

/-- A literal in the initializer of a literal. -/
theorem inner_sim {σ : C.ident} {b b' : Block} {n : Int} (h : CtxT w Γ Γ') (hk : Known w Γ Γ' σ b b' n)
    {path e : C.exp} {es : List C.exp} (hin : inner Γ.names path e = some es) :
    SimT no S w Same (initial Γ (Ctx.only Γ b n) w.left path (.Init_single e))
      (Objects.perform Γ' (es.map (redirect (into σ))) w.right) := by
  have T : Named w Γ Γ' origin.stamp b b' (into σ) :=
    ⟨h, hk.maps, into_etyp, fun p q hq m => by
      rw [into_eval (Γ₁ := alone Γ.names b' n) (Γ₂ := Γ') h.names.symm (by rw [alone_find, hk.find]) p (spot_parts hq)]
      exact spot_eval (Γ := alone Γ.names b' n) (alone_find ..) hq m,
      fun i c _ hc e => hk.others i (e ▸ hc), fun l c hc e => hk.strings l (e ▸ hc)⟩
  intro o ho
  simp only [initial] at ho
  obtain ⟨s, hs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨tc, _, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨⟨j, _, Y⟩, h₁, ho⟩ := Option.bind_eq_some_iff.mp ho
  cases ho
  obtain ⟨q, hq⟩ : ∃ q, spot Γ.names origin.stamp path = some q := by
    have hl := hin
    unfold inner scatter gets at hl
    split at hl
    case h_2 => cases hl
    rename_i hg
    cases hg
    split at hl
    case isFalse => cases hl
    rename_i hc
    simp only [Bool.and_eq_true, laid] at hc
    obtain ⟨-, hal⟩ := hc
    split at hal
    · exact ⟨_, by assumption⟩
    · cases hal
  rw [spot_eval (Γ := Ctx.only Γ b n) (only_find Γ b n) hq w.left] at h₁
  obtain ⟨m₁', X', hrun, u, hu, -, hl₁, hr₁, hX⟩ := literal_world T hin hq hs h₁
  exact ⟨_, hrun, u, .of hu, hl₁, hr₁, hX, rfl⟩

/-- A call without the value of its result has the type void. -/
theorem dropped_etyp {N : Names} : ∀ {e : C.exp} {k : Nat}, ends N e →
    (effect N e (pass N base k e)).etyp = .TVoid []
  | .mk (.EBinop op a b _) _, k, h => by
      cases op with
      | Ocomma =>
        have h : ends N b = true := h
        simp only [effect, h, if_true, pass, mk_etyp]
      | _ => cases h
  | .mk (.ECall f as) t, k, h => by
      have h : isResult N (.mk (.ECall f as) t) = true := h
      simp only [pass, h, if_true, effect_result h]; rfl
  | .mk (.EConst _) _, _, h | .mk (.EVar _) _, _, h | .mk (.ESizeof _) _, _, h | .mk (.EAlignof _) _, _, h
  | .mk (.EUnop _ _) _, _, h | .mk (.ECast _ _) _, _, h | .mk (.EConditional _ _ _) _, _, h
  | .mk (.ECompound _ _) _, _, h => by cases h

mutual
/-- An expression and its normal form. -/
theorem pass_sim : ∀ (e : C.exp) (k : Nat) (w : World) (Γ Γ' : Ctx), CtxT w Γ Γ' →
    Ready w Γ' base k (temps Γ.names e) → (∃ t, Γ.type e = some t) → Passed base k w Γ Γ' e
  | .mk (.EConst c) t, k, w, Γ, Γ', h, _, _ => by
      refine Passed.of h rfl rfl ?_
      simp only [eval, pass]; exact leaf_simT h _ trivial
  | .mk (.ESizeof _) _, k, w, Γ, Γ', h, _, _ => by
      refine Passed.of h rfl rfl ?_
      simp only [eval, pass]; exact leaf_simT h _ trivial
  | .mk (.EAlignof _) _, k, w, Γ, Γ', h, _, _ => by
      refine Passed.of h rfl rfl ?_
      simp only [eval, pass]; exact leaf_simT h _ trivial
  | .mk (.EVar _) _, k, w, Γ, Γ', h, _, _ => by
      refine Passed.of h rfl rfl ?_
      simp only [eval, pass]; exact leaf_simT h _ trivial
  | .mk (.ECompound t i) ty, k, w, Γ, Γ', h, hR, _ => by
      refine Passed.of h rfl rfl ?_
      simp only [temps] at hR ⊢
      simp only [eval, pass]
      refine Fits.step' fun ct hct => ?_
      obtain ⟨ct', σ, hct', hσ, hv⟩ := ready_site hR.snd
      rw [← h.names, hct] at hct'; cases hct'
      rw [← h.names] at hσ
      have hself : Sites Γ' base (k + (initTemps Γ.names (.mk (.EVar origin) t) i).length) 1 σ :=
        ⟨_, _, Nat.le_refl _, by omega, hσ, rfl⟩
      obtain ⟨u, hu, h₁, h₂, h₃⟩ := partner (S := Sites Γ' base (k + (initTemps Γ.names (.mk (.EVar origin) t) i).length) 1)
        (X := []) (n := Γ.names.size ct) hv (h.valid _ _ hσ) (h.own _ _ hσ) hself
      have hnew : (∀ i, Γ.find i ≠ some (Mem.alloc w.left 0 (Γ.names.size ct)).2) ∧
          ∀ l, Γ.layout.literal l ≠ some (Mem.alloc w.left 0 (Γ.names.size ct)).2 := by
        have hf := Mem.fresh_block_alloc _ _ _ _ _ (rfl : Mem.alloc w.left 0 (Γ.names.size ct) = (_, _))
        refine ⟨fun i hi => hf ?_, fun l hl => hf ?_⟩
        · obtain ⟨_, _, hb⟩ := h.find _ _ hi
          exact Mem.valid_block_inject_1 hb w.inj
        · obtain ⟨_, _, hb⟩ := h.literal _ _ hl
          exact Mem.valid_block_inject_1 hb w.inj
      revert h₁ h₃ hu hnew
      change Into _ _ w u → _ → _ → _ → Fits _ (match Mem.alloc w.left 0 (Γ.names.size ct) with
        | (m, b) => _) _
      generalize Mem.alloc w.left 0 (Γ.names.size ct) = q
      obtain ⟨m, b⟩ := q
      intro hu h₁ h₃ hnew
      dsimp only at h₁ h₃ hu ⊢
      subst h₁
      have hk : Known u Γ Γ' (site base (k + (initTemps Γ.names (.mk (.EVar origin) t) i).length)) b σ
          (Γ.names.size ct) := ⟨h₃, hσ, hnew.1, hnew.2⟩
      intro o ho
      obtain ⟨⟨_, _, X⟩, hi, ho⟩ := Option.bind_eq_some_iff.mp ho
      cases ho
      obtain ⟨⟨_, _, L⟩, hp, v, hv, rfl, rfl, hX, _⟩ := initial_sim i (.mk (.EVar origin) t) k u Γ Γ'
        (h.mono hu.toExt) hk (by simp [parts, isOrigin])
        (hR.fst.later h hu (Sites.apart h (.inr (Nat.le_refl _)))) _ hi
      have hct' : Γ'.names.type t = some ct := by rw [← h.names]; exact hct
      have hc := literal_eval (ty := ty) hct' hk.find hp
      refine ⟨(.place σ POfs.zero, v.right, settle L), ?_, v, hu.then hv (snd_sites (ys := [t])) fst_sites
        (Marks.inl (Y := [mark b]) (.refl _)) (by marks), rfl, rfl, .left hX.settle, .place (hv.toExt.maps h₃)⟩
      rw [h₂]; exact hc
  | .mk (.EUnop op e) _, k, w, Γ, Γ', h, hR, _ => by
      refine Passed.of h rfl rfl ?_
      simp only [temps] at hR ⊢
      simp only [eval, pass, Objects.eval, ← h.names, Ctx.type, pass_etyp]
      exact Fits.step fun t ht => evalUnary_simT op (pass_sim e k w Γ Γ' h hR ⟨t, ht⟩).1
  | .mk (.ECast u e) _, k, w, Γ, Γ', h, hR, _ => by
      refine Passed.of h rfl rfl ?_
      simp only [temps] at hR ⊢
      simp only [eval, pass, Objects.eval, ← h.names, Ctx.type, pass_etyp]
      refine Fits.step fun t ht => Fits.step fun _ _ =>
        (converted_simT (pass_sim e k w Γ Γ' h hR ⟨t, ht⟩).1).bind ?_
      rintro ⟨v, _, X⟩ ⟨v', _, X'⟩ ⟨u, hu, rfl, rfl, hX, hv⟩
      exact SimT.done hu hX (.value hv)
  | .mk (.EConditional c a b) u, k, w, Γ, Γ', h, hR, _ => by
      refine Passed.of h rfl rfl ?_
      simp only [temps] at hR ⊢
      simp only [eval, pass, Objects.eval, ← h.names, Ctx.type, pass_etyp]
      refine Fits.step fun s hs => Fits.step fun t ht => Fits.step fun t' ht' => Fits.step fun _ _ => ?_
      have hb := hR.fst
      have ha := hR.snd.fst
      have hc := hR.snd.snd
      refine evalConditional_simT (pass_sim c _ w Γ Γ' h hc ⟨s, hs⟩).1
        (fun w' X hw => (pass_sim a _ w' Γ Γ' (h.mono hw.toExt)
          (ha.later h hw (Sites.apart h (.inr (Nat.le_refl _)))) ⟨t, ht⟩).1)
        (fun w' X hw => (pass_sim b _ w' Γ Γ' (h.mono hw.toExt)
          (hb.later h hw (Sites.apart h (.inr (by omega)))) ⟨t', ht'⟩).1) ?_ ?_ fst_sites
      · exact fun b hb => snd_sites b (snd_sites b hb)
      · exact fun b hb => snd_sites b (fst_sites b hb)
  | .mk (.EBinop op a b u) t, k, w, Γ, Γ', h, hR, ⟨t', ht'⟩ => by
      have hb := hR.fst
      have ha := hR.snd
      have dropped : Dropped base k w Γ Γ' (.mk (.EBinop op a b u) t) ∨
          ends Γ.names (.mk (.EBinop op a b u) t) = false := by
        cases op with
        | Ocomma =>
          by_cases he : ends Γ.names b = true
          · refine .inl fun t₀ ht₀ => ⟨.Tvoid, by simp only [effect, he, if_true, pass, Ctx.type, mk_etyp, Names.type], ?_⟩
            simp only [effect, he, if_true, pass, eval, Objects.eval, temps, ← h.names]
            simp only [Option.bind_eq_bind, load, Option.bind_assoc]
            refine Fits.step' fun s hs => Fits.step' fun tb htb => ?_
            obtain ⟨s', hs', hl⟩ := effect_simT (pass_sim a _ w Γ Γ' h ha ⟨s, hs⟩) hs
            have hb' : Γ'.type (effect Γ.names b (pass Γ.names base k b)) = some .Tvoid := by
              simp only [Ctx.type, dropped_etyp he, Names.type]
            simp only [hs', hb', Option.bind_some]
            refine comma_drop (r' := fun m => Objects.eval Γ' m (effect Γ.names b (pass Γ.names base k b))) hl (fun w' X hw => ?_) snd_sites fst_sites
            obtain ⟨t₂, ht₂, hr⟩ := effect_simT (pass_sim b _ w' Γ Γ' (h.mono hw.toExt)
              (hb.later h hw (Sites.apart h (.inr (Nat.le_refl _)))) ⟨tb, htb⟩) htb
            rw [hb'] at ht₂; cases ht₂
            exact hr
          · exact .inr (by simpa only [ends, Bool.not_eq_true] using he)
        | _ => exact .inr rfl
      suffices hs : SimT no (Sites Γ' base k (temps Γ.names (.mk (.EBinop op a b u) t)).length) w ItemRel
          (eval Γ w.left (.mk (.EBinop op a b u) t))
          (Objects.eval Γ' w.right (pass Γ.names base k (.mk (.EBinop op a b u) t))) from
        ⟨hs, fun h => by simp [isResult] at h, dropped.elim id fun he => .same h he hs⟩
      simp only [temps] at hR ⊢
      have next : ∀ tb, Γ.type b = some tb →
          NextT no (Sites Γ' base (k + (temps Γ.names b).length) (temps Γ.names a).length)
            (Sites Γ' base k (temps Γ.names b).length) w ItemRel (fun m => eval Γ m b)
            (fun m => Objects.eval Γ' m (pass Γ.names base k b)) := fun tb htb w' X hw =>
        (pass_sim b _ w' Γ Γ' (h.mono hw.toExt)
          (hb.later h hw (Sites.apart h (.inr (Nat.le_refl _)))) ⟨tb, htb⟩).1
      have plain := fun op => plain_sim (op := op) (u := u) (t := t) h hR
        (fun ta hta => (pass_sim a _ w Γ Γ' h ha ⟨ta, hta⟩).1)
        fun tb htb w' hw hR' => (pass_sim b _ w' Γ Γ' (h.mono hw) hR' ⟨tb, htb⟩).1
      simp only [pass]
      split
      · by_cases hr : (isResult Γ.names b && fixed a) = true
        · simp only [Bool.and_eq_true] at hr
          obtain ⟨hp, hta⟩ := fixed_pass (N := Γ.names) (base := base) (k + (temps Γ.names b).length) hr.2
          simp only [eval]
          refine Fits.step' fun s hs => Fits.step' fun tb htb => ?_
          rw [hp, hta, List.append_nil]
          exact assignment_simT h hr.2 (fixed_fits h hr.2) rfl ((pass_sim b k w Γ Γ' h hb ⟨tb, htb⟩).2.1 hr.1) hr.1 hs ht' htb
        by_cases hq : (isResult Γ.names b && (base.late && computed a)) = true
        · simp only [Bool.and_eq_true] at hq
          obtain ⟨hp, hta⟩ := reading_pass (N := Γ.names) (base := base) (k + (temps Γ.names b).length) (computed.reads hq.2.2)
          simp only [eval]
          refine Fits.step' fun s hs => Fits.step' fun tb htb => ?_
          have sa := (pass_sim a (k + (temps Γ.names b).length) w Γ Γ' h ha ⟨s, hs⟩).1
          rw [hp, hta] at sa
          rw [hp, hta, List.append_nil]
          exact late_simT h (hR.near hq.2.1) (l := fun m => eval Γ m a)
            (sa.weaken (fun _ h => h) fun b ⟨_, _, h₁, h₂, _⟩ => absurd h₂ (by simp; omega)) (computed.reads hq.2.2) rfl
            (fun w' X hw => (pass_sim b k w' Γ Γ' (h.mono hw.toExt) (hb.later h hw fun _ h => h.elim) ⟨tb, htb⟩).2.1 hq.1)
            hq.1 (.inr hq.2) hs ht' htb
        · have : assignment Γ.names base.late a b (pass Γ.names base (k + (temps Γ.names b).length) a)
              (pass Γ.names base k b) u t = .mk (.EBinop .Oassign
                (pass Γ.names base (k + (temps Γ.names b).length) a) (pass Γ.names base k b) u) t := by
            have : (isResult Γ.names b && (fixed a || (base.late && computed a))) = false := by
              revert hr hq
              cases isResult Γ.names b <;> cases fixed a <;> cases base.late <;> cases computed a <;> simp
            simp only [assignment, this]
          rw [this]
          exact plain _
      · simp only [eval]
        refine Fits.step' fun s hs => Fits.step' fun tb htb => ?_
        obtain ⟨s', hs', hl⟩ := effect_simT (pass_sim a _ w Γ Γ' h ha ⟨s, hs⟩) hs
        have hb' : Γ'.type (pass Γ.names base k b) = some tb := by
          simpa only [Ctx.type, ← h.names, pass_etyp] using htb
        simp only [Objects.eval, hs', hb', ← h.names, Option.bind_eq_bind, Option.bind_some]
        exact comma_simT hl (next tb htb) snd_sites fst_sites
      · exact plain _
  | .mk (.ECall f as) ty, k, w, Γ, Γ', h, hR, _ => by
      simp only [temps] at hR
      have hf := hR.fst
      have ha := hR.snd.fst
      have hs := hR.snd.snd
      have nextArgs : ∀ ts, NextT no (Sites Γ' base k (temps Γ.names f).length)
          (Sites Γ' base (k + (temps Γ.names f).length) (tempsList Γ.names as).length) w ListRel
          (evalArgs Γ · as ts)
          (Objects.evalArgs Γ' · (passList Γ.names base (k + (temps Γ.names f).length) as) ts) :=
        fun ts w' X hw => passList_sim as ts _ w' Γ Γ' (h.mono hw.toExt)
          (ha.later h hw (Sites.apart h (.inl (Nat.le_refl _))))
      by_cases hr : isResult Γ.names (.mk (.ECall f as) ty)
      · have hres : Result base k w Γ Γ' (.mk (.ECall f as) ty) := by
          have hr' := hr
          simp only [isResult] at hr'
          obtain ⟨s, hs'⟩ := Option.isSome_iff_exists.mp hr'
          obtain ⟨t, ht, hts⟩ := Option.bind_eq_some_iff.mp hs'
          simp only [hr, if_true] at hs hR ⊢
          obtain ⟨ct, σ, hct, hσ, hv⟩ := ready_site hs
          rw [← h.names] at hct hσ
          refine ⟨ct, k + (temps Γ.names f).length + (tempsList Γ.names as).length, σ,
            if ct = s then fill Γ.names.toComposites Γ.call t ct (eval Γ w.left f)
              fun m ts => evalArgs Γ m as ts else none,
            withResult base (k + (temps Γ.names f).length + (tempsList Γ.names as).length) ty
              (pass Γ.names base k f) (passList Γ.names base (k + (temps Γ.names f).length) as),
            by simp only [pass, hr, if_true, mk_etyp], rfl, hct, by simp only [Ctx.find, hσ], ?_, ?_⟩
          · simp only [eval, show Γ.type f = _ from ht, hts, hct, Option.bind_eq_bind, Option.bind_some]
            by_cases hcs : ct = s
            · subst hcs; simp [guard]
            · simp [guard, hcs]; rfl
          · split
            · rename_i hcs; subst hcs
              simp only [temps, hr, if_true]
              have hlen := congrArg List.length
                (passList_etyp (N := Γ.names) (base := base) (k + (temps Γ.names f).length) as)
              simp only [List.length_map] at hlen
              have hself : Sites Γ' base (k + (temps Γ.names f).length + (tempsList Γ.names as).length) 1 σ :=
                ⟨_, _, Nat.le_refl _, by omega, hσ, rfl⟩
              refine withResult_simT h hts hct hσ hv
                (by simpa only [Ctx.type, ← h.names, pass_etyp] using ht) hlen
                (pass_sim f k w Γ Γ' h hf ⟨t, ht⟩).1 nextArgs fst_sites
                (fun b hb => snd_sites b (fst_sites b hb))
                (fun hb => Sites.apart h (.inl (by omega)) σ hb hself)
                (fun hb => Sites.apart h (.inl (by omega)) σ hb hself)
                (hself.mono (by omega) (by simp; omega) σ)
            · exact .none
        exact ⟨hres.sim h, fun _ => hres, .result hr hres⟩
      · refine Passed.of h (by simpa only [ends, Bool.not_eq_true] using hr) (by simpa using hr) ?_
        simp only [pass, temps, hr, Bool.false_eq_true, if_false, List.append_nil]
        simp only [eval, Objects.eval, ← h.names, Ctx.type, pass_etyp]
        refine Fits.step fun t ht => ?_
        have hn : result t = none := by
          simp only [isResult, ht, Option.bind_some, Bool.not_eq_true, Option.isSome_eq_false_iff,
            Option.isNone_iff_eq_none] at hr
          exact hr
        have hus : Γ'.further t (passList Γ.names base (k + (temps Γ.names f).length) as) =
            Γ.further t as := by
          simp only [further_types, passList_etyp, h.names]
        simp only [hn, hus]
        exact Fits.step fun us _ => evalCall_simT h.call (pass_sim f k w Γ Γ' h hf ⟨t, ht⟩).1
          (fun ts => nextArgs (ts ++ us)) fst_sites snd_sites

theorem passList_sim : ∀ (as : List C.exp) (ts : List Ctypes.type) (k : Nat) (w : World)
    (Γ Γ' : Ctx), CtxT w Γ Γ' → Ready w Γ' base k (tempsList Γ.names as) →
      SimT no (Sites Γ' base k (tempsList Γ.names as).length) w ListRel (evalArgs Γ w.left as ts)
        (Objects.evalArgs Γ' w.right (passList Γ.names base k as) ts)
  | [], [], _, w, _, _, _, _ => by
      simp only [evalArgs, Objects.evalArgs, passList]; exact SimT.done .refl .nil .nil
  | [], _ :: _, _, _, _, _, _, _ => by simp only [evalArgs]; exact .none
  | _ :: _, [], _, _, _, _, _, _ => by simp only [evalArgs]; exact .none
  | a :: as, t :: ts, k, w, Γ, Γ', h, hR => by
      simp only [tempsList] at hR ⊢
      simp only [evalArgs, Objects.evalArgs, passList, ← h.names, Ctx.type, pass_etyp]
      exact Fits.step fun s hs => evalMore_simT
        (converted_simT (pass_sim a _ w Γ Γ' h hR.snd ⟨s, hs⟩).1)
        (fun w' X hw => passList_sim as ts _ w' Γ Γ' (h.mono hw.toExt)
          (hR.fst.later h hw (Sites.apart h (.inr (Nat.le_refl _))))) snd_sites fst_sites

/-- The assignments of an initializer to a new object. -/
theorem initial_sim : ∀ (i : C.init) (path : C.exp) (k : Nat) (w : World) (Γ Γ' : Ctx) {σ : C.ident}
    {b b' : Block} {n : Int}, CtxT w Γ Γ' → Known w Γ Γ' σ b b' n → parts path →
    Ready w Γ' base k (initTemps Γ.names path i) →
      SimT no (Sites Γ' base k (initTemps Γ.names path i).length) w Same
        (initial Γ (Ctx.only Γ b n) w.left path i)
        (Objects.perform Γ' (passInit Γ.names base k σ path i) w.right)
  | .Init_single e, path, k, w, Γ, Γ', σ, b, b', n, h, hk, hp, hR => by
      cases hin : inner Γ.names path e with
      | some es =>
        simp only [initTemps, passInit, hin]
        exact inner_sim h hk hin
      | none =>
      simp only [initTemps, hin, Option.isSome_none, Bool.false_eq_true, if_false] at hR ⊢
      simp only [initial, passInit, hin]
      refine Fits.step' fun s hs => Fits.step' fun tb htb => ?_
      have hs : Γ.names.type path.etyp = some s := hs
      have key : SimT no (Sites Γ' base k (temps Γ.names e).length) w ItemRel
          (evalBinary Γ.names.toComposites .Oassign s tb ((Ctx.only Γ b n).type path)
            (Objects.eval (Ctx.only Γ b n) w.left path) fun m => eval Γ m e)
          (Objects.eval Γ' w.right (setting Γ.names base.late path e (into σ path) (pass Γ.names base k e)
            path.etyp path.etyp)) := by
        have plain : SimT no (Sites Γ' base k (temps Γ.names e).length) w ItemRel
            (evalBinary Γ.names.toComposites .Oassign s tb ((Ctx.only Γ b n).type path)
              (Objects.eval (Ctx.only Γ b n) w.left path) fun m => eval Γ m e)
            (Objects.eval Γ' w.right (.mk (.EBinop .Oassign (into σ path) (pass Γ.names base k e) path.etyp)
              path.etyp)) := by
          simp only [Objects.eval, Ctx.type, into_etyp, pass_etyp, ← h.names, hs,
            show Γ.names.type e.etyp = some tb from htb, Option.bind_eq_bind, Option.bind_some]
          exact evalBinary_simT .Oassign (S := no) (r := fun m => eval Γ m e)
            (r' := fun m => Objects.eval Γ' m (pass Γ.names base k e)) (.of (part_sim h hk hp))
            (fun u X hu => (pass_sim e k u Γ Γ' (h.mono hu.toExt)
              (hR.later h hu fun _ h => h.elim) ⟨tb, htb⟩).1) (fun _ h => h.elim) (fun _ h => h)
        unfold setting
        split
        · exact plain
        by_cases hr : (isResult Γ.names e && fixed path) = true
        · simp only [Bool.and_eq_true] at hr
          exact assignment_simT (l := fun m => Objects.eval (Ctx.only Γ b n) m path) h hr.2
            (part_fits h.names hk hp hr.2) (into_etyp _) ((pass_sim e k w Γ Γ' h hR ⟨tb, htb⟩).2.1 hr.1) hr.1 hs hs htb
        by_cases hq : (isResult Γ.names e && (base.late && computed path)) = true
        · simp only [Bool.and_eq_true] at hq
          exact late_simT (l := fun m => Objects.eval (Ctx.only Γ b n) m path) h (hR.near hq.2.1)
            (.of (part_sim h hk hp)) (by rw [into_reading]; exact (computed.reads hq.2.2)) (into_etyp _)
            (fun w' X hw => (pass_sim e k w' Γ Γ' (h.mono hw.toExt) (hR.later h hw fun _ h => h.elim) ⟨tb, htb⟩).2.1 hq.1)
            hq.1 (.inr hq.2) hs hs htb
        · have : assignment Γ.names base.late path e (into σ path) (pass Γ.names base k e) path.etyp path.etyp =
              .mk (.EBinop .Oassign (into σ path) (pass Γ.names base k e) path.etyp) path.etyp := by
            have : (isResult Γ.names e && (fixed path || (base.late && computed path))) = false := by
              revert hr hq
              cases isResult Γ.names e <;> cases fixed path <;> cases base.late <;> cases computed path <;> simp
            simp only [assignment, this]
          rw [this]
          exact plain
      intro o ho
      obtain ⟨⟨i, _, X⟩, he, ho⟩ := Option.bind_eq_some_iff.mp ho
      cases ho
      obtain ⟨⟨i', _, X'⟩, he', u, hu, rfl, rfl, hX, hi⟩ := key _ he
      obtain ⟨v, rfl⟩ := assign_value he
      cases hi with
      | value hv =>
        exact ⟨((), u.right, X'), perform_one (by simpa only [Ctx.type, setting_etyp, ← h.names] using hs) he',
          u, hu, rfl, rfl, hX, rfl⟩
  | .Init_union _ f i, path, k, w, Γ, Γ', σ, b, b', n, h, hk, hp, hR => by
      simp only [initTemps] at hR ⊢
      simp only [initial, passInit]
      exact initial_sim i _ k w Γ Γ' h hk (parts_dot hp f) hR
  | .Init_struct _ fs, path, k, w, Γ, Γ', σ, b, b', n, h, hk, hp, hR => by
      simp only [initTemps] at hR ⊢
      simp only [initial, passInit]
      exact fields_sim fs _ k w Γ Γ' h hk hp hR
  | .Init_array is, path, k, w, Γ, Γ', σ, b, b', n, h, hk, hp, hR => by
      simp only [initTemps] at hR ⊢
      simp only [initial, passInit]
      split at hR
      · rename_i t n' a hu
        simp only [hu]
        exact elements_sim is _ _ _ _ k w Γ Γ' h hk hp hR
      · split
        · rename_i h₁ _ _ _ _ h₂; exact absurd h₂ (h₁ _ _ _)
        · exact .none

theorem elements_sim : ∀ (is : List C.init) (path : C.exp) (t : C.typ) (l j k : Nat) (w : World) (Γ Γ' : Ctx)
    {σ : C.ident} {b b' : Block} {n : Int}, CtxT w Γ Γ' → Known w Γ Γ' σ b b' n → parts path →
    Ready w Γ' base k (elementsTemps Γ.names path t l j is) →
      SimT no (Sites Γ' base k (elementsTemps Γ.names path t l j is).length) w Same
        (elements Γ (Ctx.only Γ b n) w.left path t l j is)
        (Objects.perform Γ' (passElements Γ.names base k σ path t l j is) w.right)
  | [], path, t, l, j, k, w, Γ, Γ', σ, b, b', n, h, hk, hp, hR => by
      simp only [elementsTemps] at hR ⊢
      simp only [elements, passElements]
      by_cases hz : (zeros Γ.names path t l j).all parts = true
      · refine Fits.step' fun zs hm => ?_
        have hzs : zeros Γ.names path t l j = zs.flatten := by simp only [zeros, hm]
        rw [hzs] at hz ⊢
        exact (SimT.of (zeros_sim h hk hz)).weaken (fun _ h => h) (S := no) (fun _ h => h.elim)
      · rw [if_neg hz] at hR
        obtain ⟨ct, _, hc, _⟩ := ready_site hR
        simp [unsized, Names.type] at hc
  | i :: is, path, t, l, j, k, w, Γ, Γ', σ, b, b', n, h, hk, hp, hR => by
      simp only [elementsTemps] at hR ⊢
      simp only [elements, passElements]
      refine Fits.step' fun _ _ => ?_
      exact perform_then (ys := initTemps Γ.names (index path j t) i) (xs := elementsTemps Γ.names path t l (j + 1) is)
        (q := fun m => elements Γ (Ctx.only Γ b n) m path t l (j + 1) is) h
        (initial_sim i _ _ w Γ Γ' h hk (parts_index hp j t) hR.snd)
        (fun u X hu => elements_sim is path t l (j + 1) _ u Γ Γ' (h.mono hu.toExt) (hk.mono hu.toExt) hp
          (hR.fst.later h hu (Sites.apart h (.inr (Nat.le_refl _)))))

theorem fields_sim : ∀ (fs : List (C.field × C.init)) (path : C.exp) (k : Nat) (w : World) (Γ Γ' : Ctx)
    {σ : C.ident} {b b' : Block} {n : Int}, CtxT w Γ Γ' → Known w Γ Γ' σ b b' n → parts path →
    Ready w Γ' base k (fieldsTemps Γ.names path fs) →
      SimT no (Sites Γ' base k (fieldsTemps Γ.names path fs).length) w Same
        (fields Γ (Ctx.only Γ b n) w.left path fs)
        (Objects.perform Γ' (passFields Γ.names base k σ path fs) w.right)
  | [], path, k, w, Γ, Γ', σ, b, b', n, h, hk, hp, hR => by
      simp only [fields, passFields, Objects.perform]; exact SimT.done .refl .nil rfl
  | (f, i) :: fs, path, k, w, Γ, Γ', σ, b, b', n, h, hk, hp, hR => by
      simp only [fieldsTemps] at hR ⊢
      simp only [fields, passFields]
      exact perform_then (ys := initTemps Γ.names (dot path f) i) (xs := fieldsTemps Γ.names path fs)
        (q := fun m => fields Γ (Ctx.only Γ b n) m path fs) h
        (initial_sim i _ _ w Γ Γ' h hk (parts_dot hp f) hR.snd)
        (fun u X hu => fields_sim fs path _ u Γ Γ' (h.mono hu.toExt) (hk.mono hu.toExt) hp
          (hR.fst.later h hu (Sites.apart h (.inr (Nat.le_refl _)))))
end

end LCC.Cparser.CSemantics.Objects.Temp
