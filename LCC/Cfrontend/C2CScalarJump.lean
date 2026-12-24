/-
  Jumps: the arms of a switch, goto into any statement, and the statement
  theorem. Csem finds a label by descending from the body of the function
  and rebuilds the continuation on the way. The typed evaluator descends
  in the same way and resumes at the label, so both agree at each level.
-/
import LCC.Cfrontend.C2CScalarStmt
import LCC.Cparser.ScalarFlat

namespace LCC.Cfrontend.C2CProof.Scalars
open Cparser Csem Ctypes Csyntax Cop
open Cparser.CSemantics.Scalars hiding Args

/-! ## Selection -/

/-- Without the labels of an inner switch, a statement has no case. -/
theorem normal_holds {t : Target} (ht : t.deep = false) : ∀ s, normal s → holds t s = false
  | .mk .Sskip _, _ | .mk (.Sdo _) _, _ | .mk .Sbreak _, _ | .mk .Scontinue _, _
  | .mk (.Sgoto _) _, _ | .mk (.Sreturn _) _, _ => by simp only [holds]
  | .mk (.Sasm ..) _, h | .mk (.Sdecl _) _, h | .mk (.Sblock _) _, h => by simp [normal] at h
  | .mk (.Sseq a b) _, h | .mk (.Sif _ a b) _, h => by
      simp only [normal, Bool.and_eq_true] at h
      simp only [holds, normal_holds ht a h.1, normal_holds ht b h.2, Bool.or_self]
  | .mk (.Swhile _ b) _, h | .mk (.Sdowhile b _) _, h | .mk (.Sfor _ _ _ b) _, h => by
      simp only [normal] at h
      simp only [holds, normal_holds ht b h]
  | .mk (.Sswitch _ b) _, _ => by simp only [holds, ht, Bool.false_and]
  | .mk (.Slabeled l s) _, h => by
      simp only [normal, Bool.and_eq_true] at h
      simp only [holds, normal_holds ht s h.2, Bool.or_false]
      cases l <;> cases t <;> simp_all [isCase, Target.hits, Target.deep]

variable [ExternalCalls] {A : Ctx} {ρ ρ' : Store} {m m' : Mem} {a : C.exp} {s t i j b : C.stmt}
  {k : cont} {n : Nat} {o o' : Flow} {wide : Bool}

/-- What a statement does when it is entered at one of its labels. -/
structure Jumps (A : Ctx) (s : C.stmt) : Prop where
  found : ∀ l k, holds (.label l) s → ∃ u k', find_label (A.F l) (trS A.F s) k = some (u, k') ∧
    call_cont k' = call_cont k ∧ ∀ n ρ o m, resume A.φ A.R n (.label l) ρ s = some o →
      Ready A ρ m → After A k o → Goes A u k' m
  missing : ∀ l k, holds (.label l) s = false → find_label (A.F l) (trS A.F s) k = none

structure Sound (A : Ctx) (s : C.stmt) : Prop where
  run : RunOk A s
  jumps : Jumps A s

/-- The arms of a normalized switch. -/
structure Arms (A : Ctx) (wide : Bool) (b : C.stmt) : Prop where
  enter : ∀ n ρ o k m, run A.φ A.R n ρ b = some o → Ready A ρ m → After A k o →
    Goes A (seq_of_labeled_statement (trC A.F wide b)) k m
  case : ∀ z, holds (.case wide z) b → ∃ sl, select_switch_case z (trC A.F wide b) = some sl ∧
    ∀ n ρ o k m, resume A.φ A.R n (.case wide z) ρ b = some o → Ready A ρ m → After A k o →
      Goes A (seq_of_labeled_statement sl) k m
  no_case : ∀ z, holds (.case wide z) b = false → select_switch_case z (trC A.F wide b) = none
  default : ∀ n ρ o k m, resume A.φ A.R n .default ρ b = some o → Ready A ρ m → After A k o →
    Goes A (seq_of_labeled_statement (select_switch_default (trC A.F wide b))) k m
  no_default : holds .default b = false → select_switch_default (trC A.F wide b) = .LSnil
  found : ∀ l k, holds (.label l) b → ∃ u k', find_label_ls (A.F l) (trC A.F wide b) k = some (u, k') ∧
    call_cont k' = call_cont k ∧ ∀ n ρ o m, resume A.φ A.R n (.label l) ρ b = some o →
      Ready A ρ m → After A k o → Goes A u k' m
  missing : ∀ l k, holds (.label l) b = false → find_label_ls (A.F l) (trC A.F wide b) k = none

theorem Arms.skip (loc : C.location) : Arms A wide (.mk .Sskip loc) where
  enter := by
    intro n ρ o k m he hr ha
    simp only [run] at he
    cases he
    simp only [trC, seq_of_labeled_statement]
    exact ha m hr
  case := by intro z h; simp [holds] at h
  no_case := by intro z _; simp only [trC, select_switch_case]
  default := by intro n ρ o k m he; simp [resume] at he
  no_default := by intro _; simp only [trC, select_switch_default]
  found := by intro l k h; simp [holds] at h
  missing := by intro l k _; simp only [trC, find_label_ls]

/-- One arm in front of other arms. -/
theorem Arms.cons {l : C.slabel} (hl : isCase l) (hn : normal s) (hs : Sound A s)
    (hb : Arms A wide b) (loc loc' : C.location) :
    Arms A wide (.mk (.Sseq (.mk (.Slabeled l s) loc) b) loc') := by
  have start : ∀ n ρ o k m, ((run A.φ A.R n ρ s).bind fun o' =>
      andThen o' fun σ => run A.φ A.R n σ b) = some o → Ready A ρ m → After A k o →
      Goes A (.Ssequence (trS A.F s) (seq_of_labeled_statement (trC A.F wide b))) k m := by
    intro n ρ o k m he hr ha
    simp only [Option.bind_eq_some_iff] at he
    obtain ⟨o', ho', he⟩ := he
    exact Exits.of_statement (.step_seq ..) (by only)
      (hs.run n ρ o' _ m ho' hr (after_seq he (fun ρ m h hr => hb.enter n ρ o k m h hr ha) ha))
  have none (t : Target) (ht : t.deep = false) : holds t s = false := normal_holds ht s hn
  have nohit (x : String) : Target.hits (.label x) l = false := by
    cases l <;> first | rfl | cases hl
  constructor
  · intro n ρ o k m he hr ha
    simp only [trC, seq_of_labeled_statement]
    simp only [run] at he
    exact start n ρ o k m he hr ha
  · intro z h
    simp only [holds, none (.case wide z) rfl, Bool.or_false, Bool.or_eq_true] at h
    simp only [trC]
    by_cases hit : Target.hits (.case wide z) l
    · cases l with
      | Slabel x => cases hl
      | Sdefault => cases hit
      | Scase e v =>
        have hv : caseValue wide v = z := by simpa [Target.hits] using hit
        refine ⟨_, by simp only [caseKey, select_switch_case, hv, if_true]; rfl, ?_⟩
        intro n ρ o k m he hr ha
        simp only [resume, holds, hit, Bool.true_or, if_true] at he
        simp only [seq_of_labeled_statement]
        exact start n ρ o k m he hr ha
    · have hb' := h.resolve_left hit
      obtain ⟨sl, hsl, next⟩ := hb.case z hb'
      refine ⟨sl, ?_, ?_⟩
      · cases l with
        | Slabel x => cases hl
        | Sdefault => simpa only [caseKey, select_switch_case] using hsl
        | Scase e v =>
          have hv : ¬ caseValue wide v = z := by simpa [Target.hits] using hit
          simpa only [caseKey, select_switch_case, hv, if_false] using hsl
      · intro n ρ o k m he hr ha
        simp only [resume, holds, hit, none (.case wide z) rfl, Bool.or_self, Bool.false_eq_true,
          if_false] at he
        exact next n ρ o k m he hr ha
  · intro z h
    simp only [holds, Bool.or_eq_false_iff] at h
    simp only [trC]
    have hsl := hb.no_case z h.2
    cases l with
    | Slabel x => cases hl
    | Sdefault => simpa only [caseKey, select_switch_case] using hsl
    | Scase e v =>
      have hv : ¬ caseValue wide v = z := by simpa [Target.hits] using h.1.1
      simpa only [caseKey, select_switch_case, hv, if_false] using hsl
  · intro n ρ o k m he hr ha
    simp only [trC]
    cases l with
    | Slabel x => cases hl
    | Sdefault =>
      simp only [resume, holds, Target.hits, Bool.true_or, if_true] at he
      simp only [caseKey, select_switch_default, seq_of_labeled_statement]
      exact start n ρ o k m he hr ha
    | Scase e v =>
      simp only [resume, holds, Target.hits, none .default rfl, Bool.or_self, Bool.false_eq_true,
        if_false] at he
      simp only [caseKey, select_switch_default]
      exact hb.default n ρ o k m he hr ha
  · intro h
    simp only [holds, Bool.or_eq_false_iff] at h
    simp only [trC]
    cases l with
    | Slabel x => cases hl
    | Sdefault => cases h.1.1
    | Scase e v => simpa only [caseKey, select_switch_default] using hb.no_default h.2
  · intro x k h
    simp only [holds, nohit, Bool.false_or, Bool.or_eq_true] at h
    simp only [trC, find_label_ls]
    by_cases hx : holds (.label x) s
    · obtain ⟨u, k', hf, hk, next⟩ := hs.jumps.found x
        (.Kseq (seq_of_labeled_statement (trC A.F wide b)) k) hx
      refine ⟨u, k', by simp only [hf], hk, ?_⟩
      intro n ρ o m he hr ha
      simp only [resume, holds, hx, nohit, Bool.or_true, Bool.false_eq_true, if_true, if_false,
        bind, Option.bind_eq_some_iff] at he
      obtain ⟨o', ho', he⟩ := he
      exact next n ρ o' m ho' hr (after_seq he (fun ρ m h hr => hb.enter n ρ o k m h hr ha) ha)
    · obtain ⟨u, k', hf, hk, next⟩ := hb.found x k (h.resolve_left hx)
      refine ⟨u, k', by simp only [hs.jumps.missing x _ (by simpa using hx), hf], hk, ?_⟩
      intro n ρ o m he hr ha
      simp only [resume, holds, hx, nohit, Bool.or_self, Bool.false_eq_true, if_false] at he
      exact next n ρ o m he hr ha
  · intro x k h
    simp only [holds, Bool.or_eq_false_iff] at h
    simp only [trC, find_label_ls, hs.jumps.missing x _ h.1.2, hb.missing x k h.2]

/-- The last arm. -/
theorem Arms.last {l : C.slabel} (hl : isCase l) (hn : normal s) (hs : Sound A s)
    (loc : C.location) : Arms A wide (.mk (.Slabeled l s) loc) := by
  have h := Arms.cons (wide := wide) hl hn hs (Arms.skip loc) loc loc
  have hrun : ∀ n ρ, run A.φ A.R n ρ
      (.mk (.Sseq (.mk (.Slabeled l s) loc) (.mk .Sskip loc)) loc) =
        run A.φ A.R n ρ (.mk (.Slabeled l s) loc) := by
    intro n ρ
    simp only [run]
    cases run A.φ A.R n ρ s with
    | none => rfl
    | some o => exact andThen_normal o
  have hholds : ∀ t, holds t (.mk (.Sseq (.mk (.Slabeled l s) loc) (.mk .Sskip loc)) loc) =
      holds t (.mk (.Slabeled l s) loc) := by
    intro t; simp only [holds, Bool.or_false]
  have hresume : ∀ n ρ t o, resume A.φ A.R n t ρ (.mk (.Slabeled l s) loc) = some o →
      resume A.φ A.R n t ρ (.mk (.Sseq (.mk (.Slabeled l s) loc) (.mk .Sskip loc)) loc) = some o := by
    intro n ρ t o ho
    have hh := resume_holds ho
    rw [resume, if_pos hh, ho]
    simp only [run]
    exact andThen_normal o
  have hc : trC A.F wide (.mk (.Sseq (.mk (.Slabeled l s) loc) (.mk .Sskip loc)) loc) =
      trC A.F wide (.mk (.Slabeled l s) loc) := by simp only [trC]
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h
  rw [hc] at h₄ h₅
  simp only [hc, hholds] at h₁ h₂ h₃ h₅ h₆ h₇
  refine ⟨?_, ?_, h₃, ?_, h₅, ?_, h₇⟩
  · intro n ρ o k m he; exact h₁ n ρ o k m ((hrun n ρ).trans he)
  · intro z hz
    obtain ⟨sl, hsl, next⟩ := h₂ z hz
    exact ⟨sl, hsl, fun n ρ o k m he => next n ρ o k m (hresume n ρ _ o he)⟩
  · intro n ρ o k m he; exact h₄ n ρ o k m (hresume n ρ _ o he)
  · intro x k hx
    obtain ⟨u, k', hf, hk, next⟩ := h₆ x k hx
    exact ⟨u, k', hf, hk, fun n ρ o m he => next n ρ o m (hresume n ρ _ o he)⟩

theorem switch_after (ha : After A k (switched o)) : After A (.Kswitch2 k) o := by
  cases o with
  | normal ρ =>
    intro m hr
    exact Exits.of_statement (.step_skip_break_switch _ _ _ _ _ (.inl rfl)) (by only) (ha m hr)
  | broken ρ =>
    intro m hr
    exact Exits.of_statement (.step_skip_break_switch _ _ _ _ _ (.inr rfl)) (by only) (ha m hr)
  | continued ρ =>
    intro m hr
    exact Exits.of_statement (.step_continue_switch ..) (by only) (ha m hr)
  | returned v => exact ha.returned rfl
  | jumped l ρ => exact ha.jumped rfl

theorem switch_exits (ok : A.Ok) (hc : expOk A.Γ A.ids a) (hb : Arms A (wideType a.etyp) b)
    (loc : C.location) : RunOk A (.mk (.Sswitch a b) loc) := by
  intro n ρ o k m he hr ha
  simp only [run, bind, Option.bind_eq_some_iff] at he
  obtain ⟨⟨v, ρ'⟩, hv, ⟨w, z⟩, hz, he⟩ := he
  simp only [selector, bind, Option.bind_eq_some_iff, pure, Option.some.injEq,
    Prod.mk.injEq] at hz
  obtain ⟨u, hu, z', hz, hw, rfl⟩ := hz
  have hw' : w = wideType a.etyp := by rw [wideType, cty_of hu]; exact hw.symm
  subst hw'
  simp only [trS]
  refine Exits.of_statement (.step_switch ..) (by only) ?_
  refine exp_exits ok hc hr hv fun m' ht hr' => ?_
  have hsel : sem_switch_arg v (cty a.etyp) = some z' := by rw [cty_of hu]; exact hz
  refine Exits.value (.step_expr_switch _ _ _ _ _ _ _ _ hsel) (by only) ?_
  unfold select_switch
  unfold select at he
  by_cases hc : holds (.case (wideType a.etyp) z') b
  · obtain ⟨sl, hsl, next⟩ := hb.case z' hc
    simp only [hc, if_true, Option.map_eq_map, Option.map_eq_some_iff] at he
    obtain ⟨o', ho', rfl⟩ := he
    rw [hsl]
    exact next n ρ' o' _ m' ho' hr' (switch_after ha)
  · rw [hb.no_case z' (by simpa using hc)]
    by_cases hd : holds .default b
    · simp only [hc, hd, if_true, Bool.false_eq_true, if_false, Option.map_eq_map,
        Option.map_eq_some_iff] at he
      obtain ⟨o', ho', rfl⟩ := he
      exact hb.default n ρ' o' _ m' ho' hr' (switch_after ha)
    · simp only [hc, hd, Bool.false_eq_true, if_false] at he
      cases he
      simp only [hb.no_default (by simpa using hd), seq_of_labeled_statement]
      exact switch_after (o := .normal ρ') ha m' hr'

/-! ## Entering a statement at a label -/

/-- The simplest statements have no label. -/
theorem Jumps.nowhere (hs : ∀ l, holds (.label l) s = false)
    (hf : ∀ l k, find_label l (trS A.F s) k = none) : Jumps A s :=
  ⟨fun l k h => (by rw [hs l] at h; cases h), fun l k _ => hf (A.F l) k⟩

theorem seq_jumps (hs : Sound A s) (ht : Sound A t) (loc : C.location) :
    Jumps A (.mk (.Sseq s t) loc) := by
  constructor
  · intro l k h
    simp only [holds, Bool.or_eq_true] at h
    simp only [trS, find_label]
    by_cases hx : holds (.label l) s
    · obtain ⟨u, k', hf, hk, next⟩ := hs.jumps.found l (.Kseq (trS A.F t) k) hx
      refine ⟨u, k', by simp only [hf], hk, ?_⟩
      intro n ρ o m he hr ha
      simp only [resume, hx, if_true, bind, Option.bind_eq_some_iff] at he
      obtain ⟨o', ho', he⟩ := he
      exact next n ρ o' m ho' hr (after_seq he (fun ρ m h hr => ht.run n ρ o k m h hr ha) ha)
    · obtain ⟨u, k', hf, hk, next⟩ := ht.jumps.found l k (h.resolve_left hx)
      refine ⟨u, k', by simp only [hs.jumps.missing l _ (by simpa using hx), hf], hk, ?_⟩
      intro n ρ o m he hr ha
      simp only [resume, hx, Bool.false_eq_true, if_false] at he
      exact next n ρ o m he hr ha
  · intro l k h
    simp only [holds, Bool.or_eq_false_iff] at h
    simp only [trS, find_label, hs.jumps.missing l _ h.1, ht.jumps.missing l k h.2]

theorem if_jumps (hs : Sound A s) (ht : Sound A t) (loc : C.location) :
    Jumps A (.mk (.Sif a s t) loc) := by
  constructor
  · intro l k h
    simp only [holds, Bool.or_eq_true] at h
    simp only [trS, find_label]
    by_cases hx : holds (.label l) s
    · obtain ⟨u, k', hf, hk, next⟩ := hs.jumps.found l k hx
      refine ⟨u, k', by simp only [hf], hk, ?_⟩
      intro n ρ o m he hr ha
      simp only [resume, hx, if_true] at he
      exact next n ρ o m he hr ha
    · obtain ⟨u, k', hf, hk, next⟩ := ht.jumps.found l k (h.resolve_left hx)
      refine ⟨u, k', by simp only [hs.jumps.missing l _ (by simpa using hx), hf], hk, ?_⟩
      intro n ρ o m he hr ha
      simp only [resume, hx, Bool.false_eq_true, if_false] at he
      exact next n ρ o m he hr ha
  · intro l k h
    simp only [holds, Bool.or_eq_false_iff] at h
    simp only [trS, find_label, hs.jumps.missing l _ h.1, ht.jumps.missing l k h.2]

theorem while_jumps (ok : A.Ok) (hc : expOk A.Γ A.ids a) (hs : Sound A s) (loc : C.location) :
    Jumps A (.mk (.Swhile a s) loc) := by
  constructor
  · intro l k h
    simp only [holds] at h
    simp only [trS, find_label]
    obtain ⟨u, k', hf, hk, next⟩ :=
      hs.jumps.found l (.Kwhile2 (trE A.F a) (trS A.F s) k) h
    refine ⟨u, k', hf, hk, ?_⟩
    intro n ρ o m he hr ha
    simp only [resume, bind, Option.bind_eq_some_iff] at he
    obtain ⟨o', ho', he⟩ := he
    exact next n ρ o' m ho' hr (while_after he (while_loop ok hc hs.run ha n) ha)
  · intro l k h
    simp only [holds] at h
    simp only [trS, find_label, hs.jumps.missing l _ h]

theorem dowhile_jumps (ok : A.Ok) (hc : expOk A.Γ A.ids a) (hs : Sound A s) (loc : C.location) :
    Jumps A (.mk (.Sdowhile s a) loc) := by
  constructor
  · intro l k h
    simp only [holds] at h
    simp only [trS, find_label]
    obtain ⟨u, k', hf, hk, next⟩ :=
      hs.jumps.found l (.Kdowhile1 (trE A.F a) (trS A.F s) k) h
    refine ⟨u, k', hf, hk, ?_⟩
    intro n ρ o m he hr ha
    simp only [resume, bind, Option.bind_eq_some_iff] at he
    obtain ⟨o', ho', he⟩ := he
    exact next n ρ o' m ho' hr (do_after he (do_loop ok hc hs.run ha n) ha)
  · intro l k h
    simp only [holds] at h
    simp only [trS, find_label, hs.jumps.missing l _ h]

omit [ExternalCalls] in
theorem clause_missing (hi : clauseOk A.Γ A.ids i) (l : label) (k : cont) :
    find_label l (trS A.F i) k = none := by
  rcases clause_ok hi with ⟨_, rfl⟩ | ⟨_, _, rfl, _⟩ <;> simp only [trS, find_label]

theorem for_jumps (ok : A.Ok) (hi : clauseOk A.Γ A.ids i) (hc : expOk A.Γ A.ids a)
    (hj : clauseOk A.Γ A.ids j) (hs : Sound A s) (loc : C.location) :
    Jumps A (.mk (.Sfor i a j s) loc) := by
  constructor
  · intro l k h
    simp only [holds] at h
    simp only [trS, find_label, clause_missing hi]
    obtain ⟨u, k', hf, hk, next⟩ :=
      hs.jumps.found l (.Kfor3 (trE A.F a) (trS A.F j) (trS A.F s) k) h
    refine ⟨u, k', by simp only [hf], hk, ?_⟩
    intro n ρ o m he hr ha
    simp only [resume, bind, Option.bind_eq_some_iff] at he
    obtain ⟨o', ho', he⟩ := he
    exact next n ρ o' m ho' hr (for_after ok hj he (for_loop ok hc hj hs.run ha n) ha)
  · intro l k h
    simp only [holds] at h
    simp only [trS, find_label, clause_missing hi, clause_missing hj, hs.jumps.missing l _ h]

theorem switch_jumps (hb : Arms A (wideType a.etyp) b) (loc : C.location) :
    Jumps A (.mk (.Sswitch a b) loc) := by
  constructor
  · intro l k h
    simp only [holds, Target.deep, Bool.true_and] at h
    simp only [trS, find_label]
    obtain ⟨u, k', hf, hk, next⟩ := hb.found l (.Kswitch2 k) h
    refine ⟨u, k', hf, hk, ?_⟩
    intro n ρ o m he hr ha
    simp only [resume, Target.deep, if_true, Option.map_eq_map, Option.map_eq_some_iff] at he
    obtain ⟨o', ho', rfl⟩ := he
    exact next n ρ o' m ho' hr (switch_after ha)
  · intro l k h
    simp only [holds, Target.deep, Bool.true_and] at h
    simp only [trS, find_label, hb.missing l _ h]

theorem label_sound (ok : A.Ok) {l : String} (hs : Sound A s) (loc : C.location) :
    Sound A (.mk (.Slabeled (.Slabel l) s) loc) := by
  have hrun : RunOk A (.mk (.Slabeled (.Slabel l) s) loc) := by
    intro n ρ o k m he hr ha
    simp only [run] at he
    simp only [trS]
    exact Exits.of_statement (.step_label ..) (by only) (hs.run n ρ o k m he hr ha)
  refine ⟨hrun, ?_, ?_⟩
  · intro x k h
    simp only [holds, Bool.or_eq_true] at h
    simp only [trS, find_label]
    by_cases hx : x = l
    · subst hx
      refine ⟨_, _, by simp only [if_true]; rfl, rfl, ?_⟩
      intro n ρ o m he hr ha
      simp only [resume, Target.hits, beq_self_eq_true, if_true] at he
      exact hs.run n ρ o k m he hr ha
    · have hhit : Target.hits (.label x) (.Slabel l) = false := by simpa [Target.hits] using hx
      rw [hhit] at h
      obtain ⟨u, k', hf, hk, next⟩ := hs.jumps.found x k (h.resolve_left (by simp))
      refine ⟨u, k', by rw [if_neg fun h => hx (ok.injective h), hf], hk, ?_⟩
      intro n ρ o m he hr ha
      simp only [resume, hhit, Bool.false_eq_true, if_false] at he
      exact next n ρ o m he hr ha
  · intro x k h
    simp only [holds, Bool.or_eq_false_iff] at h
    have hx : x ≠ l := by simpa [Target.hits] using h.1
    simp only [trS, find_label]
    rw [if_neg fun h => hx (ok.injective h), hs.jumps.missing x k h.2]

/-! ## Statements -/

mutual
/-- Every statement does what the typed evaluator says, from its start and
    from each of its labels. -/
theorem sound (ok : A.Ok) {ls : List String} : ∀ s, stmtOk A.Γ ls A.ids s → normal s → Sound A s
  | .mk .Sskip l, _, _ => ⟨fun n ρ o k m he hr ha => by
      simp only [run] at he; cases he; simp only [trS]; exact ha m hr,
      .nowhere (by simp [holds]) (by intro l k; simp only [trS, find_label])⟩
  | .mk .Sbreak l, _, _ => ⟨fun n ρ o k m he hr ha => by
      simp only [run] at he; cases he; simp only [trS]; exact ha m hr,
      .nowhere (by simp [holds]) (by intro l k; simp only [trS, find_label])⟩
  | .mk .Scontinue l, _, _ => ⟨fun n ρ o k m he hr ha => by
      simp only [run] at he; cases he; simp only [trS]; exact ha m hr,
      .nowhere (by simp [holds]) (by intro l k; simp only [trS, find_label])⟩
  | .mk (.Sgoto x) l, _, _ => ⟨fun n ρ o k m he hr ha => by
      simp only [run] at he; cases he; simp only [trS]; exact ha m k rfl hr,
      .nowhere (by simp [holds]) (by intro l k; simp only [trS, find_label])⟩
  | .mk (.Sdo e) l, h, _ => ⟨fun n ρ o k m he hr ha => by
      simp only [run, bind, Option.bind_eq_some_iff] at he
      obtain ⟨⟨v, ρ'⟩, hv, he⟩ := he
      cases he
      simp only [trS]
      exact do_exits ok (by simpa only [stmtOk] using h) hr hv ha,
      .nowhere (by simp [holds]) (by intro l k; simp only [trS, find_label])⟩
  | .mk (.Sreturn (some e)) l, h, _ => ⟨fun n ρ o k m he hr ha => by
      simp only [run, bind, Option.bind_eq_some_iff] at he
      obtain ⟨⟨v, ρ'⟩, hv, w, hw, he⟩ := he
      cases he
      simp only [trS]
      exact return_exits ok (by simpa only [stmtOk] using h) hr hv hw ha,
      .nowhere (by simp [holds]) (by intro l k; simp only [trS, find_label])⟩
  | .mk (.Slabeled (.Slabel l) s) loc, h, hn => by
      simp only [stmtOk] at h
      simp only [normal, Bool.and_eq_true] at hn
      exact label_sound ok (sound ok s h hn.2) loc
  | .mk (.Slabeled (.Scase _ _) s) loc, _, hn | .mk (.Slabeled .Sdefault s) loc, _, hn => by
      simp [normal, isCase] at hn
  | .mk (.Sseq s t) loc, h, hn => by
      simp only [stmtOk, Bool.and_eq_true] at h
      simp only [normal, Bool.and_eq_true] at hn
      have hs := sound ok s h.1 hn.1
      have ht := sound ok t h.2 hn.2
      exact ⟨seq_exits hs.run ht.run loc, seq_jumps hs ht loc⟩
  | .mk (.Sif e s t) loc, h, hn => by
      simp only [stmtOk, Bool.and_eq_true] at h
      simp only [normal, Bool.and_eq_true] at hn
      have hs := sound ok s h.1.2 hn.1
      have ht := sound ok t h.2 hn.2
      exact ⟨if_exits ok h.1.1 hs.run ht.run loc, if_jumps hs ht loc⟩
  | .mk (.Swhile e s) loc, h, hn => by
      simp only [stmtOk, Bool.and_eq_true] at h
      simp only [normal] at hn
      have hs := sound ok s h.2 hn
      exact ⟨while_exits ok h.1 hs.run loc, while_jumps ok h.1 hs loc⟩
  | .mk (.Sdowhile s e) loc, h, hn => by
      simp only [stmtOk, Bool.and_eq_true] at h
      simp only [normal] at hn
      have hs := sound ok s h.2 hn
      exact ⟨dowhile_exits ok h.1 hs.run loc, dowhile_jumps ok h.1 hs loc⟩
  | .mk (.Sfor i e j s) loc, h, hn => by
      simp only [stmtOk, Bool.and_eq_true] at h
      simp only [normal] at hn
      have hs := sound ok s h.2 hn
      exact ⟨for_exits ok h.1.1.1 h.1.1.2 h.1.2 hs.run loc, for_jumps ok h.1.1.1 h.1.1.2 h.1.2 hs loc⟩
  | .mk (.Sswitch e b) loc, h, hn => by
      simp only [stmtOk, Bool.and_eq_true] at h
      simp only [normal] at hn
      have hb := arms ok b h.2 hn (wideType e.etyp)
      exact ⟨switch_exits ok h.1 hb loc, switch_jumps hb loc⟩
  | .mk (.Sreturn none) _, h, _ | .mk (.Sblock _) _, h, _ | .mk (.Sdecl _) _, h, _
  | .mk (.Sasm ..) _, h, _ => by simp_all [stmtOk, normal]

theorem arms (ok : A.Ok) {ls : List String} : ∀ b, stmtOk A.Γ ls A.ids b → normalCases b →
    ∀ wide, Arms A wide b
  | .mk .Sskip loc, _, _, _ => .skip loc
  | .mk (.Slabeled l s) loc, h, hn, _ => by
      simp only [stmtOk] at h
      simp only [normalCases, Bool.and_eq_true] at hn
      exact .last hn.1 hn.2 (sound ok s h hn.2) loc
  | .mk (.Sseq (.mk (.Slabeled l s) loc) rest) loc', h, hn, wide => by
      simp only [stmtOk, Bool.and_eq_true] at h
      simp only [normalCases, Bool.and_eq_true] at hn
      exact .cons hn.1.1 hn.1.2 (sound ok s h.1 hn.1.2) (arms ok rest h.2 hn.2 wide) loc loc'
end

end LCC.Cfrontend.C2CProof.Scalars
