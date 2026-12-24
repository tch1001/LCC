/-
  Jumps over objects: the arms of a switch, goto into any statement, and
  the statement theorem. Csem finds a label by descending from the body of
  the function and rebuilds the continuation on the way. The typed
  evaluator descends in the same way and resumes at the label, so both agree
  at each level.
-/
import LCC.Cfrontend.C2CObjectStmt
import LCC.Cparser.ObjectFlat

namespace LCC.Cfrontend.C2CProof.Objects
open Cparser Csem Ctypes Csyntax Cop
open Cparser.CSemantics.Objects hiding Local World Room join After
open Cparser.CSemantics.Scalars (Target holds select caseValue)
open Scalars (caseKey)

/-- The inversion of a translation in the option monad. -/
macro "inv " h:ident : tactic =>
  `(tactic| simp only [trS, trC, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, reduceCtorEq] at $h:ident)

/-- Without the labels of an inner switch, a converted statement has no case. -/
theorem no_case {K : Scope} {t : Target} (ht : t.deep = false) :
    ∀ s s', trS K s = some s' → holds t s = false
  | .mk .Sskip _, _, _ | .mk (.Sdo _) _, _, _ | .mk .Sbreak _, _, _ | .mk .Scontinue _, _, _
  | .mk (.Sgoto _) _, _, _ | .mk (.Sreturn _) _, _, _ | .mk (.Sasm ..) _, _, _
  | .mk (.Sdecl _) _, _, _ => by simp only [holds]
  | .mk (.Sblock _) _, _, h => by simp [trS] at h
  | .mk (.Sseq a b) _, _, h => by
      inv h
      obtain ⟨a', ha, b', hb, _⟩ := h
      simp only [holds, no_case ht a a' ha, no_case ht b b' hb, Bool.or_self]
  | .mk (.Sif _ a b) _, _, h => by
      inv h
      obtain ⟨_, _, a', ha, b', hb, _⟩ := h
      simp only [holds, no_case ht a a' ha, no_case ht b b' hb, Bool.or_self]
  | .mk (.Swhile _ b) _, _, h | .mk (.Sdowhile b _) _, _, h => by
      inv h
      obtain ⟨_, _, b', hb, _⟩ := h
      simp only [holds, no_case ht b b' hb]
  | .mk (.Sfor _ _ _ b) _, _, h => by
      inv h
      obtain ⟨_, _, _, _, _, _, b', hb, _⟩ := h
      simp only [holds, no_case ht b b' hb]
  | .mk (.Sswitch _ b) _, _, _ => by simp only [holds, ht, Bool.false_and]
  | .mk (.Slabeled (.Slabel l) s) _, _, h => by
      inv h
      obtain ⟨_, _, s', hs, _⟩ := h
      simp only [holds, no_case ht s s' hs, Bool.or_false]
      cases t <;> simp_all [Target.hits, Target.deep]
  | .mk (.Slabeled (.Scase ..) _) _, _, h | .mk (.Slabeled .Sdefault _) _, _, h => by simp [trS] at h

variable [ExternalCalls] {A : Act} {a : C.exp} {x : Side} {v : Val} {k : cont} {u : World}
  {m m₁ : Mem} {X Y Z : Log} {O : Trace} {s t i j b : C.stmt} {s' t' i' j' : statement} {n : Nat} {o o' : Flow}
  {wide : Bool} {sl bl : labeled_statements}

/-- What a statement does when it is entered at one of its labels. -/
structure Jumps (A : Act) (s : C.stmt) (t : statement) : Prop where
  found : ∀ l i k, A.K.label l = some i → holds (.label l) s → ∃ q k',
    find_label i t k = some (q, k') ∧ call_cont k' = call_cont k ∧
    ∀ n, Leads A k (resume A.Γ A.R n (.label l) · s) fun m => .State A.f q k' A.e m
  missing : ∀ l i k, A.K.label l = some i → holds (.label l) s = false → find_label i t k = none

structure Sound (A : Act) (s : C.stmt) (t : statement) : Prop where
  run : RunOk A s t
  jumps : Jumps A s t

/-- The arms of a switch. -/
structure Arms (A : Act) (wide : Bool) (b : C.stmt) (bl : labeled_statements) : Prop where
  enter : ∀ n k, Leads A k (run A.Γ A.R n · b) fun m =>
    .State A.f (seq_of_labeled_statement bl) k A.e m
  case : ∀ z, holds (.case wide z) b → ∃ sl, select_switch_case z bl = some sl ∧
    ∀ n k, Leads A k (resume A.Γ A.R n (.case wide z) · b) fun m =>
      .State A.f (seq_of_labeled_statement sl) k A.e m
  no_case : ∀ z, holds (.case wide z) b = false → select_switch_case z bl = none
  default : ∀ n k, Leads A k (resume A.Γ A.R n .default · b) fun m =>
    .State A.f (seq_of_labeled_statement (select_switch_default bl)) k A.e m
  no_default : holds .default b = false → select_switch_default bl = .LSnil
  found : ∀ l i k, A.K.label l = some i → holds (.label l) b → ∃ q k',
    find_label_ls i bl k = some (q, k') ∧ call_cont k' = call_cont k ∧
    ∀ n, Leads A k (resume A.Γ A.R n (.label l) · b) fun m => .State A.f q k' A.e m
  missing : ∀ l i k, A.K.label l = some i → holds (.label l) b = false → find_label_ls i bl k = none

theorem Arms.skip (loc : C.location) : Arms A wide (.mk .Sskip loc) .LSnil where
  enter := by
    intro n k u o m X O hu he ha
    simp only [run] at he
    cases he
    exact ha.quiet u hu rfl
  case := by intro z h; simp [holds] at h
  no_case := by intro z _; simp only [select_switch_case]
  default := by intro n k u o m X O hu he; simp [resume] at he
  no_default := by intro _; simp only [select_switch_default]
  found := by intro l i k _ h; simp [holds] at h
  missing := by intro l i k _ _; simp only [find_label_ls]

omit [ExternalCalls] in
theorem armKey_inv {l : C.slabel} {q : Option Int} (h : armKey wide l = some q) :
    (l = .Sdefault ∧ q = none) ∨ ∃ e z, l = .Scase e z ∧ q = some (caseValue wide z) := by
  cases l with
  | Slabel => cases h
  | Sdefault => cases h; exact .inl ⟨rfl, rfl⟩
  | Scase e z => cases h; exact .inr ⟨e, z, rfl, rfl⟩

/-- One arm in front of other arms. -/
theorem Arms.cons {l : C.slabel} {q : Option Int} (hl : armKey wide l = some q)
    (hc : ∀ t : Target, t.deep = false → holds t s = false) (hs : Sound A s s')
    (hb : Arms A wide b bl) (loc loc' : C.location) :
    Arms A wide (.mk (.Sseq (.mk (.Slabeled l s) loc) b) loc') (.LScons q s' bl) := by
  have start : ∀ n k, Leads A k (fun m => (run A.Γ A.R n m s).bind fun o' =>
      andThen o' fun m => run A.Γ A.R n m b)
      fun m => .State A.f (.Ssequence s' (seq_of_labeled_statement bl)) k A.e m := by
    intro n k u o m X O hu he ha
    replace he := Option.bind_eq_some_iff.mp he
    obtain ⟨⟨o', m₁, Y⟩, ho', he⟩ := he
    exact Runs.of_statement (.step_seq ..) (by only)
      (hs.run n _ u o' m₁ Y O hu ho' (after_seq he (hb.enter n k) ha))
  have nohit (x : String) : Target.hits (.label x) l = false := by
    rcases armKey_inv hl with ⟨rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> rfl
  constructor
  · intro n k u o m X O hu he ha
    simp only [run] at he
    exact start n k u o m X O hu he ha
  · intro z h
    simp only [holds, hc (.case wide z) rfl, Bool.or_false, Bool.or_eq_true] at h
    by_cases hit : Target.hits (.case wide z) l
    · rcases armKey_inv hl with ⟨rfl, _⟩ | ⟨e, y, rfl, rfl⟩
      · cases hit
      · have hv : caseValue wide y = z := by simpa [Target.hits] using hit
        refine ⟨_, by simp only [select_switch_case, hv, if_true]; rfl, ?_⟩
        intro n k u o m X O hu he ha
        simp only [resume, holds, hit, Bool.true_or, if_true] at he
        exact start n k u o m X O hu he ha
    · have hb' := h.resolve_left hit
      obtain ⟨sl, hsl, next⟩ := hb.case z hb'
      refine ⟨sl, ?_, ?_⟩
      · rcases armKey_inv hl with ⟨rfl, rfl⟩ | ⟨e, y, rfl, rfl⟩
        · simpa only [select_switch_case] using hsl
        · have hv : ¬ caseValue wide y = z := by simpa [Target.hits] using hit
          simpa only [select_switch_case, hv, if_false] using hsl
      · intro n k u o m X O hu he ha
        simp only [resume, holds, hit, hc (.case wide z) rfl, Bool.or_self, Bool.false_eq_true,
          if_false] at he
        exact next n k u o m X O hu he ha
  · intro z h
    simp only [holds, Bool.or_eq_false_iff] at h
    have hsl := hb.no_case z h.2
    rcases armKey_inv hl with ⟨rfl, rfl⟩ | ⟨e, y, rfl, rfl⟩
    · simpa only [select_switch_case] using hsl
    · have hv : ¬ caseValue wide y = z := by simpa [Target.hits] using h.1.1
      simpa only [select_switch_case, hv, if_false] using hsl
  · intro n k u o m X O hu he ha
    rcases armKey_inv hl with ⟨rfl, rfl⟩ | ⟨e, y, rfl, rfl⟩
    · simp only [resume, holds, Target.hits, Bool.true_or, if_true] at he
      simp only [select_switch_default, seq_of_labeled_statement]
      exact start n k u o m X O hu he ha
    · simp only [resume, holds, Target.hits, hc .default rfl, Bool.or_self, Bool.false_eq_true,
        if_false] at he
      simp only [select_switch_default]
      exact hb.default n k u o m X O hu he ha
  · intro h
    simp only [holds, Bool.or_eq_false_iff] at h
    rcases armKey_inv hl with ⟨rfl, rfl⟩ | ⟨e, y, rfl, rfl⟩
    · cases h.1.1
    · simpa only [select_switch_default] using hb.no_default h.2
  · intro y i k hi h
    simp only [holds, nohit, Bool.false_or, Bool.or_eq_true] at h
    simp only [find_label_ls]
    by_cases hx : holds (.label y) s
    · obtain ⟨q', k', hf, hk, next⟩ := hs.jumps.found y i (.Kseq (seq_of_labeled_statement bl) k) hi hx
      refine ⟨q', k', by simp only [hf], hk, ?_⟩
      intro n u o m X O hu he ha
      simp only [resume, holds, hx, nohit, Bool.or_true, Bool.false_eq_true, if_true, if_false] at he
      replace he := Option.bind_eq_some_iff.mp he
      obtain ⟨⟨o', m₁, Y⟩, ho', he⟩ := he
      exact next n u o' m₁ Y O hu ho' (after_seq he (hb.enter n k) ha)
    · obtain ⟨q', k', hf, hk, next⟩ := hb.found y i k hi (h.resolve_left hx)
      refine ⟨q', k', by simp only [hs.jumps.missing y i _ hi (by simpa using hx), hf], hk, ?_⟩
      intro n u o m X O hu he ha
      simp only [resume, holds, hx, nohit, Bool.or_self, Bool.false_eq_true, if_false] at he
      exact next n u o m X O hu he ha
  · intro y i k hi h
    simp only [holds, Bool.or_eq_false_iff] at h
    simp only [find_label_ls, hs.jumps.missing y i _ hi h.1.2, hb.missing y i k hi h.2]

omit [ExternalCalls] in
theorem andThen_skip {n : Nat} {R : Ctypes.type} {Γ : Ctx} (r : Out Flow) (loc : C.location) :
    andThen r (fun m => run Γ R n m (.mk .Sskip loc)) = some r := by
  rcases r with ⟨o, m, X⟩
  cases o <;> simp [andThen, run, Cparser.CSemantics.Objects.after]

/-- The last arm. -/
theorem Arms.last {l : C.slabel} {q : Option Int} (hl : armKey wide l = some q)
    (hc : ∀ t : Target, t.deep = false → holds t s = false) (hs : Sound A s s')
    (loc : C.location) : Arms A wide (.mk (.Slabeled l s) loc) (.LScons q s' .LSnil) := by
  have h := Arms.cons (wide := wide) hl hc hs (Arms.skip loc) loc loc
  have hrun : ∀ {n m o m₁ X}, run A.Γ A.R n m (.mk (.Slabeled l s) loc) = some (o, m₁, X) →
      run A.Γ A.R n m (.mk (.Sseq (.mk (.Slabeled l s) loc) (.mk .Sskip loc)) loc) = some (o, m₁, X) := by
    intro n m o m₁ X h
    rw [run, h]
    exact andThen_skip (n := n) (R := A.R) (Γ := A.Γ) (o, m₁, X) loc
  have hholds : ∀ t, holds t (.mk (.Sseq (.mk (.Slabeled l s) loc) (.mk .Sskip loc)) loc) =
      holds t (.mk (.Slabeled l s) loc) := by
    intro t; simp only [holds, Bool.or_false]
  have hresume : ∀ {n t m o m₁ X}, holds t (.mk (.Slabeled l s) loc) →
      resume A.Γ A.R n t m (.mk (.Slabeled l s) loc) = some (o, m₁, X) →
      resume A.Γ A.R n t m (.mk (.Sseq (.mk (.Slabeled l s) loc) (.mk .Sskip loc)) loc) =
        some (o, m₁, X) := by
    intro n t m o m₁ X hh h
    rw [resume, if_pos hh, h]
    exact andThen_skip (n := n) (R := A.R) (Γ := A.Γ) (o, m₁, X) loc
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h
  simp only [hholds] at h₂ h₃ h₅ h₆ h₇
  refine ⟨?_, ?_, h₃, ?_, h₅, ?_, h₇⟩
  · intro n k u o m X O hu he ha
    exact h₁ n k u o m X O hu (hrun he) ha
  · intro z hz
    obtain ⟨sl, hsl, next⟩ := h₂ z hz
    refine ⟨sl, hsl, fun n k u o m X O hu he ha => ?_⟩
    exact next n k u o m X O hu (hresume hz he) ha
  · intro n k u o m X O hu he ha
    exact h₄ n k u o m X O hu (hresume (resume_has he) he) ha
  · intro y i k hi hy
    obtain ⟨q', k', hf, hk, next⟩ := h₆ y i k hi hy
    refine ⟨q', k', hf, hk, fun n u o m X O hu he ha => ?_⟩
    exact next n u o m X O hu (hresume hy he) ha

theorem switch_after (ha : Ending A k (switched (o, m, X)).1 m O) :
    Ending A (.Kswitch2 k) o m O := by
  cases o with
  | normal =>
    intro u hu hl
    exact Runs.of_statement (.step_skip_break_switch _ _ _ _ _ (.inl rfl)) (by only) (ha u hu hl)
  | broken =>
    intro u hu hl
    exact Runs.of_statement (.step_skip_break_switch _ _ _ _ _ (.inr rfl)) (by only) (ha u hu hl)
  | continued =>
    intro u hu hl
    exact Runs.of_statement (.step_continue_switch ..) (by only) (ha u hu hl)
  | returned v => exact ha.returned rfl
  | jumped l => exact ha.jumped rfl

omit [ExternalCalls] in
theorem switched_inv {r : Option (Out Flow)} (h : (switched <$> r) = some (o, m, X)) :
    ∃ o', r = some (o', m, X) ∧ (switched (o', m, X)).1 = o := by
  obtain ⟨⟨o', m', Y⟩, hr, h⟩ := Option.map_eq_some_iff.mp h
  cases o' <;> cases h <;> exact ⟨_, hr, rfl⟩

theorem switch_exits (ok : A.Ok) (hx : full A.K a = some x) (hb : Arms A (wideType (typeof x.value)) b bl)
    (loc : C.location) : RunOk A (.mk (.Sswitch a b) loc) (.Sswitch x.value bl) := by
  intro n k u o m X O hu he ha
  simp only [run] at he
  replace he := Option.bind_eq_some_iff.mp he
  obtain ⟨⟨v, m₁, Y⟩, hv, he⟩ := he
  replace he := Option.bind_eq_some_iff.mp he
  obtain ⟨s, hs, he⟩ := he
  replace he := Option.bind_eq_some_iff.mp he
  obtain ⟨⟨w, z⟩, hz, he⟩ := he
  obtain ⟨z', hz, hw⟩ := Option.bind_eq_some_iff.mp hz
  cases hw
  obtain ⟨t, ht, hv, ho⟩ := value_plain ok.ranged hv hs
  rw [← ok.names] at hv ht
  rw [← ho.switch] at he
  have hsw : sem_switch_arg v t = some z := by
    unfold sem_switch_arg at hz ⊢; rw [ho.switch]; exact hz
  have htx := tr_ctype ok hx ht
  rw [show wideType (typeof x.value) = wideType t by rw [← htx, wideType, wideType, calm_switch]] at hb
  refine Runs.of_statement (.step_switch ..) (by only) ?_
  refine value_exits ok hx hu hv fun y v' hy hl hv' => ?_
  subst hl
  have hsel : sem_switch_arg v' (typeof x.value) = some z := by
    rw [← calm_switch_arg, htx]
    have : ∀ {n}, sem_switch_arg v t = some n → sem_switch_arg v' t = some n := by
      intro n h
      unfold sem_switch_arg at h ⊢
      cases hv' <;> first | exact h | (split at h <;> simp_all)
    exact this hsw
  refine Runs.value (.step_expr_switch _ _ _ _ _ _ _ _ hsel) (by only) ?_
  unfold select_switch
  replace he : (match select (wideType t) z b with
      | none => some (Flow.normal, y.left, Y)
      | some q => Cparser.CSemantics.Objects.after Y (switched <$> resume A.Γ A.R n q y.left b)) =
    some (o, m, X) := he
  unfold select at he
  by_cases hc : holds (.case (wideType t) z) b
  · obtain ⟨sl, hsl, next⟩ := hb.case z hc
    simp only [hc, if_true] at he
    replace he := after_inv he
    obtain ⟨Z, he, rfl⟩ := he
    replace he := switched_inv he
    obtain ⟨o', ho', rfl⟩ := he
    rw [hsl]
    exact next n _ y o' m Z _ hy ho' (switch_after ha.split)
  · rw [hb.no_case z (by simpa using hc)]
    by_cases hd : holds .default b
    · simp only [hc, hd, if_true, Bool.false_eq_true, if_false] at he
      replace he := after_inv he
      obtain ⟨Z, he, rfl⟩ := he
      replace he := switched_inv he
      obtain ⟨o', ho', rfl⟩ := he
      exact hb.default n _ y o' m Z _ hy ho' (switch_after ha.split)
    · simp only [hc, hd, Bool.false_eq_true, if_false] at he
      cases he
      simp only [hb.no_default (by simpa using hd), seq_of_labeled_statement]
      exact switch_after (o := .normal) (X := X) ha y hy rfl

/-! ## Entering a statement at a label -/

omit [ExternalCalls] in
/-- The simplest statements have no label. -/
theorem Jumps.nowhere [ExternalCalls] (hs : ∀ l, holds (.label l) s = false)
    (hf : ∀ i k, find_label i s' k = none) : Jumps A s s' :=
  ⟨fun l _ k _ h => (by rw [hs l] at h; cases h), fun _ i k _ _ => hf i k⟩

theorem seq_jumps (hs : Sound A s s') (ht : Sound A t t') (loc : C.location) :
    Jumps A (.mk (.Sseq s t) loc) (.Ssequence s' t') := by
  constructor
  · intro l i k hi h
    simp only [holds, Bool.or_eq_true] at h
    simp only [find_label]
    by_cases hx : holds (.label l) s
    · obtain ⟨q, k', hf, hk, next⟩ := hs.jumps.found l i (.Kseq t' k) hi hx
      refine ⟨q, k', by simp only [hf], hk, ?_⟩
      intro n u o m X O hu he ha
      simp only [resume, hx, if_true] at he
      replace he := Option.bind_eq_some_iff.mp he
      obtain ⟨⟨o', m₁, Y⟩, ho', he⟩ := he
      exact next n u o' m₁ Y O hu ho' (after_seq he (ht.run n k) ha)
    · obtain ⟨q, k', hf, hk, next⟩ := ht.jumps.found l i k hi (h.resolve_left hx)
      refine ⟨q, k', by simp only [hs.jumps.missing l i _ hi (by simpa using hx), hf], hk, ?_⟩
      intro n u o m X O hu he ha
      simp only [resume, hx, Bool.false_eq_true, if_false] at he
      exact next n u o m X O hu he ha
  · intro l i k hi h
    simp only [holds, Bool.or_eq_false_iff] at h
    simp only [find_label, hs.jumps.missing l i _ hi h.1, ht.jumps.missing l i k hi h.2]

theorem if_jumps {q : expr} (hs : Sound A s s') (ht : Sound A t t') (loc : C.location) :
    Jumps A (.mk (.Sif a s t) loc) (.Sifthenelse q s' t') := by
  constructor
  · intro l i k hi h
    simp only [holds, Bool.or_eq_true] at h
    simp only [find_label]
    by_cases hx : holds (.label l) s
    · obtain ⟨q, k', hf, hk, next⟩ := hs.jumps.found l i k hi hx
      refine ⟨q, k', by simp only [hf], hk, ?_⟩
      intro n u o m X O hu he ha
      simp only [resume, hx, if_true] at he
      exact next n u o m X O hu he ha
    · obtain ⟨q, k', hf, hk, next⟩ := ht.jumps.found l i k hi (h.resolve_left hx)
      refine ⟨q, k', by simp only [hs.jumps.missing l i _ hi (by simpa using hx), hf], hk, ?_⟩
      intro n u o m X O hu he ha
      simp only [resume, hx, Bool.false_eq_true, if_false] at he
      exact next n u o m X O hu he ha
  · intro l i k hi h
    simp only [holds, Bool.or_eq_false_iff] at h
    simp only [find_label, hs.jumps.missing l i _ hi h.1, ht.jumps.missing l i k hi h.2]

theorem while_jumps (ok : A.Ok) (hx : full A.K a = some x) (hs : Sound A s s') (loc : C.location) :
    Jumps A (.mk (.Swhile a s) loc) (.Swhile x.value s') := by
  constructor
  · intro l i k hi h
    simp only [holds] at h
    simp only [find_label]
    obtain ⟨q, k', hf, hk, next⟩ := hs.jumps.found l i (.Kwhile2 x.value s' k) hi h
    refine ⟨q, k', hf, hk, ?_⟩
    intro n u o m X O hu he ha
    simp only [resume] at he
    replace he := Option.bind_eq_some_iff.mp he
    obtain ⟨⟨o', m₁, Y⟩, ho', he⟩ := he
    exact next n u o' m₁ Y O hu ho' (while_after he (while_loop ok hx hs.run n) ha)
  · intro l i k hi h
    simp only [holds] at h
    simp only [find_label, hs.jumps.missing l i _ hi h]

theorem dowhile_jumps (ok : A.Ok) (hx : full A.K a = some x) (hs : Sound A s s') (loc : C.location) :
    Jumps A (.mk (.Sdowhile s a) loc) (.Sdowhile x.value s') := by
  constructor
  · intro l i k hi h
    simp only [holds] at h
    simp only [find_label]
    obtain ⟨q, k', hf, hk, next⟩ := hs.jumps.found l i (.Kdowhile1 x.value s' k) hi h
    refine ⟨q, k', hf, hk, ?_⟩
    intro n u o m X O hu he ha
    simp only [resume] at he
    replace he := Option.bind_eq_some_iff.mp he
    obtain ⟨⟨o', m₁, Y⟩, ho', he⟩ := he
    exact next n u o' m₁ Y O hu ho' (do_after he (do_loop ok hx hs.run n) ha)
  · intro l i k hi h
    simp only [holds] at h
    simp only [find_label, hs.jumps.missing l i _ hi h]

omit [ExternalCalls] in
theorem clause_missing {K : Scope} (hi : trClause K i = some i') (l : label) (k : cont) :
    find_label l i' k = none := by
  unfold trClause at hi
  split at hi
  · cases hi; simp only [find_label]
  · obtain ⟨_, _, hi⟩ := Option.bind_eq_some_iff.mp hi; cases hi; simp only [find_label]
  · contradiction

theorem for_jumps (ok : A.Ok) (hi : trClause A.K i = some i') (hx : full A.K a = some x)
    (hj : trClause A.K j = some j') (hs : Sound A s s') (loc : C.location) :
    Jumps A (.mk (.Sfor i a j s) loc) (.Sfor i' x.value j' s') := by
  constructor
  · intro l y k hy h
    simp only [holds] at h
    simp only [find_label, clause_missing hi]
    obtain ⟨q, k', hf, hk, next⟩ := hs.jumps.found l y (.Kfor3 x.value j' s' k) hy h
    refine ⟨q, k', by simp only [hf], hk, ?_⟩
    intro n u o m X O hu he ha
    simp only [resume] at he
    replace he := Option.bind_eq_some_iff.mp he
    obtain ⟨⟨o', m₁, Y⟩, ho', he⟩ := he
    exact next n u o' m₁ Y O hu ho' (for_after ok hj he (for_loop ok hx hj hs.run n) ha)
  · intro l y k hy h
    simp only [holds] at h
    simp only [find_label, clause_missing hi, clause_missing hj, hs.jumps.missing l y _ hy h]

theorem switch_jumps {q : expr} (hb : Arms A wide b bl) (loc : C.location) :
    Jumps A (.mk (.Sswitch a b) loc) (.Sswitch q bl) := by
  constructor
  · intro l i k hi h
    simp only [holds, Target.deep, Bool.true_and] at h
    simp only [find_label]
    obtain ⟨q, k', hf, hk, next⟩ := hb.found l i (.Kswitch2 k) hi h
    refine ⟨q, k', hf, hk, ?_⟩
    intro n u o m X O hu he ha
    simp only [resume, Target.deep, if_true] at he
    replace he := switched_inv he
    obtain ⟨o', ho', rfl⟩ := he
    exact next n u o' m X O hu ho' (switch_after ha)
  · intro l i k hi h
    simp only [holds, Target.deep, Bool.true_and] at h
    simp only [find_label, hb.missing l i _ hi h]

theorem label_sound (ok : A.Ok) {l : String} {y : Ident} (hy : A.K.label l = some y)
    (hs : Sound A s s') (loc : C.location) :
    Sound A (.mk (.Slabeled (.Slabel l) s) loc) (.Slabel y s') := by
  have hrun : RunOk A (.mk (.Slabeled (.Slabel l) s) loc) (.Slabel y s') := by
    intro n k u o m X O hu he ha
    simp only [run] at he
    exact Runs.of_statement (.step_label ..) (by only) (hs.run n k u o m X O hu he ha)
  refine ⟨hrun, ?_, ?_⟩
  · intro x i k hi h
    simp only [holds, Bool.or_eq_true] at h
    simp only [find_label]
    by_cases hx : x = l
    · subst hx
      cases hi.symm.trans hy
      refine ⟨_, _, by simp only [if_true]; rfl, rfl, ?_⟩
      intro n u o m X O hu he ha
      simp only [resume, Target.hits, beq_self_eq_true, if_true] at he
      exact hs.run n k u o m X O hu he ha
    · have hhit : Target.hits (.label x) (.Slabel l) = false := by simpa [Target.hits] using hx
      rw [hhit] at h
      obtain ⟨q, k', hf, hk, next⟩ := hs.jumps.found x i k hi (h.resolve_left (by simp))
      refine ⟨q, k', ?_, hk, ?_⟩
      · rw [if_neg fun (h : i = y) => hx (ok.label (h ▸ hi) hy), hf]
      · intro n u o m X O hu he ha
        simp only [resume, hhit, Bool.false_eq_true, if_false] at he
        exact next n u o m X O hu he ha
  · intro x i k hi h
    simp only [holds, Bool.or_eq_false_iff] at h
    have hx : x ≠ l := by simpa [Target.hits] using h.1
    simp only [find_label]
    rw [if_neg fun (h : i = y) => hx (ok.label (h ▸ hi) hy), hs.jumps.missing x i k hi h.2]

/-! ## Statements -/

mutual
/-- Every converted statement does what the typed evaluator says, from its
    start and from each of its labels. -/
theorem sound (ok : A.Ok) : ∀ s s', trS A.K s = some s' → Sound A s s'
  | .mk .Sskip _, _, h => by
      inv h; subst h
      exact ⟨fun n k u o m X O hu he ha => by
        simp only [run] at he; cases he; exact ha.quiet u hu rfl,
        .nowhere (by simp [holds]) (by intro l k; simp only [find_label])⟩
  | .mk .Sbreak _, _, h => by
      inv h; subst h
      exact ⟨fun n k u o m X O hu he ha => by
        simp only [run] at he; cases he; exact ha.quiet u hu rfl,
        .nowhere (by simp [holds]) (by intro l k; simp only [find_label])⟩
  | .mk .Scontinue _, _, h => by
      inv h; subst h
      exact ⟨fun n k u o m X O hu he ha => by
        simp only [run] at he; cases he; exact ha.quiet u hu rfl,
        .nowhere (by simp [holds]) (by intro l k; simp only [find_label])⟩
  | .mk (.Sgoto _) _, _, h => by
      inv h
      obtain ⟨i, hi, rfl⟩ := h
      exact ⟨fun n k u o m X O hu he ha => by
          simp only [run] at he; cases he; exact ha.quiet u i k hu rfl hi rfl,
        .nowhere (by simp [holds]) (by intro l k; simp only [find_label])⟩
  | .mk (.Sdo e) _, _, h => by
      inv h
      obtain ⟨x, hx, rfl⟩ := h
      refine ⟨fun n k u o m X O hu he ha => ?_,
        .nowhere (by simp [holds]) (by intro l k; simp only [find_label])⟩
      simp only [run] at he
      replace he := Option.bind_eq_some_iff.mp he
      obtain ⟨⟨v, m₁, Y⟩, hv, he⟩ := he
      cases he
      exact do_exits ok hx hu hv ha
  | .mk (.Sreturn (some e)) _, _, h => by
      inv h
      obtain ⟨x, hx, rfl⟩ := h
      refine ⟨fun n k u o m X O hu he ha => ?_,
        .nowhere (by simp [holds]) (by intro l k; simp only [find_label])⟩
      simp only [run] at he
      replace he := Option.bind_eq_some_iff.mp he
      obtain ⟨⟨v, m₁, Y⟩, hv, he⟩ := he
      cases he
      exact return_exits ok hx hu hv ha
  | .mk (.Sreturn none) _, _, h => by
      inv h; subst h
      refine ⟨fun n k u o m X O hu he ha => ?_,
        .nowhere (by simp [holds]) (by intro l k; simp only [find_label])⟩
      simp only [run] at he
      replace he := Option.bind_eq_some_iff.mp he
      obtain ⟨_, _, he⟩ := he
      cases he
      obtain ⟨m', hm'⟩ := ok.free hu
      exact Runs.of_statement (.step_return_0 _ _ _ _ _ hm') (by only)
        (ha.quiet u .Vundef m' hu rfl (.val_inject_undef _) hm')
  | .mk (.Slabeled (.Slabel l) s) loc, _, h => by
      inv h
      obtain ⟨y, hy, s', hs, rfl⟩ := h
      exact label_sound ok hy (sound ok s s' hs) loc
  | .mk (.Slabeled (.Scase _ _) _) _, _, h | .mk (.Slabeled .Sdefault _) _, _, h
  | .mk (.Sblock _) _, _, h | .mk (.Sdecl _) _, _, h | .mk (.Sasm ..) _, _, h => by simp [trS] at h
  | .mk (.Sseq s t) loc, _, h => by
      inv h
      obtain ⟨s', hs, t', ht, rfl⟩ := h
      have hs := sound ok s s' hs
      have ht := sound ok t t' ht
      exact ⟨seq_exits hs.run ht.run loc, seq_jumps hs ht loc⟩
  | .mk (.Sif e s t) loc, _, h => by
      inv h
      obtain ⟨x, hx, s', hs, t', ht, rfl⟩ := h
      have hs := sound ok s s' hs
      have ht := sound ok t t' ht
      exact ⟨if_exits ok hx hs.run ht.run loc, if_jumps hs ht loc⟩
  | .mk (.Swhile e s) loc, _, h => by
      inv h
      obtain ⟨x, hx, s', hs, rfl⟩ := h
      have hs := sound ok s s' hs
      exact ⟨while_exits ok hx hs.run loc, while_jumps ok hx hs loc⟩
  | .mk (.Sdowhile s e) loc, _, h => by
      inv h
      obtain ⟨x, hx, s', hs, rfl⟩ := h
      have hs := sound ok s s' hs
      exact ⟨dowhile_exits ok hx hs.run loc, dowhile_jumps ok hx hs loc⟩
  | .mk (.Sfor i e j s) loc, _, h => by
      inv h
      obtain ⟨i', hi, x, hx, j', hj, s', hs, rfl⟩ := h
      have hs := sound ok s s' hs
      exact ⟨for_exits ok hi hx hj hs.run loc, for_jumps ok hi hx hj hs loc⟩
  | .mk (.Sswitch e b) loc, _, h => by
      inv h
      obtain ⟨x, hx, bl, hb, rfl⟩ := h
      have hb := arms ok (wideType (typeof x.value)) b bl hb
      exact ⟨switch_exits ok hx hb loc, switch_jumps hb loc⟩

theorem arms (ok : A.Ok) (wide : Bool) : ∀ b bl, trC A.K wide b = some bl → Arms A wide b bl
  | .mk .Sskip loc, _, h => by inv h; subst h; exact .skip loc
  | .mk (.Slabeled l s) loc, _, h => by
      inv h
      obtain ⟨q, hq, s', hs, rfl⟩ := h
      exact .last hq (fun _ ht => no_case ht s s' hs) (sound ok s s' hs) loc
  | .mk (.Sseq (.mk (.Slabeled l s) loc) rest) loc', _, h => by
      inv h
      obtain ⟨q, hq, s', hs, bl, hb, rfl⟩ := h
      exact .cons hq (fun _ ht => no_case ht s s' hs) (sound ok s s' hs) (arms ok wide rest bl hb)
        loc loc'
end

end LCC.Cfrontend.C2CProof.Objects
