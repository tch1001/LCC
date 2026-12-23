/-
  Statements: sequences, conditionals and loops. The typed evaluator says
  how a statement ends. For each way the rules of Csem consume the
  continuation in the same manner. The body of a loop is a premise, so
  the lemmas serve ordinary execution and jumps into the loop alike.
-/
import LCC.Cfrontend.C2CScalarRun
import LCC.Cfrontend.C2CScalarConvertStmt

namespace LCC.Cfrontend.C2CProof.Scalars
open Cparser Csem Ctypes Csyntax Cop
open Cparser.CSemantics.Scalars hiding Args

variable [ExternalCalls] {A : Ctx} {ρ ρ' : Store} {m m' : Mem} {a : C.exp} {s t i j : C.stmt}
  {k : cont} {n : Nat} {o o' : Flow}

/-- What has to be shown of a statement. -/
abbrev RunOk (A : Ctx) (s : C.stmt) : Prop :=
  ∀ n ρ o k m, run A.φ A.R n ρ s = some o → Ready A ρ m → After A k o → Goes A (trS A.F s) k m

/-- A continuation with one more frame that a jump or a return drops. -/
theorem After.returned {v : Val} {k' : cont} (h : After A k (.returned v))
    (hk : call_cont k' = call_cont k) : After A k' (.returned v) := fun m hg => by
  rw [hk]; exact h m hg

theorem After.jumped {l : String} {k' : cont} (h : After A k (.jumped l ρ))
    (hk : call_cont k' = call_cont k) : After A k' (.jumped l ρ) := fun m k'' hk' hr =>
  h m k'' (hk'.trans hk) hr

theorem after_seq {u : statement} {next : Store → Option Flow} (he : andThen o' next = some o)
    (hn : ∀ ρ m, next ρ = some o → Ready A ρ m → Goes A u k m) (ha : After A k o) :
    After A (.Kseq u k) o' := by
  cases o' with
  | normal ρ =>
    intro m hr
    exact Exits.of_statement (.step_skip_seq ..) (by only) (hn ρ m he hr)
  | broken ρ =>
    cases he
    intro m hr
    exact Exits.of_statement (.step_break_seq ..) (by only) (ha m hr)
  | continued ρ =>
    cases he
    intro m hr
    exact Exits.of_statement (.step_continue_seq ..) (by only) (ha m hr)
  | returned v => cases he; exact ha.returned rfl
  | jumped l ρ => cases he; exact ha.jumped rfl

theorem seq_exits (hs : RunOk A s) (ht : RunOk A t) (loc : C.location) :
    RunOk A (.mk (.Sseq s t) loc) := by
  intro n ρ o k m he hr ha
  simp only [run, bind, Option.bind_eq_some_iff] at he
  obtain ⟨o', ho', he⟩ := he
  simp only [trS]
  exact Exits.of_statement (.step_seq ..) (by only)
    (hs n ρ o' _ m ho' hr (after_seq he (fun ρ m h hr => ht n ρ o k m h hr ha) ha))

theorem if_exits (ok : A.Ok) (hc : expOk A.Γ A.ids a) (hs : RunOk A s) (ht : RunOk A t)
    (loc : C.location) : RunOk A (.mk (.Sif a s t) loc) := by
  intro n ρ o k m he hr ha
  simp only [run, bind, Option.bind_eq_some_iff] at he
  obtain ⟨⟨b, ρ'⟩, hb, he⟩ := he
  simp only [trS]
  refine Exits.of_statement (.step_ifthenelse_1 ..) (by only) ?_
  refine test_exits ok hc hr hb fun m' v ty hv hr' => ?_
  refine Exits.value (.step_ifthenelse_2 _ _ _ _ _ _ _ _ _ hv) (by only) ?_
  cases b
  · exact ht n ρ' o k m' he hr' ha
  · exact hs n ρ' o k m' he hr' ha

/-! ## While loops -/

/-- The end of one execution of the body, with the rest of the loop. -/
theorem while_after {x : expr} {u : statement} {N : Nat}
    {head : Store → Option (Bool × Store)} {body : Store → Option Flow}
    (he : again o' (loop head body some N) = some o)
    (ih : ∀ ρ m, loop head body some N ρ = some o → Ready A ρ m → Goes A (.Swhile x u) k m)
    (ha : After A k o) : After A (.Kwhile2 x u k) o' := by
  cases o' with
  | normal ρ =>
    intro m hr
    exact Exits.of_statement (.step_skip_or_continue_while _ _ _ _ _ _ _ (.inl rfl)) (by only)
      (ih ρ m he hr)
  | continued ρ =>
    intro m hr
    exact Exits.of_statement (.step_skip_or_continue_while _ _ _ _ _ _ _ (.inr rfl)) (by only)
      (ih ρ m he hr)
  | broken ρ =>
    cases he
    intro m hr
    exact Exits.of_statement (.step_break_while ..) (by only) (ha m hr)
  | returned v => cases he; exact ha.returned rfl
  | jumped l ρ => cases he; exact ha.jumped rfl

theorem while_loop (ok : A.Ok) (hc : expOk A.Γ A.ids a) (hs : RunOk A s) (ha : After A k o) :
    ∀ N ρ m, loop (test A.φ a) (fun σ => run A.φ A.R n σ s) some N ρ = some o → Ready A ρ m →
      Goes A (.Swhile (trE A.F a) (trS A.F s)) k m := by
  intro N
  induction N with
  | zero => intro ρ m he; contradiction
  | succ N ih =>
    intro ρ m he hr
    simp only [loop, bind, Option.bind_eq_some_iff] at he
    obtain ⟨⟨b, ρ'⟩, hb, he⟩ := he
    refine Exits.of_statement (.step_while ..) (by only) ?_
    refine test_exits ok hc hr hb fun m' v ty hv hr' => ?_
    cases b with
    | false =>
      cases he
      exact Exits.value (.step_while_false _ _ _ _ _ _ _ _ hv) (by only) (ha m' hr')
    | true =>
      simp only [if_true, Option.bind_eq_some_iff] at he
      obtain ⟨o', ho', he⟩ := he
      exact Exits.value (.step_while_true _ _ _ _ _ _ _ _ hv) (by only)
        (hs n ρ' o' _ m' ho' hr' (while_after he ih ha))

theorem while_exits (ok : A.Ok) (hc : expOk A.Γ A.ids a) (hs : RunOk A s) (loc : C.location) :
    RunOk A (.mk (.Swhile a s) loc) := by
  intro n ρ o k m he hr ha
  simp only [run] at he
  simp only [trS]
  exact while_loop ok hc hs ha n ρ m he hr

/-! ## Do loops -/

theorem do_after {x : expr} {u : statement} {N : Nat}
    {head : Store → Option (Bool × Store)} {body : Store → Option Flow}
    (he : again o' (loop head body some N) = some o)
    (ih : ∀ ρ m, loop head body some N ρ = some o → Ready A ρ m →
      Computes A x (.Kdowhile2 x u k) m)
    (ha : After A k o) : After A (.Kdowhile1 x u k) o' := by
  cases o' with
  | normal ρ =>
    intro m hr
    exact Exits.of_statement (.step_skip_or_continue_dowhile _ _ _ _ _ _ _ (.inl rfl)) (by only)
      (ih ρ m he hr)
  | continued ρ =>
    intro m hr
    exact Exits.of_statement (.step_skip_or_continue_dowhile _ _ _ _ _ _ _ (.inr rfl)) (by only)
      (ih ρ m he hr)
  | broken ρ =>
    cases he
    intro m hr
    exact Exits.of_statement (.step_break_dowhile ..) (by only) (ha m hr)
  | returned v => cases he; exact ha.returned rfl
  | jumped l ρ => cases he; exact ha.jumped rfl

theorem do_loop (ok : A.Ok) (hc : expOk A.Γ A.ids a) (hs : RunOk A s) (ha : After A k o) :
    ∀ N ρ m, loop (test A.φ a) (fun σ => run A.φ A.R n σ s) some N ρ = some o → Ready A ρ m →
      Computes A (trE A.F a) (.Kdowhile2 (trE A.F a) (trS A.F s) k) m := by
  intro N
  induction N with
  | zero => intro ρ m he; contradiction
  | succ N ih =>
    intro ρ m he hr
    simp only [loop, bind, Option.bind_eq_some_iff] at he
    obtain ⟨⟨b, ρ'⟩, hb, he⟩ := he
    refine test_exits ok hc hr hb fun m' v ty hv hr' => ?_
    cases b with
    | false =>
      cases he
      exact Exits.value (.step_dowhile_false _ _ _ _ _ _ _ _ hv) (by only) (ha m' hr')
    | true =>
      simp only [if_true, Option.bind_eq_some_iff] at he
      obtain ⟨o', ho', he⟩ := he
      refine Exits.value (.step_dowhile_true _ _ _ _ _ _ _ _ hv) (by only) ?_
      exact Exits.of_statement (.step_dowhile ..) (by only)
        (hs n ρ' o' _ m' ho' hr' (do_after he ih ha))

theorem dowhile_exits (ok : A.Ok) (hc : expOk A.Γ A.ids a) (hs : RunOk A s) (loc : C.location) :
    RunOk A (.mk (.Sdowhile s a) loc) := by
  intro n ρ o k m he hr ha
  simp only [run, bind, Option.bind_eq_some_iff] at he
  obtain ⟨o', ho', he⟩ := he
  simp only [trS]
  exact Exits.of_statement (.step_dowhile ..) (by only)
    (hs n ρ o' _ m ho' hr (do_after he (do_loop ok hc hs ha n) ha))

/-! ## For loops -/

theorem clause_exits (ok : A.Ok) (hj : clauseOk A.Γ A.ids j) (hr : Ready A ρ m)
    (he : action A.φ ρ j = some ρ') (next : ∀ m', Ready A ρ' m' → Goes A .Sskip k m') :
    Goes A (trS A.F j) k m := by
  rcases clause_ok hj with ⟨l, rfl⟩ | ⟨e, l, rfl, h⟩
  · simp only [action] at he
    cases he
    simp only [trS]
    exact next m hr
  · simp only [action, Option.map_eq_map, Option.map_eq_some_iff] at he
    obtain ⟨⟨v, σ⟩, hv, rfl⟩ := he
    simp only [trS]
    exact do_exits ok h hr hv next

theorem for_after {x : expr} {u : statement} {N : Nat}
    {head : Store → Option (Bool × Store)} {body : Store → Option Flow}
    (ok : A.Ok) (hj : clauseOk A.Γ A.ids j)
    (he : again o' (fun σ => do loop head body (fun τ => action A.φ τ j) N (← action A.φ σ j)) =
      some o)
    (ih : ∀ ρ m, loop head body (fun τ => action A.φ τ j) N ρ = some o → Ready A ρ m →
      Goes A (.Sfor .Sskip x (trS A.F j) u) k m)
    (ha : After A k o) : After A (.Kfor3 x (trS A.F j) u k) o' := by
  have step : ∀ ρ m, (do loop head body (fun τ => action A.φ τ j) N (← action A.φ ρ j)) = some o →
      Ready A ρ m → Goes A (trS A.F j) (.Kfor4 x (trS A.F j) u k) m := by
    intro ρ m he hr
    simp only [bind, Option.bind_eq_some_iff] at he
    obtain ⟨ρ', hj', he⟩ := he
    exact clause_exits ok hj hr hj' fun m' hr' =>
      Exits.of_statement (.step_skip_for4 ..) (by only) (ih ρ' m' he hr')
  cases o' with
  | normal ρ =>
    intro m hr
    exact Exits.of_statement (.step_skip_or_continue_for3 _ _ _ _ _ _ _ _ (.inl rfl)) (by only)
      (step ρ m he hr)
  | continued ρ =>
    intro m hr
    exact Exits.of_statement (.step_skip_or_continue_for3 _ _ _ _ _ _ _ _ (.inr rfl)) (by only)
      (step ρ m he hr)
  | broken ρ =>
    cases he
    intro m hr
    exact Exits.of_statement (.step_break_for3 ..) (by only) (ha m hr)
  | returned v => cases he; exact ha.returned rfl
  | jumped l ρ => cases he; exact ha.jumped rfl

theorem for_loop (ok : A.Ok) (hc : expOk A.Γ A.ids a) (hj : clauseOk A.Γ A.ids j)
    (hs : RunOk A s) (ha : After A k o) :
    ∀ N ρ m, loop (test A.φ a) (fun σ => run A.φ A.R n σ s) (fun σ => action A.φ σ j) N ρ = some o →
      Ready A ρ m → Goes A (.Sfor .Sskip (trE A.F a) (trS A.F j) (trS A.F s)) k m := by
  intro N
  induction N with
  | zero => intro ρ m he; contradiction
  | succ N ih =>
    intro ρ m he hr
    simp only [loop, bind, Option.bind_eq_some_iff] at he
    obtain ⟨⟨b, ρ'⟩, hb, he⟩ := he
    refine Exits.of_statement (.step_for ..) (by only) ?_
    refine test_exits ok hc hr hb fun m' v ty hv hr' => ?_
    cases b with
    | false =>
      cases he
      exact Exits.value (.step_for_false _ _ _ _ _ _ _ _ _ hv) (by only) (ha m' hr')
    | true =>
      simp only [if_true, Option.bind_eq_some_iff] at he
      obtain ⟨o', ho', he⟩ := he
      refine Exits.value (.step_for_true _ _ _ _ _ _ _ _ _ hv) (by only) ?_
      exact hs n ρ' o' _ m' ho' hr' (for_after ok hj he ih ha)

theorem for_start {u v w : statement} {x : expr} (h : u ≠ .Sskip) (hu : Goes A u (.Kseq (.Sfor .Sskip x v w) k) m) :
    Goes A (.Sfor u x v w) k m :=
  Exits.of_statement (.step_for_start _ _ _ _ _ _ _ _ h) (by only) hu

theorem for_exits (ok : A.Ok) (hi : clauseOk A.Γ A.ids i) (hc : expOk A.Γ A.ids a)
    (hj : clauseOk A.Γ A.ids j) (hs : RunOk A s) (loc : C.location) :
    RunOk A (.mk (.Sfor i a j s) loc) := by
  intro n ρ o k m he hr ha
  simp only [run, bind, Option.bind_eq_some_iff] at he
  obtain ⟨ρ', hi', he⟩ := he
  simp only [trS]
  have loop := for_loop (n := n) ok hc hj hs ha n ρ'
  by_cases hskip : trS A.F i = .Sskip
  · rw [hskip]
    refine loop m he ?_
    rcases clause_ok hi with ⟨l, rfl⟩ | ⟨e, l, rfl, _⟩
    · simp only [action] at hi'
      cases hi'
      exact hr
    · simp [trS] at hskip
  · refine for_start hskip ?_
    exact clause_exits ok hi hr hi' fun m' hr' =>
      Exits.of_statement (.step_skip_seq ..) (by only) (loop m' he hr')

end LCC.Cfrontend.C2CProof.Scalars
