/-
  Statements over objects: sequences, conditionals and loops. A typed
  computation ends in some way, in some memory. Every execution of the
  converted statement goes on in the same way, in a later world whose typed
  side is that memory, after the events of the typed computation. The body of a loop is a premise, so the lemmas serve
  ordinary execution and jumps into the loop alike.
-/
import LCC.Cfrontend.C2CObjectValue

namespace LCC.Cfrontend.C2CProof.Objects
open Cparser Csem Ctypes Csyntax Cop
open Cparser.CSemantics.Objects hiding Local World Room join After

/-- Everything that stays fixed during an activation. `start` is its world
    after the parameters have their values. -/
structure Act where
  X : Model
  K : Scope
  Λ' : Layout
  code' : Block → Option Callee
  depth : Nat
  Γ : Ctx
  Γ' : Ctx
  ge : genv
  e : env
  f : function
  R : Ctypes.type
  r : Int32 × Trace
  start : World

structure Act.Ok [ExternalCalls] (A : Act) : Prop where
  setting : Setting A.ge A.r A.X A.K A.Λ' A.code' A.depth A.Γ' A.e
  active : Active A.X A.K A.Λ' A.code' A.depth A.Γ' A.start A.Γ
  result : A.f.fn_return = A.R
  label : ∀ {a b i}, A.K.label a = some i → A.K.label b = some i → a = b
  /-- The objects of the activation can be freed at any time. -/
  free : ∀ {u}, A.start ≤ u → ∃ m, Mem.free_list u.right (blocks_of_env A.ge A.e) = some m

variable [ExternalCalls] {A : Act} {a : C.exp} {x : Side} {v : Val} {k : cont} {u : World}
  {m m₁ : Mem} {X Y Z : Log} {O : Trace}

/-- Every execution from this state of the activation ends with A.r. The
    events O have been emitted before. -/
abbrev Goes (A : Act) (s : statement) (k : cont) (m : Mem) (O : Trace) : Prop :=
  Runs A.ge A.r O (.State A.f s k A.e m)

abbrev Computes (A : Act) (a : expr) (k : cont) (m : Mem) (O : Trace) : Prop :=
  Runs A.ge A.r O (.ExprState A.f a k A.e m)

theorem value_exits (ok : A.Ok) (hx : tr A.K a = some x) (hu : A.start ≤ u)
    (hv : value A.Γ u.left a = some (v, m₁, Z))
    (next : ∀ (z : World) (v' : Val), A.start ≤ z → z.left = m₁ → z.rel v v' →
      Computes A (.Eval v' (typeof x.value)) k z.right (O ++ events Z)) :
    Computes A x.value k u.right O :=
  expr_runs ok.setting (ok.active.mono hu) hx hv fun z v' hz hl hv' =>
    next z v' (A.start.le_trans hu hz) hl hv'

theorem tr_ctype (ok : A.Ok) (hx : tr A.K a = some x) {t : Ctypes.type} (ht : A.Γ.type a = some t) :
    calm (typeof x.value) = t :=
  Option.some.inj ((tr_calm hx).symm.trans (by
    rw [ok.setting.names, ← ok.active.rel.names]; exact ht))

theorem Act.Ok.names (ok : A.Ok) : A.K.names = A.Γ.names := by
  rw [ok.setting.names, ← ok.active.rel.names]

/-- The calls of the activation return values of the type of the function. -/
theorem Act.Ok.ranged (ok : A.Ok) : Ranged A.Γ.call := by
  obtain ⟨code, _, h⟩ := ok.active.code
  rw [h]; exact callWith_ranged ok.setting.sound _ _ _ _

theorem test_exits (ok : A.Ok) (hx : full A.K a = some x) (hu : A.start ≤ u) {b : Bool}
    (hv : test A.Γ u.left a = some (b, m₁, Z))
    (next : ∀ (z : World) (v : Val), A.start ≤ z → z.left = m₁ →
      bool_val v (typeof x.value) z.right = some b →
      Computes A (.Eval v (typeof x.value)) k z.right (O ++ events Z)) :
    Computes A x.value k u.right O := by
  replace hv := test_plain ok.ranged hv
  rw [← ok.names] at hv
  obtain ⟨t, ht, hv⟩ := Option.bind_eq_some_iff.mp hv
  obtain ⟨⟨w, m₂, Y⟩, hw, hv⟩ := Option.bind_eq_some_iff.mp hv
  obtain ⟨c, hc, hv⟩ := Option.bind_eq_some_iff.mp hv
  cases hv
  obtain ⟨_, _, hl, hY, rfl⟩ := rvalue_iff.mp hw
  refine value_exits ok hx hu (Option.bind_eq_some_iff.mpr ⟨t, ht, hl⟩) fun z v' hz hl hv' => ?_
  have next := next z v' hz hl
  rw [CSemantics.Objects.events_append, events_look hY, List.append_nil] at next
  refine next ?_
  subst hl
  rw [← calm_bool, tr_ctype ok hx ht]
  obtain ⟨_, h, rfl⟩ := truth_fits hv' t _ hc
  exact h

/-- The end of an activation with a result, after its objects are freed. -/
def Leaves (A : Act) (k : cont) (v : Val) (m : Mem) (O : Trace) : Prop :=
  ∀ (u : World) (v' : Val) (m' : Mem), A.start ≤ u → u.left = m → u.rel v v' →
    Mem.free_list u.right (blocks_of_env A.ge A.e) = some m' →
      Runs A.ge A.r O (.Returnstate v' (call_cont k) m')

/-- How execution goes on after a statement, by the way it ended and the
    memory, after the events O. A jump only depends on the enclosing call. -/
def Ending (A : Act) (k : cont) (o : Flow) (m : Mem) (O : Trace) : Prop :=
  match o with
  | .normal => ∀ u, A.start ≤ u → u.left = m → Goes A .Sskip k u.right O
  | .broken => ∀ u, A.start ≤ u → u.left = m → Goes A .Sbreak k u.right O
  | .continued => ∀ u, A.start ≤ u → u.left = m → Goes A .Scontinue k u.right O
  | .returned v => Leaves A k v m O
  | .jumped l => ∀ u i k', A.start ≤ u → u.left = m → A.K.label l = some i →
      call_cont k' = call_cont k → Goes A (.Sgoto i) k' u.right O

/-- What the typed computation `c` says about the state `S`. -/
def Leads (A : Act) (k : cont) (c : Mem → Option (Out Flow)) (S : Mem → state) : Prop :=
  ∀ (u : World) (o : Flow) (m : Mem) (X : Log) (O : Trace), A.start ≤ u →
    c u.left = some (o, m, X) → Ending A k o m (O ++ events X) → Runs A.ge A.r O (S u.right)

/-- What has to be shown of a statement. -/
abbrev RunOk (A : Act) (s : C.stmt) (t : statement) : Prop :=
  ∀ n k, Leads A k (run A.Γ A.R n · s) fun m => .State A.f t k A.e m

/-- One deterministic step of a statement. -/
macro "only" : tactic => `(tactic| (intro t z hz; cases hz <;> simp_all [is_call_cont]))

theorem do_exits (ok : A.Ok) (hx : dropped A.K a = some x) (hu : A.start ≤ u)
    (hv : value A.Γ u.left a = some (v, m₁, Z)) (next : Ending A k .normal m₁ (O ++ events Z)) :
    Goes A (.Sdo x.value) k u.right O := by
  refine Runs.of_statement (.step_do_1 ..) (by only) ?_
  replace hv := value_settled hv
  rw [← ok.names] at hv
  obtain ⟨s, hs, _⟩ := Option.bind_eq_some_iff.mp hv
  obtain ⟨_, _, hv, _⟩ := value_plain ok.ranged hv hs
  rw [← ok.names] at hv
  exact value_exits ok hx hu hv fun z v' hz hl _ =>
    Runs.value (.step_do_2 ..) (by only) (next z hz hl)

omit [ExternalCalls] in
/-- The use of a value makes no events. -/
theorem operand_load {K : Composites} {t s : Ctypes.type} {r : Option (Out Item)} {v : Val}
    (h : operand K t s r = some (v, m₁, Z)) : ∃ Y, load K t r = some (v, m₁, Y) ∧ events Z = events Y := by
  unfold operand at h
  split at h
  · obtain ⟨Y, _, hv, hl, rfl⟩ := rvalue_iff.mp h
    exact ⟨Y, hv, by rw [events_append, events_look hl, List.append_nil]⟩
  · exact ⟨_, h, rfl⟩

theorem return_exits (ok : A.Ok) (hx : full A.K a = some x) (hu : A.start ≤ u)
    (hv : valueAt A.Γ A.R u.left a = some (v, m₁, Z)) (next : Leaves A k v m₁ (O ++ events Z)) :
    Goes A (.Sreturn (some x.value)) k u.right O := by
  replace hv := valueAt_plain ok.ranged hv
  rw [← ok.names] at hv
  obtain ⟨t, ht, hv⟩ := Option.bind_eq_some_iff.mp hv
  obtain ⟨⟨w, m₂, Y⟩, hw, hv⟩ := Option.bind_eq_some_iff.mp hv
  obtain ⟨w', hc, hv⟩ := Option.bind_eq_some_iff.mp hv
  cases hv
  obtain ⟨Y, hw, he⟩ := operand_load hw
  rw [he] at next
  refine Runs.of_statement (.step_return_1 ..) (by only) ?_
  refine value_exits ok hx hu (Option.bind_eq_some_iff.mpr ⟨t, ht, hw⟩) fun z v' hz hl hv' => ?_
  subst hl
  obtain ⟨y, hy, hrel⟩ := cast_fits hv' _ _ _ hc
  obtain ⟨m', hm'⟩ := ok.free hz
  have hcast : sem_cast v' (typeof x.value) A.f.fn_return z.right = some y := by
    rw [← calm_cast_left, tr_ctype ok hx ht, ok.result]; exact hy
  exact Runs.value (.step_return_2 _ _ _ _ _ _ _ _ hcast hm') (by only) (next z y m' hz rfl hrel hm')

/-! ## Sequences and conditionals -/

variable {s t i j : C.stmt} {s' t' i' j' : statement} {n : Nat} {o o' : Flow} {l : String}

omit [ExternalCalls] in
theorem after_inv {α : Type} {r : Option (Out α)} {a : α}
    (h : Cparser.CSemantics.Objects.after X r = some (a, m, Z)) :
    ∃ Y, r = some (a, m, Y) ∧ Z = X ++ Y := by
  obtain ⟨⟨b, m', Y⟩, hr, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact ⟨Y, hr, rfl⟩

theorem Ending.split (h : Ending A k o m (O ++ events (Y ++ Z))) :
    Ending A k o m ((O ++ events Y) ++ events Z) := by
  rwa [events_append, ← List.append_assoc] at h

theorem Ending.quiet (h : Ending A k o m (O ++ events [])) : Ending A k o m O := by
  simpa [events] using h

/-- A continuation with one more frame that a jump or a return drops. -/
theorem Ending.returned {k' : cont} (h : Ending A k (.returned v) m O)
    (hk : call_cont k' = call_cont k) : Ending A k' (.returned v) m O := fun u v' m' hu hl hv hm => by
  rw [hk]; exact h u v' m' hu hl hv hm

theorem Ending.jumped {k' : cont} (h : Ending A k (.jumped l) m O)
    (hk : call_cont k' = call_cont k) : Ending A k' (.jumped l) m O := fun u i k'' hu hl hi hk' =>
  h u i k'' hu hl hi (hk'.trans hk)

theorem after_seq {z : statement} {next : Mem → Option (Out Flow)}
    (he : andThen (o', m₁, Y) next = some (o, m, X))
    (hn : Leads A k next fun m => .State A.f z k A.e m) (ha : Ending A k o m (O ++ events X)) :
    Ending A (.Kseq z k) o' m₁ (O ++ events Y) := by
  cases o' with
  | normal =>
    intro u hu hl
    subst hl
    replace he := after_inv he
    obtain ⟨Z, he, rfl⟩ := he
    exact Runs.of_statement (.step_skip_seq ..) (by only) (hn u _ _ _ _ hu he ha.split)
  | broken =>
    cases he
    intro u hu hl
    exact Runs.of_statement (.step_break_seq ..) (by only) (ha u hu hl)
  | continued =>
    cases he
    intro u hu hl
    exact Runs.of_statement (.step_continue_seq ..) (by only) (ha u hu hl)
  | returned v => cases he; exact ha.returned rfl
  | jumped l => cases he; exact ha.jumped rfl

theorem seq_exits (hs : RunOk A s s') (ht : RunOk A t t') (loc : C.location) :
    RunOk A (.mk (.Sseq s t) loc) (.Ssequence s' t') := by
  intro n k u o m X O hu he ha
  simp only [run] at he
  replace he := Option.bind_eq_some_iff.mp he
  obtain ⟨⟨o', m₁, Y⟩, ho', he⟩ := he
  exact Runs.of_statement (.step_seq ..) (by only)
    (hs n _ u o' m₁ Y O hu ho' (after_seq he (ht n k) ha))

theorem if_exits (ok : A.Ok) (hx : full A.K a = some x) (hs : RunOk A s s') (ht : RunOk A t t')
    (loc : C.location) : RunOk A (.mk (.Sif a s t) loc) (.Sifthenelse x.value s' t') := by
  intro n k u o m X O hu he ha
  simp only [run] at he
  replace he := Option.bind_eq_some_iff.mp he
  obtain ⟨⟨b, m₁, Y⟩, hb, he⟩ := he
  replace he := after_inv he
  obtain ⟨Z, he, rfl⟩ := he
  refine Runs.of_statement (.step_ifthenelse_1 ..) (by only) ?_
  refine test_exits ok hx hu hb fun z v hz hl hv => ?_
  subst hl
  refine Runs.value (.step_ifthenelse_2 _ _ _ _ _ _ _ _ _ hv) (by only) ?_
  cases b
  · exact ht n k z o m Z _ hz he ha.split
  · exact hs n k z o m Z _ hz he ha.split

/-! ## While loops -/

omit [ExternalCalls] in
/-- One round of a loop. -/
theorem loop_inv {head : Mem → Option (Out Bool)} {body : Mem → Option (Out Flow)}
    {next : Mem → Option (Out Unit)} {N : Nat} {m₀ : Mem}
    (he : loop head body next (N + 1) m₀ = some (o, m, X)) :
    ∃ b m₁ Y, head m₀ = some (b, m₁, Y) ∧
      ((b = false ∧ o = .normal ∧ m = m₁ ∧ X = Y) ∨ (b = true ∧ ∃ o' m₂ Z V, body m₁ = some (o', m₂, Z) ∧ X = Y ++ V ∧
        again (o', m₂, Z) (fun m => do
          let (_, m, Y) ← next m
          Cparser.CSemantics.Objects.after Y (loop head body next N m)) = some (o, m, V))) := by
  simp only [loop] at he
  replace he := Option.bind_eq_some_iff.mp he
  obtain ⟨⟨b, m₁, Y⟩, hb, he⟩ := he
  refine ⟨b, m₁, Y, hb, ?_⟩
  cases b with
  | false => cases he; exact .inl ⟨rfl, rfl, rfl, rfl⟩
  | true =>
    replace he := after_inv he
    obtain ⟨V, he, rfl⟩ := he
    replace he := Option.bind_eq_some_iff.mp he
    obtain ⟨⟨o', m₂, Z⟩, ho', he⟩ := he
    exact .inr ⟨rfl, o', m₂, Z, V, ho', rfl, he⟩

/-- The end of one execution of the body, with the rest of the loop. -/
theorem while_after {q : expr} {z : statement} {next : Mem → Option (Out Flow)}
    (he : again (o', m₁, Y) next = some (o, m, X))
    (ih : Leads A k next fun m => .State A.f (.Swhile q z) k A.e m)
    (ha : Ending A k o m (O ++ events X)) :
    Ending A (.Kwhile2 q z k) o' m₁ (O ++ events Y) := by
  cases o' with
  | normal =>
    intro u hu hl
    subst hl
    replace he := after_inv he
    obtain ⟨Z, he, rfl⟩ := he
    exact Runs.of_statement (.step_skip_or_continue_while _ _ _ _ _ _ _ (.inl rfl)) (by only)
      (ih u _ _ _ _ hu he ha.split)
  | continued =>
    intro u hu hl
    subst hl
    replace he := after_inv he
    obtain ⟨Z, he, rfl⟩ := he
    exact Runs.of_statement (.step_skip_or_continue_while _ _ _ _ _ _ _ (.inr rfl)) (by only)
      (ih u _ _ _ _ hu he ha.split)
  | broken =>
    cases he
    intro u hu hl
    exact Runs.of_statement (.step_break_while ..) (by only) (ha u hu hl)
  | returned v => cases he; exact ha.returned rfl
  | jumped l => cases he; exact ha.jumped rfl

omit [ExternalCalls] in
/-- A loop without a third clause. -/
theorem quiet_next {next : Mem → Option (Out Flow)} {m₀ : Mem}
    (h : (do let (_, m, Y) ← (some ((), m₀, []) : Option (Out Unit))
             Cparser.CSemantics.Objects.after Y (next m)) = some (o, m, X)) :
    next m₀ = some (o, m, X) := by
  obtain ⟨_, h, rfl⟩ := after_inv h
  exact h

theorem while_loop (ok : A.Ok) (hx : full A.K a = some x) (hs : RunOk A s s') :
    ∀ N, Leads A k
      (loop (test A.Γ · a) (fun m => run A.Γ A.R n m s) (fun m => some ((), m, [])) N)
      fun m => .State A.f (.Swhile x.value s') k A.e m := by
  intro N
  induction N with
  | zero => intro u o m X O _ he; cases he
  | succ N ih =>
    intro u o m X O hu he ha
    replace he := loop_inv he
    obtain ⟨b, m₁, Y, hb, he⟩ := he
    refine Runs.of_statement (.step_while ..) (by only) ?_
    refine test_exits ok hx hu hb fun z v hz hl hv => ?_
    subst hl
    rcases he with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, o', m₂, Z, V, ho', rfl, he⟩
    · exact Runs.value (.step_while_false _ _ _ _ _ _ _ _ hv) (by only) (ha z hz rfl)
    · refine Runs.value (.step_while_true _ _ _ _ _ _ _ _ hv) (by only) ?_
      refine hs n _ z o' m₂ Z _ hz ho' (while_after he ?_ ha.split)
      intro w o m X O hw he ha
      have he := quiet_next he
      exact ih w o m _ _ hw he ha

theorem while_exits (ok : A.Ok) (hx : full A.K a = some x) (hs : RunOk A s s') (loc : C.location) :
    RunOk A (.mk (.Swhile a s) loc) (.Swhile x.value s') := by
  intro n k u o m X O hu he ha
  simp only [run] at he
  exact while_loop ok hx hs n u o m X O hu he ha

/-! ## Do loops -/

theorem do_after {q : expr} {z : statement} {next : Mem → Option (Out Flow)}
    (he : again (o', m₁, Y) next = some (o, m, X))
    (ih : Leads A k next fun m => .ExprState A.f q (.Kdowhile2 q z k) A.e m)
    (ha : Ending A k o m (O ++ events X)) :
    Ending A (.Kdowhile1 q z k) o' m₁ (O ++ events Y) := by
  cases o' with
  | normal =>
    intro u hu hl
    subst hl
    replace he := after_inv he
    obtain ⟨Z, he, rfl⟩ := he
    exact Runs.of_statement (.step_skip_or_continue_dowhile _ _ _ _ _ _ _ (.inl rfl)) (by only)
      (ih u _ _ _ _ hu he ha.split)
  | continued =>
    intro u hu hl
    subst hl
    replace he := after_inv he
    obtain ⟨Z, he, rfl⟩ := he
    exact Runs.of_statement (.step_skip_or_continue_dowhile _ _ _ _ _ _ _ (.inr rfl)) (by only)
      (ih u _ _ _ _ hu he ha.split)
  | broken =>
    cases he
    intro u hu hl
    exact Runs.of_statement (.step_break_dowhile ..) (by only) (ha u hu hl)
  | returned v => cases he; exact ha.returned rfl
  | jumped l => cases he; exact ha.jumped rfl

theorem do_loop (ok : A.Ok) (hx : full A.K a = some x) (hs : RunOk A s s') :
    ∀ N, Leads A k
      (loop (test A.Γ · a) (fun m => run A.Γ A.R n m s) (fun m => some ((), m, [])) N)
      fun m => .ExprState A.f x.value (.Kdowhile2 x.value s' k) A.e m := by
  intro N
  induction N with
  | zero => intro u o m X O _ he; cases he
  | succ N ih =>
    intro u o m X O hu he ha
    replace he := loop_inv he
    obtain ⟨b, m₁, Y, hb, he⟩ := he
    refine test_exits ok hx hu hb fun z v hz hl hv => ?_
    subst hl
    rcases he with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, o', m₂, Z, V, ho', rfl, he⟩
    · exact Runs.value (.step_dowhile_false _ _ _ _ _ _ _ _ hv) (by only) (ha z hz rfl)
    · refine Runs.value (.step_dowhile_true _ _ _ _ _ _ _ _ hv) (by only) ?_
      refine Runs.of_statement (.step_dowhile ..) (by only) ?_
      refine hs n _ z o' m₂ Z _ hz ho' (do_after he ?_ ha.split)
      intro w o m X O hw he ha
      have he := quiet_next he
      exact ih w o m _ _ hw he ha

theorem dowhile_exits (ok : A.Ok) (hx : full A.K a = some x) (hs : RunOk A s s') (loc : C.location) :
    RunOk A (.mk (.Sdowhile s a) loc) (.Sdowhile x.value s') := by
  intro n k u o m X O hu he ha
  simp only [run] at he
  replace he := Option.bind_eq_some_iff.mp he
  obtain ⟨⟨o', m₁, Y⟩, ho', he⟩ := he
  exact Runs.of_statement (.step_dowhile ..) (by only)
    (hs n _ u o' m₁ Y O hu ho' (do_after he (do_loop ok hx hs n) ha))

/-! ## For loops -/

theorem clause_exits (ok : A.Ok) (hj : trClause A.K j = some j') (hu : A.start ≤ u)
    (he : action A.Γ u.left j = some ((), m₁, Z))
    (next : Ending A k .normal m₁ (O ++ events Z)) : Goes A j' k u.right O := by
  unfold trClause at hj
  split at hj
  · cases hj
    simp only [action] at he
    cases he
    exact next.quiet u hu rfl
  · obtain ⟨x, hx, hj⟩ := Option.bind_eq_some_iff.mp hj
    cases hj
    simp only [action, perform] at he
    replace he := Option.bind_eq_some_iff.mp he
    obtain ⟨⟨v, m₂, Y⟩, hv, he⟩ := he
    replace he := after_inv he
    obtain ⟨_, he, rfl⟩ := he
    cases he
    rw [List.append_nil] at next
    exact do_exits ok hx hu hv next
  · contradiction

theorem for_after {q : expr} {z : statement} {next : Mem → Option (Out Flow)} (ok : A.Ok)
    (hj : trClause A.K j = some j')
    (he : again (o', m₁, Y) (fun m => do
      let (_, m, Y) ← action A.Γ m j
      Cparser.CSemantics.Objects.after Y (next m)) = some (o, m, X))
    (ih : Leads A k next fun m => .State A.f (.Sfor .Sskip q j' z) k A.e m)
    (ha : Ending A k o m (O ++ events X)) :
    Ending A (.Kfor3 q j' z k) o' m₁ (O ++ events Y) := by
  have step : Leads A k (fun m => do
      let (_, m, Y) ← action A.Γ m j
      Cparser.CSemantics.Objects.after Y (next m)) fun m => .State A.f j' (.Kfor4 q j' z k) A.e m := by
    intro u o m X O hu he ha
    replace he := Option.bind_eq_some_iff.mp he
    obtain ⟨⟨_, m₂, Z⟩, hj', he⟩ := he
    replace he := after_inv he
    obtain ⟨V, he, rfl⟩ := he
    refine clause_exits ok hj hu hj' fun z hz hl => ?_
    subst hl
    exact Runs.of_statement (.step_skip_for4 ..) (by only) (ih z o m V _ hz he ha.split)
  cases o' with
  | normal =>
    intro u hu hl
    subst hl
    replace he := after_inv he
    obtain ⟨Z, he, rfl⟩ := he
    exact Runs.of_statement (.step_skip_or_continue_for3 _ _ _ _ _ _ _ _ (.inl rfl)) (by only)
      (step u _ _ _ _ hu he ha.split)
  | continued =>
    intro u hu hl
    subst hl
    replace he := after_inv he
    obtain ⟨Z, he, rfl⟩ := he
    exact Runs.of_statement (.step_skip_or_continue_for3 _ _ _ _ _ _ _ _ (.inr rfl)) (by only)
      (step u _ _ _ _ hu he ha.split)
  | broken =>
    cases he
    intro u hu hl
    exact Runs.of_statement (.step_break_for3 ..) (by only) (ha u hu hl)
  | returned v => cases he; exact ha.returned rfl
  | jumped l => cases he; exact ha.jumped rfl

theorem for_loop (ok : A.Ok) (hx : full A.K a = some x) (hj : trClause A.K j = some j')
    (hs : RunOk A s s') :
    ∀ N, Leads A k (loop (test A.Γ · a) (fun m => run A.Γ A.R n m s) (action A.Γ · j) N)
      fun m => .State A.f (.Sfor .Sskip x.value j' s') k A.e m := by
  intro N
  induction N with
  | zero => intro u o m X O _ he; cases he
  | succ N ih =>
    intro u o m X O hu he ha
    replace he := loop_inv he
    obtain ⟨b, m₁, Y, hb, he⟩ := he
    refine Runs.of_statement (.step_for ..) (by only) ?_
    refine test_exits ok hx hu hb fun z v hz hl hv => ?_
    subst hl
    rcases he with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, o', m₂, Z, V, ho', rfl, he⟩
    · exact Runs.value (.step_for_false _ _ _ _ _ _ _ _ _ hv) (by only) (ha z hz rfl)
    · refine Runs.value (.step_for_true _ _ _ _ _ _ _ _ _ hv) (by only) ?_
      exact hs n _ z o' m₂ Z _ hz ho' (for_after ok hj he ih ha.split)

theorem for_start {y z w : statement} {q : expr} (h : y ≠ .Sskip)
    (hy : Goes A y (.Kseq (.Sfor .Sskip q z w) k) m O) : Goes A (.Sfor y q z w) k m O :=
  Runs.of_statement (.step_for_start _ _ _ _ _ _ _ _ h) (by only) hy

theorem for_exits (ok : A.Ok) (hi : trClause A.K i = some i') (hx : full A.K a = some x)
    (hj : trClause A.K j = some j') (hs : RunOk A s s') (loc : C.location) :
    RunOk A (.mk (.Sfor i a j s) loc) (.Sfor i' x.value j' s') := by
  intro n k u o m X O hu he ha
  simp only [run] at he
  replace he := Option.bind_eq_some_iff.mp he
  obtain ⟨⟨_, m₁, Y⟩, hi', he⟩ := he
  replace he := after_inv he
  obtain ⟨Z, he, rfl⟩ := he
  have loop := for_loop (n := n) (k := k) ok hx hj hs n
  by_cases hskip : i' = .Sskip
  · subst hskip
    have : m₁ = u.left ∧ Y = [] := by
      unfold trClause at hi
      split at hi
      · simp only [action] at hi'; cases hi'; exact ⟨rfl, rfl⟩
      · obtain ⟨_, _, hi⟩ := Option.bind_eq_some_iff.mp hi; cases hi
      · contradiction
    obtain ⟨rfl, rfl⟩ := this
    exact loop u o m Z _ hu he ha
  · refine for_start hskip ?_
    refine clause_exits ok hi hu hi' fun z hz hl => ?_
    subst hl
    exact Runs.of_statement (.step_skip_seq ..) (by only) (loop z o m Z _ hz he ha.split)

end LCC.Cfrontend.C2CProof.Objects
