/-
  Normalized switches whose operands contain calls. An arm either falls
  into the next one, breaks out of the switch or returns.
-/
import LCC.Cfrontend.C2CCallStmt

namespace LCC.Cfrontend.C2CProof.Calls
open Cparser Cparser.CSemantics Ctypes Csyntax Cop Csem Direct C2C.Proof
open Cparser.CSemantics.Loops (Flow liftOutcome)
open Cparser.CSemantics.Calls hiding intTy

/-- The operations of a list of arms, up to its end or the first break. -/
structure Runs (Γ Φ : Scope) (S : Sigs) (ops : List SwitchOp) (u : statement) : Prop where
  exits : ∀ [ExternalCalls] {φ ρ ge e R m₀ m out}, World S Φ φ ge e R → Active Γ ρ e m₀ m →
    Calls.runArm φ ρ ops = some out → ∀ f, f.fn_return = type_int32s → ∀ k r,
      (∀ σ m', out = .normal σ → Active Γ σ e m₀ m' →
        Exits ge r (.State f .Sskip k e m') ∧ Exits ge r (.State f .Sbreak k e m')) →
      (∀ v m', out = .returned v → Grows m₀ m' →
        Exits ge r (.Returnstate (.Vint v) (call_cont k) m')) →
      Exits ge r (.State f u k e m)

structure CallArm (Γ Φ : Scope) (S : Sigs) (s : C.stmt) (u : statement)
    (ops : List SwitchOp) : Prop where
  convert : ∀ env, Conv Γ Φ (C2C.convertStmt env s) u
  code : switchOps s = some ops
  default_skip : ∀ rest, defaultTarget (ops ++ rest) = defaultTarget rest
  case_skip : ∀ n alt rest, selectTarget n alt (ops ++ rest) = selectTarget n alt rest
  fall : ∀ [ExternalCalls] {φ ρ ge e R m₀ m rest out}, World S Φ φ ge e R →
    Active Γ ρ e m₀ m → Calls.runArm φ ρ (ops ++ rest) = some out →
    ∀ f, f.fn_return = type_int32s → ∀ k r,
      (∀ σ m', Active Γ σ e m₀ m' → Calls.runArm φ σ rest = some out →
        Exits ge r (.State f .Sskip k e m')) →
      (∀ σ m', out = .normal σ → Active Γ σ e m₀ m' → Exits ge r (.State f .Sbreak k e m')) →
      (∀ v m', out = .returned v → Grows m₀ m' →
        Exits ge r (.Returnstate (.Vint v) (call_cont k) m')) →
      Exits ge r (.State f u k e m)

variable {Γ Φ : Scope} {S : Sigs} {a : C.exp} {x : expr} {s t : C.stmt} {u v : statement}
  {ops ops' rest : List SwitchOp} {sl : labeled_statements} {lbl : C.slabel} {op : SwitchOp}
  {key : Option Int}

theorem CallArm.skip (loc : C.location) : CallArm Γ Φ S (.mk .Sskip loc) .Sskip [] := by
  refine ⟨(CallStmt.skip (S := S) loc).convert, by rw [switchOps], fun _ => rfl,
    fun _ _ _ => rfl, ?_⟩
  intro _ φ ρ ge e R m₀ m rest out hw h he f hf k r skip _ _
  exact skip ρ m h he

theorem CallArm.stop (loc : C.location) : CallArm Γ Φ S (.mk .Sbreak loc) .Sbreak [.stop] := by
  refine ⟨(CallStmt.stop (S := S) loc).convert, by rw [switchOps], fun _ => rfl,
    fun _ _ _ => rfl, ?_⟩
  intro _ φ ρ ge e R m₀ m rest out hw h he f hf k r _ stop _
  cases he
  exact stop ρ m rfl h

theorem CallArm.effect (loc : C.location) (ha : CallEffect Γ Φ S a x) :
    CallArm Γ Φ S (.mk (.Sdo a) loc) (.Sdo x) [.effect a] := by
  refine ⟨effect_convert loc ha, by rw [switchOps], fun _ => rfl, fun _ _ _ => rfl, ?_⟩
  intro _ φ ρ ge e R m₀ m rest out hw h he f hf k r skip _ _
  simp only [List.singleton_append, Calls.runArm, bind, Option.bind_eq_some_iff] at he
  obtain ⟨σ, hs, he⟩ := he
  exact effect_exits ha hw h hs fun m' h' => skip σ m' h' he

theorem CallArm.ret (loc : C.location) (ha : CallExpr Γ Φ S a x) :
    CallArm Γ Φ S (.mk (.Sreturn (some a)) loc) (.Sreturn (some x)) [.ret a] := by
  refine ⟨return_convert loc ha, by rw [switchOps], fun _ => rfl, fun _ _ _ => rfl, ?_⟩
  intro _ φ ρ ge e R m₀ m rest out hw h he f hf k r _ _ ret
  change CSemantics.Outcome.returned <$> Calls.evalExp φ (read ρ) a = some out at he
  obtain ⟨w, hv, rfl⟩ := Option.map_eq_some_iff.mp he
  exact return_exits ha hw h hv hf fun m' hg => ret w m' rfl hg

theorem CallArm.seq (loc : C.location) (hs : CallArm Γ Φ S s u ops)
    (ht : CallArm Γ Φ S t v ops') :
    CallArm Γ Φ S (.mk (.Sseq s t) loc) (.Ssequence u v) (ops ++ ops') := by
  refine ⟨fun env => seq_convert loc (hs.convert env) (ht.convert env), ?_, ?_, ?_, ?_⟩
  · rw [switchOps, hs.code, ht.code]
    rfl
  · intro rest
    rw [List.append_assoc, hs.default_skip, ht.default_skip]
  · intro n alt rest
    rw [List.append_assoc, hs.case_skip, ht.case_skip]
  · intro _ φ ρ ge e R m₀ m rest out hw h he f hf k r skip stop ret
    rw [List.append_assoc] at he
    refine Exits.of_statement (.step_seq ..) ?_
      (hs.fall hw h he f hf (.Kseq v k) r ?_ ?_ ret)
    · intro t z hz
      cases hz <;> simp_all
    · intro σ m' h' he'
      refine Exits.of_statement (.step_skip_seq ..) ?_ (ht.fall hw h' he' f hf k r skip stop ret)
      intro t z hz
      cases hz <;> simp_all [is_call_cont]
    · intro σ m' ho h'
      refine Exits.of_statement (.step_break_seq ..) ?_ (stop σ m' ho h')
      intro t z hz
      cases hz <;> simp_all

/-- As `Direct.Cases`: the head of a list of arms, its default entry and
    its first matching case. -/
structure CallCases (Γ Φ : Scope) (S : Sigs) (ops : List SwitchOp) (sl : labeled_statements) :
    Prop where
  start : Runs Γ Φ S ops (seq_of_labeled_statement sl)
  otherwise : Runs Γ Φ S (defaultTarget ops) (seq_of_labeled_statement (select_switch_default sl))
  select : ∀ n alt fallback, Runs Γ Φ S alt (seq_of_labeled_statement fallback) →
    Runs Γ Φ S (selectTarget n alt ops)
      (seq_of_labeled_statement ((select_switch_case (I32.unsigned n) sl).getD fallback))

theorem Runs.empty : Runs Γ Φ S [] .Sskip := by
  constructor
  intro _ φ ρ ge e R m₀ m out hw h he f hf k r norm _
  cases he
  exact (norm ρ m rfl h).1

theorem CallCases.empty : CallCases Γ Φ S [] .LSnil :=
  ⟨Runs.empty, Runs.empty, fun _ _ _ h => h⟩

theorem CallArm.runs (hs : CallArm Γ Φ S s u ops) (ht : Runs Γ Φ S rest v) :
    Runs Γ Φ S (ops ++ rest) (.Ssequence u v) := by
  constructor
  intro _ φ ρ ge e R m₀ m out hw h he f hf k r norm ret
  refine Exits.of_statement (.step_seq ..) ?_ (hs.fall hw h he f hf (.Kseq v k) r ?_ ?_ ret)
  · intro t z hz
    cases hz <;> simp_all
  · intro σ m' h' he'
    refine Exits.of_statement (.step_skip_seq ..) ?_ (ht.exits hw h' he' f hf k r norm ret)
    intro t z hz
    cases hz <;> simp_all [is_call_cont]
  · intro σ m' ho h'
    refine Exits.of_statement (.step_break_seq ..) ?_ (norm σ m' ho h').2
    intro t z hz
    cases hz <;> simp_all

private theorem same_label (v : Int32) (n : Int) :
    (v == I32.repr n) = true ↔ I32.unsigned (I32.repr n) = I32.unsigned v := by
  rw [beq_iff_eq]
  constructor
  · rintro rfl
    rfl
  · intro h
    have := congrArg I32.repr h
    simpa only [I32.repr_unsigned] using this.symm

theorem CallCases.cons (hl : Label lbl op key) (hs : CallArm Γ Φ S s u ops)
    (ht : CallCases Γ Φ S rest sl) : CallCases Γ Φ S (op :: (ops ++ rest)) (.LScons key u sl) := by
  have hr : Runs Γ Φ S (ops ++ rest) (.Ssequence u (seq_of_labeled_statement sl)) :=
    hs.runs ht.start
  constructor
  · constructor
    cases hl <;> exact hr.exits
  · cases hl with
    | fallback => exact hr
    | caseOf =>
      rw [defaultTarget, hs.default_skip]
      exact ht.otherwise
      intro h; cases h
  · intro v alt fallback hfb
    cases hl with
    | fallback =>
      rw [selectTarget, hs.case_skip, select_switch_case]
      exact ht.select _ _ _ hfb
      intro n h; cases h
    | caseOf _ n =>
      simp only [selectTarget, select_switch_case, same_label]
      split
      · exact hr
      · rw [hs.case_skip]
        exact ht.select _ _ _ hfb

theorem CallCases.run (h : CallCases Γ Φ S ops sl) (n : Int32) :
    Runs Γ Φ S (selectTarget n (defaultTarget ops) ops)
      (seq_of_labeled_statement (select_switch (I32.unsigned n) sl)) := by
  have he : select_switch (I32.unsigned n) sl =
      (select_switch_case (I32.unsigned n) sl).getD (select_switch_default sl) := by
    unfold select_switch
    cases select_switch_case (I32.unsigned n) sl <;> rfl
  rw [he]
  exact h.select n _ _ h.otherwise

structure CallSwitch (Γ Φ : Scope) (S : Sigs) (s : C.stmt) (sl : labeled_statements)
    (ops : List SwitchOp) : Prop where
  convert : ∀ env, Conv Γ Φ (C2C.convertSwitch env false s) sl
  code : switchOps s = some ops
  cases : CallCases Γ Φ S ops sl

theorem label_convert (hl : Label lbl op key) (hs : CallArm Γ Φ S s u ops)
    (tail : labeled_statements) (env : Env.t) :
    Conv Γ Φ (C2C.convertSwitchCase env false lbl s tail) (.LScons key u tail) := by
  cases hl <;> rw [C2C.convertSwitchCase]
  · change Conv Γ Φ (C2C.convertStmt env s >>= fun w => pure (labeled_statements.LScons _ w tail)) _
    exact .bind (hs.convert env) (.pure _)
  · change Conv Γ Φ (C2C.convertStmt env s >>= fun w => pure (labeled_statements.LScons _ w tail)) _
    exact .bind (hs.convert env) (.pure _)

theorem label_code (hl : Label lbl op key) (hs : CallArm Γ Φ S s u ops) (loc : C.location) :
    switchOps (.mk (.Slabeled lbl s) loc) = some (op :: ops) := by
  cases hl <;> rw [switchOps, hs.code] <;> rfl

theorem CallSwitch.empty (loc : C.location) : CallSwitch Γ Φ S (.mk .Sskip loc) .LSnil [] := by
  refine ⟨fun env => ?_, by rw [switchOps], .empty⟩
  rw [C2C.convertSwitch]
  exact .pure _

theorem CallSwitch.one (loc : C.location) (hl : Label lbl op key) (hs : CallArm Γ Φ S s u ops) :
    CallSwitch Γ Φ S (.mk (.Slabeled lbl s) loc) (.LScons key u .LSnil) (op :: ops) := by
  refine ⟨fun env => ?_, label_code hl hs loc, ?_⟩
  · rw [C2C.convertSwitch]
    exact label_convert hl hs _ env
  simpa using CallCases.cons hl hs CallCases.empty

theorem CallSwitch.more (loc loc' : C.location) (hl : Label lbl op key)
    (hs : CallArm Γ Φ S s u ops) (ht : CallSwitch Γ Φ S t sl rest) :
    CallSwitch Γ Φ S (.mk (.Sseq (.mk (.Slabeled lbl s) loc') t) loc)
      (.LScons key u sl) (op :: (ops ++ rest)) := by
  refine ⟨fun env => ?_, ?_, .cons hl hs ht.cases⟩
  · rw [C2C.convertSwitch]
    exact .bind (ht.convert env) (label_convert hl hs sl env)
  · rw [switchOps, label_code hl hs, ht.code]
    rfl

theorem CallStmt.switch (loc : C.location) (ha : CallExpr Γ Φ S a x)
    (hb : CallSwitch Γ Φ S s sl ops) :
    CallStmt Γ Φ S (.mk (.Sswitch a s) loc) (.Sswitch x sl) := by
  have hi : ∀ env, C2C.is_int64 env a.etyp = false := by intro env; rw [ha.source]; rfl
  refine ⟨fun env => .stmt loc (c := do
      let y ← C2C.convertExpr env a
      let sb ← C2C.convertSwitch env false s
      C2C.swrap (Ctyping.sswitch y sb)) (fun st d => by rw [C2C.convertStmt, hi]; rfl)
    (.bind (ha.convert env) (.bind (hb.convert env) (.neutral fun st d _ => ?_))), ?_⟩
  · unfold Ctyping.sswitch
    rw [ha.rval, ha.ty]
    rfl
  · intro _ φ n ρ ge e R m₀ m o hw h he f hf k r next
    cases n
    · contradiction
    rw [Calls.run] at he
    obtain ⟨out, ho, rfl⟩ := Option.map_eq_some_iff.mp he
    rw [Calls.evalSwitch, hb.code] at ho
    simp only [bind, Option.bind_some, Option.bind_eq_some_iff] at ho
    obtain ⟨v, hv, hr⟩ := ho
    have hsw : sem_switch_arg (.Vint v) type_int32s = some (I32.unsigned v) := rfl
    refine Exits.of_statement (.step_switch ..) ?_ (ha.exits hw h hv fun m' h' => ?_)
    · intro t z hz
      cases hz <;> simp_all
    refine Exits.value (.step_expr_switch _ _ _ _ _ _ _ _ hsw) ?_
      ((hb.cases.run v).exits hw h' hr f hf (.Kswitch2 k) r ?_ ?_)
    · intro t z hz
      cases hz <;> simp_all
    · intro σ m'' ho h''
      subst ho
      constructor
      · refine Exits.of_statement (.step_skip_break_switch _ _ _ _ _ (.inl rfl)) ?_ (next m'' h'')
        intro t z hz
        cases hz <;> simp_all [is_call_cont]
      · refine Exits.of_statement (.step_skip_break_switch _ _ _ _ _ (.inr rfl)) ?_ (next m'' h'')
        intro t z hz
        cases hz <;> simp_all
    · intro v m'' ho hg
      subst ho
      exact next m'' hg

end LCC.Cfrontend.C2CProof.Calls
