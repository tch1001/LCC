/-
  Conversion of normalized signed-int switches. The driver normalizes
  a switch into a right-associated sequence of labeled statements.
-/
import LCC.Cfrontend.C2CLocalArm

namespace LCC.Cfrontend.C2CProof.Direct
open Cparser Ctypes Csyntax
open CSemantics (SwitchOp runArm selectTarget defaultTarget)
open Csem (seq_of_labeled_statement select_switch select_switch_case select_switch_default)

inductive Label : C.slabel → SwitchOp → Option Int → Prop where
  | caseOf (a n) : Label (.Scase a n) (.caseOf n) (some (I32.unsigned (I32.repr n)))
  | fallback : Label .Sdefault .fallback none

inductive ScopedSwitch (Γ : Scope) : C.stmt → Prop where
  | empty (loc) : ScopedSwitch Γ (.mk .Sskip loc)
  | one (loc) {lbl op key s} : Label lbl op key → ScopedArm Γ s →
      ScopedSwitch Γ (.mk (.Slabeled lbl s) loc)
  | more (loc l) {lbl op key s t} : Label lbl op key → ScopedArm Γ s → ScopedSwitch Γ t →
      ScopedSwitch Γ (.mk (.Sseq (.mk (.Slabeled lbl s) l) t) loc)

/-- Correctness at the head of a list, its default entry and its first
    matching case, parameterized by the default when none matches. -/
structure Cases (Γ : Scope) (ops : List SwitchOp) (sl : labeled_statements) : Prop where
  start : Runs Γ ops (seq_of_labeled_statement sl)
  otherwise : Runs Γ (defaultTarget ops) (seq_of_labeled_statement (select_switch_default sl))
  select : ∀ n alt fallback, Runs Γ alt (seq_of_labeled_statement fallback) →
    Runs Γ (selectTarget n alt ops)
      (seq_of_labeled_statement ((select_switch_case (I32.unsigned n) sl).getD fallback))

structure Switch (Γ : Scope) (s : C.stmt) (sl : labeled_statements)
    (ops : List SwitchOp) (last : C.location → C.location) : Prop where
  convert : ∀ env st d, Named Γ st →
    C2C.convertSwitch env false s st d =
      .ok ((sl, { st with currentLocation := last st.currentLocation }), d)
  code : CSemantics.switchOps s = some ops
  cases : Cases Γ ops sl

variable {Γ : Scope} {s t : C.stmt} {u : statement} {sl : labeled_statements}
  {ops rest : List SwitchOp} {l : C.location} {last : C.location → C.location}
  {lbl : C.slabel} {op : SwitchOp} {key : Option Int}

theorem Cases.empty : Cases Γ [] .LSnil :=
  ⟨Runs.empty, Runs.empty, fun _ _ _ h => h⟩

theorem Cases.run (h : Cases Γ ops sl) (n : Int32) :
    Runs Γ (selectTarget n (defaultTarget ops) ops)
      (seq_of_labeled_statement (select_switch (I32.unsigned n) sl)) := by
  have he : select_switch (I32.unsigned n) sl =
      (select_switch_case (I32.unsigned n) sl).getD (select_switch_default sl) := by
    unfold select_switch
    cases select_switch_case (I32.unsigned n) sl <;> rfl
  rw [he]
  intro ρ ge e m out hm hsel f hf
  exact h.select n _ _ h.otherwise hm hsel f hf

private theorem same_label (v : Int32) (n : Int) :
    (v == I32.repr n) = true ↔ I32.unsigned (I32.repr n) = I32.unsigned v := by
  rw [beq_iff_eq]
  constructor
  · rintro rfl
    rfl
  · intro h
    have := congrArg I32.repr h
    simpa only [I32.repr_unsigned] using this.symm

theorem Cases.cons (hl : Label lbl op key) (hs : Arm Γ s u ops l) (ht : Cases Γ rest sl) :
    Cases Γ (op :: (ops ++ rest)) (.LScons key u sl) := by
  have hr : Runs Γ (ops ++ rest) (.Ssequence u (seq_of_labeled_statement sl)) :=
    hs.fall ht.start
  constructor
  · cases hl <;> exact hr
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

theorem Label.convert (hl : Label lbl op key) (hs : Arm Γ s u ops l)
    (tail : labeled_statements) (env : Env.t) (st : C2C.State) (d : Diagnostics.DiagState)
    (hn : Named Γ st) :
    C2C.convertSwitchCase env false lbl s tail st d =
      .ok ((.LScons key u tail, { st with currentLocation := l }), d) := by
  cases hl <;> rw [C2C.convertSwitchCase] <;>
    change (C2C.convertStmt env s >>= fun w => pure (labeled_statements.LScons _ w tail)) st d = _
  all_goals rw [bind_ok (hs.convert env st d hn)]; rfl

theorem Label.code (hl : Label lbl op key) (hs : Arm Γ s u ops l) (loc : C.location) :
    CSemantics.switchOps (.mk (.Slabeled lbl s) loc) = some (op :: ops) := by
  cases hl <;> rw [CSemantics.switchOps, hs.code] <;> rfl

theorem Switch.empty (loc : C.location) : Switch Γ (.mk .Sskip loc) .LSnil [] id := by
  refine ⟨?_, ?_, .empty⟩
  · intro env st d hn
    rw [C2C.convertSwitch]
    rfl
  · rw [CSemantics.switchOps]

theorem Switch.one (loc : C.location) (hl : Label lbl op key) (hs : Arm Γ s u ops l) :
    Switch Γ (.mk (.Slabeled lbl s) loc) (.LScons key u .LSnil) (op :: ops) (fun _ => l) := by
  refine ⟨?_, hl.code hs loc, ?_⟩
  · intro env st d hn
    rw [C2C.convertSwitch]
    exact hl.convert hs _ _ _ _ hn
  · simpa using Cases.cons hl hs Cases.empty

theorem Switch.more (loc loc' : C.location) (hl : Label lbl op key) (hs : Arm Γ s u ops l)
    (ht : Switch Γ t sl rest last) :
    Switch Γ (.mk (.Sseq (.mk (.Slabeled lbl s) loc') t) loc)
      (.LScons key u sl) (op :: (ops ++ rest)) (fun _ => l) := by
  refine ⟨?_, ?_, Cases.cons hl hs ht.cases⟩
  · intro env st d hn
    rw [C2C.convertSwitch, bind_ok (ht.convert env st d hn)]
    exact hl.convert hs _ _ _ _ (hn.atLoc _)
  · rw [CSemantics.switchOps, hl.code hs, ht.code]
    rfl

theorem ScopedSwitch.correct (h : ScopedSwitch Γ s) :
    ∃ sl ops last, Switch Γ s sl ops last := by
  induction h with
  | empty loc => exact ⟨_, _, _, Switch.empty loc⟩
  | one loc hl ha =>
    obtain ⟨_, _, _, hs⟩ := ha.correct
    exact ⟨_, _, _, Switch.one loc hl hs⟩
  | more loc l hl ha _ ih =>
    obtain ⟨_, _, _, hs⟩ := ha.correct
    obtain ⟨_, _, _, ht⟩ := ih
    exact ⟨_, _, _, Switch.more loc l hl hs ht⟩

theorem LocalStmt.switch (loc : C.location) {a : C.exp} {x : expr}
    (ha : ScopedInt Γ a) (hx : LocalExpr Γ a x) (hb : Switch Γ s sl ops last) :
    LocalStmt Γ (.mk (.Sswitch a s) loc) (.Sswitch x sl) (last loc) := by
  constructor
  · intro env st d hn
    rw [C2C.convertStmt]
    have hi : C2C.is_int64 env a.etyp = false := by rw [ha.ty]; rfl
    rw [hi]
    change (do
      let y ← C2C.convertExpr env a
      let sb ← C2C.convertSwitch env false s
      C2C.swrap (Ctyping.sswitch y sb)) { st with currentLocation := loc } d = _
    rw [bind_ok (hx.convert env _ d (hn.atLoc loc)),
      bind_ok (hb.convert env _ d (hn.atLoc loc))]
    unfold Ctyping.sswitch
    rw [hx.rval, hx.ty]
    rfl
  · intro ρ ge e m out hm he f hf
    rw [CSemantics.evalStmt, CSemantics.evalSwitch, hb.code] at he
    simp only [bind, Option.bind_some, Option.bind_eq_some_iff] at he
    obtain ⟨v, hv, hr⟩ := he
    obtain ⟨out', ht, hres⟩ := hb.cases.run v hm hr f hf
    have hsw : Cop.sem_switch_arg (.Vint v) type_int32s = some (I32.unsigned v) := rfl
    rw [evalStmt, hx.eval hm.reads hv ge, hx.ty]
    simp only [bind, Option.bind_some, hsw, ht]
    exact ⟨_, rfl, hres⟩

end LCC.Cfrontend.C2CProof.Direct
