/-
  The source evaluator with calls and the natural semantics agree. Every
  derivation is found at some budget, and at all larger ones. Conversely
  a successful evaluation has a derivation. Exhaustion proves nothing.
-/
import LCC.Cparser.ElabFunExec
import LCC.Cparser.ElabFunGroups
import LCC.Cparser.ElabFunMonotone

namespace LCC.Cparser.ElabProof.Functions

open Loops (Flow liftOutcome sequence repeatFrom close Exit Again Jump)

/-- True for all large call budgets and all large statement budgets. -/
def Big (p : Nat → Nat → Prop) : Prop := ∃ n, ∀ m k, n ≤ m → n ≤ k → p m k

theorem Big.of {p : Nat → Nat → Prop} (h : ∀ m k, p m k) : Big p := ⟨0, fun m k _ _ => h m k⟩

theorem Big.and {p q : Nat → Nat → Prop} (h : Big p) (g : Big q) :
    Big fun m k => p m k ∧ q m k := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := g
  exact ⟨max a b, fun m k hm hk => ⟨ha m k (by omega) (by omega), hb m k (by omega) (by omega)⟩⟩

theorem Big.map {p q : Nat → Nat → Prop} (h : Big p) (f : ∀ m k, p m k → q m k) : Big q := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, fun m k hm hk => f m k (hn m k hm hk)⟩

/-- A compound statement needs one more level than its parts. -/
theorem Big.deeper {p q : Nat → Nat → Prop} (h : Big p) (f : ∀ m k, p m k → q m (k+1)) :
    Big q := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n+1, fun m k hm hk => ?_⟩
  obtain _ | k := k
  · omega
  · exact f m k (hn m k (by omega) (by omega))

private theorem expr_value {call ρ e v} (h : evalExpr call ρ (lowerComputation e) = some v) :
    evalComputation call ρ e = some ρ := by
  unfold evalComputation evalCore
  split
  · rename_i x rhs eq
    rw [eq, evalExpr] at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    simp [sourceBinary] at h
  · simp [h]

private theorem test_true {call ρ c v} (h : evalExpr call ρ c = some v) (nz : v ≠ I32.zero) :
    test call ρ c = some true := by simp [test, h, nz]

private theorem test_false {call ρ c} (h : evalExpr call ρ c = some I32.zero) :
    test call ρ c = some false := by simp [test, h]

/-- All judgments at once. The four budgets in the conclusions are the
    call budget m and the statement budget k. -/
theorem ExecList.big {G ρ ss x} (h : ExecList G ρ ss x) :
    Big fun m k => runBlock (invoke m G) k ρ ss = some x := by
  induction h using ExecList.rec
    (motive_1 := fun G ρ e v _ => Big fun m _ => evalExpr (invoke m G) ρ e = some v)
    (motive_2 := fun G ρ es vs _ => Big fun m _ => evalArgs (invoke m G) ρ es = some vs)
    (motive_3 := fun G f vs v _ => Big fun m _ => invoke m G f vs = some v)
    (motive_4 := fun G ρ e σ _ => Big fun m _ => evalComputation (invoke m G) ρ e = some σ)
    (motive_5 := fun G ρ ns σ _ => Big fun m _ => ns.foldlM (evalName (invoke m G)) ρ = some σ)
    (motive_6 := fun G ρ ops o _ => Big fun m _ => runArm (invoke m G) ρ ops = some o)
    (motive_7 := fun G ρ c b _ => Big fun m _ => forTest (invoke m G) ρ c = some b)
    (motive_8 := fun G ρ e σ _ => Big fun m _ => action (invoke m G) ρ e = some σ)
    (motive_9 := fun G ρ s x _ => Big fun m k => run (invoke m G) k ρ s = some x) with
  | const h => exact .of fun _ _ => by simp [evalExpr, h]
  | var h => exact .of fun _ _ => by rw [evalExpr, h]
  | unary _ op ih => exact ih.map fun _ _ h => by simp [evalExpr, h, op]
  | short _ op ih =>
      refine ih.map fun _ _ h => ?_
      simp only [evalExpr, h, Option.bind_eq_bind, Option.bind_some]
      exact sourceBinary_ext _ _ (.fail _) _ op
  | binary _ _ op iha ihb =>
      exact (iha.and ihb).map fun _ _ ⟨a, b⟩ => by simp [evalExpr, a, b, op]
  | condTrue _ nz _ ihc iha =>
      exact (ihc.and iha).map fun _ _ ⟨c, a⟩ => by simp [evalExpr, c, a, nz]
  | condFalse _ _ ihc ihb =>
      exact (ihc.and ihb).map fun _ _ ⟨c, b⟩ => by simp [evalExpr, c, b]
  | cast _ ih => exact ih.map fun _ _ h => by simpa [evalExpr] using h
  | call free _ _ args body =>
      exact (args.and body).map fun _ _ ⟨a, b⟩ => by simp [evalExpr, free, a, b]
  | none => exact .of fun _ _ => by rw [evalArgs]
  | arg _ _ ih ihs => exact (ih.and ihs).map fun _ _ ⟨a, b⟩ => by simp [evalArgs, a, b]
  | body found bound _ ih =>
      obtain ⟨n, hn⟩ := ih
      refine ⟨n+1, fun m _ hm _ => ?_⟩
      obtain _ | m := m
      · omega
      · simp [invoke, found, runFunction, bound, hn m m (by omega) (by omega), returned]
  | assign eq _ bound ih =>
      exact ih.map fun _ _ h => by simp [evalComputation, eq, evalCore, h, bound]
  | value _ ih => exact ih.map fun _ _ h => expr_value h
  | last => exact .of fun _ _ => rfl
  | plain _ ih => exact ih.map fun _ _ h => by simpa [List.foldlM_cons, evalName] using h
  | init _ _ ih ihs =>
      exact (ih.and ihs).map fun _ _ ⟨a, b⟩ => by simpa [List.foldlM_cons, evalName, a] using b
  | endArm | stop => exact .of fun _ _ => rfl
  | label _ ih | fallback _ ih => exact ih
  | retArm _ ih => exact ih.map fun _ _ h => by simp [runArm, h]
  | effect _ _ ih ihs => exact (ih.and ihs).map fun _ _ ⟨a, b⟩ => by simp [runArm, a, b]
  | always | absent => exact .of fun _ _ => rfl
  | holds _ ih => exact ih.map fun _ _ h => by simp [forTest, test, h]
  | present _ ih => exact ih
  | nop | breakLoop | continueLoop =>
      exact (Big.of (p := fun _ _ => True) fun _ _ => trivial).deeper fun _ _ _ => rfl
  | computation _ ih => exact ih.deeper fun _ _ h => by simp [run, evalSimple, h]
  | declaration _ ih => exact ih.deeper fun _ _ h => by simp [run_declaration, evalDecl, h]
  | returnValue _ ih => exact ih.deeper fun _ _ h => by simp [run, evalSimple, h]
  | switch _ code _ ih arm =>
      exact (ih.and arm).deeper fun _ _ ⟨a, b⟩ => by simp [run, evalSimple, evalSwitch, a, code, b]
  | block _ restore ih => exact ih.deeper fun _ _ h => by rw [run_block, h, restore]
  | yes _ nz _ ih branch =>
      exact (ih.and branch).deeper fun _ _ ⟨a, b⟩ => by simp [run, test_true a nz, b]
  | no _ _ ih branch =>
      exact (ih.and branch).deeper fun _ _ ⟨a, b⟩ => by simp [run, test_false a, b]
  | whileFalse _ ih => exact ih.deeper fun _ _ a => by simp [run, test_false a]
  | whileExit _ nz _ stop ih body =>
      exact (ih.and body).deeper fun _ _ ⟨a, b⟩ => by
        cases stop <;> simp [run, test_true a nz, b, repeatFrom]
  | whileAgain _ nz _ back _ ih body next =>
      exact (ih.and (body.and next)).deeper fun _ _ ⟨a, b, c⟩ => by
        cases back <;> simp [run, test_true a nz, b, repeatFrom, c]
  | doExit _ stop body =>
      exact body.deeper fun _ _ b => by cases stop <;> simp [run, b, repeatFrom]
  | doFalse _ back _ body ih =>
      exact (body.and ih).deeper fun _ _ ⟨b, a⟩ => by
        cases back <;> simp [run, b, repeatFrom, test_false a]
  | doAgain _ back _ nz _ body ih next =>
      exact (body.and (ih.and next)).deeper fun _ _ ⟨b, a, c⟩ => by
        cases back <;> simp [run, b, repeatFrom, test_true a nz, c]
  | forFalse _ _ init test =>
      exact (init.and test).deeper fun _ _ ⟨a, b⟩ => by rw [run_for]; simp [a, b]
  | forExit _ _ _ stop init test body =>
      exact (init.and (test.and body)).deeper fun _ _ ⟨a, b, c⟩ => by
        rw [run_for]; cases stop <;> simp [a, b, c, repeatFrom]
  | forAgain _ _ _ back _ _ init test body step next =>
      exact (init.and (test.and (body.and (step.and next)))).deeper fun _ _ ⟨a, b, c, d, e⟩ => by
        rw [run_for]; cases back <;> simp [a, b, c, repeatFrom, d, e]
  | forDecl _ _ restore init body =>
      exact (init.and body).deeper fun _ _ ⟨a, b⟩ => by
        rw [run_forDecl]; simp [evalDecl, a, b, restore]
  | nil => exact .of fun _ _ => rfl
  | cons _ _ h t => exact (h.and t).map fun _ _ ⟨a, b⟩ => by rw [runBlock_cons, a]; exact b
  | jump _ jumped h =>
      exact h.map fun _ _ a => by rw [runBlock_cons, a]; cases jumped <;> rfl

/-- The call function gives values only to calls that have a derivation. -/
def Sound (call : Call) (G : Funs) : Prop := ∀ f vs v, call f vs = some v → Invoke G f vs v

section
variable {call : Call} {G : Funs} (sound : Sound call G)
include sound

private theorem eval_exec (ρ : SourceStore) :
    (∀ e v, evalExpr call ρ e = some v → Eval G ρ e v) ∧
    ∀ es vs, evalArgs call ρ es = some vs → EvalArgs G ρ es vs := by
  refine evalExpr.mutual_induct ρ (fun e => ∀ v, evalExpr call ρ e = some v → Eval G ρ e v)
    (fun es => ∀ vs, evalArgs call ρ es = some vs → EvalArgs G ρ es vs)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s v h
    rw [evalExpr] at h
    obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp h
    exact .const hn
  · intro x v h; rw [evalExpr] at h; exact .var h
  · intro op a ih v h
    rw [evalExpr] at h
    obtain ⟨x, ha, h⟩ := Option.bind_eq_some_iff.mp h
    exact .unary (ih x ha) h
  · intro op a b iha ihb v h
    rw [evalExpr] at h
    obtain ⟨x, ha, h⟩ := Option.bind_eq_some_iff.mp h
    cases hb : evalExpr call ρ b with
    | none => rw [hb] at h; exact .short (iha x ha) h
    | some y => rw [hb] at h; exact .binary (iha x ha) (ihb y hb) h
  · intro c a b ihc ihb iha v h
    rw [evalExpr] at h
    obtain ⟨x, hc, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · rename_i z
      rw [eq_of_beq z] at hc
      exact .condFalse (ihc _ hc) (ihb v h)
    · rename_i nz
      exact .condTrue (ihc x hc) (fun z => nz (by simp [z])) (iha v h)
  · intro a ih v h; rw [evalExpr] at h; exact .cast (ih v h)
  · intro f es hidden v h; rw [evalExpr, if_pos hidden] at h; contradiction
  · intro f es hidden ih v h
    rw [evalExpr, if_neg hidden] at h
    obtain ⟨vs, hs, h⟩ := Option.bind_eq_some_iff.mp h
    exact .call (Option.not_isSome_iff_eq_none.mp hidden) (ih vs hs) (sound f vs v h)
  · intro e
    intros
    rename_i v h
    unfold evalExpr at h
    split at h <;> first | contradiction | (exfalso; solve_by_elim)
  · intro vs h; rw [evalArgs] at h; cases h; exact .none
  · intro e es ih ihs vs h
    rw [evalArgs] at h
    obtain ⟨v, he, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ws, hs, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact .arg (ih v he) (ihs ws hs)

theorem evalExpr_exec {ρ e v} (h : evalExpr call ρ e = some v) : Eval G ρ e v :=
  (eval_exec sound ρ).1 e v h

private theorem compute_exec {ρ e σ} (h : evalComputation call ρ e = some σ) :
    Compute G ρ e σ := by
  unfold evalComputation evalCore at h
  split at h
  · rename_i x rhs eq
    obtain ⟨v, he, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h; exact .assign eq (evalExpr_exec sound he) (by assumption)
    · contradiction
  · obtain ⟨v, he, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact .value (evalExpr_exec sound he)

private theorem declare_exec {ρ ns σ} (h : ns.foldlM (evalName call) ρ = some σ) :
    Declare G ρ ns σ := by
  induction ns generalizing ρ with
  | nil => cases h; exact .last
  | cons n ns ih =>
      rw [List.foldlM_cons] at h
      obtain ⟨τ, hn, h⟩ := Option.bind_eq_some_iff.mp h
      unfold evalName at hn
      split at hn
      · cases hn; exact .plain (ih h)
      · obtain ⟨v, he, hn⟩ := Option.bind_eq_some_iff.mp hn
        cases hn
        exact .init (evalExpr_exec sound he) (ih h)
      · contradiction

private theorem arm_exec {ρ ops o} (h : runArm call ρ ops = some o) : ExecArm G ρ ops o := by
  induction ops generalizing ρ with
  | nil => cases h; exact .endArm
  | cons op ops ih =>
      cases op with
      | label => exact .label (ih h)
      | fallback => exact .fallback (ih h)
      | stop => cases h; exact .stop
      | ret e =>
          obtain ⟨v, he, rfl⟩ := Option.map_eq_some_iff.mp h
          exact .retArm (evalExpr_exec sound he)
      | effect e =>
          obtain ⟨σ, he, h⟩ := Option.bind_eq_some_iff.mp h
          exact .effect (compute_exec sound he) (ih h)

private theorem test_exec {ρ c b} (h : test call ρ c = some b) :
    ∃ v, Eval G ρ c v ∧ (v != I32.zero) = b := by
  obtain ⟨v, he, h⟩ := Option.map_eq_some_iff.mp h
  exact ⟨v, evalExpr_exec sound he, h⟩

private theorem test_yes {ρ c} (h : test call ρ c = some true) :
    ∃ v, Eval G ρ c v ∧ v ≠ I32.zero := by
  obtain ⟨v, he, h⟩ := test_exec sound h
  exact ⟨v, he, by simpa using h⟩

private theorem test_no {ρ c} (h : test call ρ c = some false) : Eval G ρ c I32.zero := by
  obtain ⟨v, he, h⟩ := test_exec sound h
  have : v = I32.zero := by simpa using h
  exact this ▸ he

private theorem forTest_exec {ρ c b} (h : forTest call ρ c = some b) : ForTest G ρ c b := by
  cases c with
  | none => cases h; exact .always
  | some c =>
      obtain ⟨v, he, rfl⟩ := test_exec sound h
      exact .holds he

private theorem action_exec {ρ e σ} (h : action call ρ e = some σ) : Action G ρ e σ := by
  cases e with
  | none => cases h; exact .absent
  | some e => exact .present (compute_exec sound h)

omit sound in
private theorem repeat_cases {x k y} (h : repeatFrom x k = some y) :
    Exit x y ∨ ∃ σ, Again x σ ∧ k σ = some y := by
  cases x with
  | normal ρ => exact .inr ⟨ρ, .normal, h⟩
  | continued ρ => exact .inr ⟨ρ, .continued, h⟩
  | broken _ => cases h; exact .inl .broken
  | returned _ => cases h; exact .inl .returned

omit sound in
private theorem close_some {ρ x y} (h : close ρ x = some y) :
    ∃ v, x = some v ∧ close ρ (some v) = some y := by
  cases x with
  | none => contradiction
  | some v => exact ⟨v, rfl, h⟩

omit sound in
private theorem list_exec {n}
    (step : ∀ {ρ s x}, run call n ρ s = some x → Exec G ρ s x)
    {ρ ss x} (h : runBlock call n ρ ss = some x) : ExecList G ρ ss x := by
  induction ss generalizing ρ with
  | nil => cases h; exact .nil
  | cons s ss ih =>
      rw [runBlock_cons] at h
      obtain ⟨out, first, rest⟩ := Option.bind_eq_some_iff.mp h
      cases out with
      | normal σ => exact .cons (step first) (ih rest)
      | broken _ => cases rest; exact .jump (step first) .broken
      | continued _ => cases rest; exact .jump (step first) .continued
      | returned _ => cases rest; exact .jump (step first) .returned

private theorem for_exec {n}
    (step : ∀ {ρ s x}, run call n ρ s = some x → Exec G ρ s x)
    {ρ x} (i c j : Option expression) (b : statement) (l : loc)
    (h : run call (n+1) ρ (.FOR (i.map for_clause.FC_EXP) c j b l) = some x) :
    Exec G ρ (.FOR (i.map for_clause.FC_EXP) c j b l) x := by
  rw [run_for] at h
  obtain ⟨σ, init, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨(_ | _), test, h⟩ := Option.bind_eq_some_iff.mp h
  · cases h; exact .forFalse (action_exec sound init) (forTest_exec sound test)
  · simp only [↓reduceIte] at h
    obtain ⟨v, first, h⟩ := Option.bind_eq_some_iff.mp h
    rcases repeat_cases h with stop | ⟨τ, back, h⟩
    · exact .forExit (action_exec sound init) (forTest_exec sound test) (step first) stop
    · obtain ⟨ν, next, h⟩ := Option.bind_eq_some_iff.mp h
      exact .forAgain (action_exec sound init) (forTest_exec sound test) (step first) back
        (action_exec sound next) (step h)

theorem run_exec {n ρ s x} (h : run call n ρ s = some x) : Exec G ρ s x := by
  induction n generalizing ρ s x with
  | zero => contradiction
  | succ n ih =>
    cases s with
    | NOP => cases h; exact .nop
    | BREAK => cases h; exact .breakLoop
    | CONTINUE => cases h; exact .continueLoop
    | COMPUTATION e =>
        obtain ⟨σ, he, rfl⟩ := Option.map_eq_some_iff.mp h
        exact .computation (compute_exec sound he)
    | DEFINITION d =>
        rw [run_declaration] at h
        obtain ⟨σ, he, rfl⟩ := Option.map_eq_some_iff.mp h
        unfold evalDecl at he
        split at he
        · exact .declaration (declare_exec sound he)
        · contradiction
    | RETURN e =>
        cases e with
        | none => contradiction
        | some e =>
            obtain ⟨v, he, rfl⟩ := Option.map_eq_some_iff.mp h
            exact .returnValue (evalExpr_exec sound he)
    | SWITCH e b =>
        obtain ⟨o, hs, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨v, he, hs⟩ := Option.bind_eq_some_iff.mp hs
        obtain ⟨ops, code, hs⟩ := Option.bind_eq_some_iff.mp hs
        exact .switch (evalExpr_exec sound he) code (arm_exec sound hs)
    | BLOCK =>
        rw [run_block] at h
        obtain ⟨_, r, restore⟩ := close_some h
        exact .block (list_exec ih r) restore
    | If =>
        rw [run] at h
        obtain ⟨(_ | _), test, h⟩ := Option.bind_eq_some_iff.mp h
        · exact .no (test_no sound test) (ih h)
        · obtain ⟨_, he, nz⟩ := test_yes sound test
          exact .yes he nz (ih h)
    | WHILE =>
        rw [run] at h
        obtain ⟨(_ | _), test, h⟩ := Option.bind_eq_some_iff.mp h
        · cases h; exact .whileFalse (test_no sound test)
        · obtain ⟨_, he, nz⟩ := test_yes sound test
          simp only [↓reduceIte] at h
          obtain ⟨v, first, h⟩ := Option.bind_eq_some_iff.mp h
          rcases repeat_cases h with stop | ⟨_, back, rest⟩
          · exact .whileExit he nz (ih first) stop
          · exact .whileAgain he nz (ih first) back (ih rest)
    | DOWHILE =>
        rw [run] at h
        obtain ⟨v, first, h⟩ := Option.bind_eq_some_iff.mp h
        rcases repeat_cases h with stop | ⟨_, back, h⟩
        · exact .doExit (ih first) stop
        · obtain ⟨(_ | _), test, h⟩ := Option.bind_eq_some_iff.mp h
          · cases h; exact .doFalse (ih first) back (test_no sound test)
          · obtain ⟨_, he, nz⟩ := test_yes sound test
            exact .doAgain (ih first) back he nz (ih h)
    | FOR i c j b l =>
        rcases i with _ | (a | d)
        · exact for_exec sound ih none c j b l h
        · exact for_exec sound ih (some a) c j b l h
        · rw [run_forDecl] at h
          obtain ⟨_, r, restore⟩ := close_some h
          obtain ⟨_, init, body⟩ := Option.bind_eq_some_iff.mp r
          unfold evalDecl at init
          split at init
          · exact .forDecl (declare_exec sound init) (ih body) restore
          · contradiction
    | CASE | DEFAULT | LABEL | GOTO | ASM => contradiction

theorem runBlock_exec {n ρ ss x} (h : runBlock call n ρ ss = some x) : ExecList G ρ ss x :=
  list_exec (run_exec sound) h
end

theorem invoke_exec {n G} : Sound (invoke n G) G := by
  induction n generalizing G with
  | zero => intro _ _ _ h; contradiction
  | succ n ih =>
      intro f vs v h
      obtain ⟨⟨d, H⟩, found, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨ρ, bound, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨x, body, h⟩ := Option.bind_eq_some_iff.mp h
      cases x with
      | returned w => cases h; exact .body found bound (run_exec ih body)
      | _ => contradiction

theorem Exec.realized {G ρ s x} (h : Exec G ρ s x) :
    ∃ n, ∀ m k, n ≤ m → n ≤ k → run (invoke m G) k ρ s = some x := by
  have single : ExecList G ρ [s] x := by
    cases x with
    | normal _ => exact .cons h .nil
    | broken _ => exact .jump h .broken
    | continued _ => exact .jump h .continued
    | returned _ => exact .jump h .returned
  refine single.big.map fun m k r => ?_
  rw [runBlock_cons] at r
  cases he : run (invoke m G) k ρ s with
  | none => rw [he] at r; contradiction
  | some o => rw [he] at r; cases o <;> exact r

theorem exec_iff {G ρ s x} : Exec G ρ s x ↔ ∃ n, run (invoke n G) n ρ s = some x := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.realized
    exact ⟨n, hn n n (Nat.le_refl _) (Nat.le_refl _)⟩
  · rintro ⟨n, h⟩; exact run_exec invoke_exec h

/-- Function calls have the same characterization as statements. -/
theorem invoke_iff {G f vs v} : Invoke G f vs v ↔ ∃ n, invoke n G f vs = some v := by
  constructor
  · rintro ⟨found, bound, body⟩
    obtain ⟨n, hn⟩ := body.realized
    exact ⟨n+1, by simp [invoke, found, runFunction, bound,
      hn n n (Nat.le_refl _) (Nat.le_refl _), returned]⟩
  · rintro ⟨n, h⟩; exact invoke_exec f vs v h

theorem Exec.unique {G ρ s x y} (a : Exec G ρ s x) (b : Exec G ρ s y) : x = y := by
  obtain ⟨n, hn⟩ := a.realized
  obtain ⟨m, hm⟩ := b.realized
  exact Option.some.inj ((hn (max n m) (max n m) (by omega) (by omega)).symm.trans
    (hm (max n m) (max n m) (by omega) (by omega)))

theorem ExecList.unique {G ρ ss x y} (a : ExecList G ρ ss x) (b : ExecList G ρ ss y) :
    x = y := by
  obtain ⟨n, hn⟩ := a.big
  obtain ⟨m, hm⟩ := b.big
  exact Option.some.inj ((hn (max n m) (max n m) (by omega) (by omega)).symm.trans
    (hm (max n m) (max n m) (by omega) (by omega)))

theorem Invoke.unique {G f vs v w} (a : Invoke G f vs v) (b : Invoke G f vs w) : v = w := by
  obtain ⟨n, hn⟩ := invoke_iff.mp a
  obtain ⟨m, hm⟩ := invoke_iff.mp b
  exact Option.some.inj ((invoke_ext (Nat.le_max_left n m) G f vs _ hn).symm.trans
    (invoke_ext (Nat.le_max_right n m) G f vs _ hm))

theorem terminates_iff {src v} : Terminates src v ↔ ∃ n, evalProgram n src = some v := by
  constructor
  · rintro ⟨unit, body, res⟩
    obtain ⟨n, hn⟩ := body.big
    exact ⟨n+2, by simp [evalProgram_eq, unit, hn (n+2) n (by omega) (by omega), res]⟩
  · rintro ⟨n, h⟩
    obtain _ | _ | n := n
    · contradiction
    · contradiction
    rw [evalProgram_eq] at h
    obtain ⟨⟨fs, ss⟩, unit, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x, body, h⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨unit, runBlock_exec invoke_exec body, h⟩

theorem Terminates.unique {src v w} (a : Terminates src v) (b : Terminates src w) : v = w := by
  obtain ⟨_, a⟩ := terminates_iff.mp a
  obtain ⟨_, b⟩ := terminates_iff.mp b
  exact evalProgram_unique a b

end LCC.Cparser.ElabProof.Functions
