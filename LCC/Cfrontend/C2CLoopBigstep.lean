/-
  A finite derivation for structured control in the transformed typed
  tree. No fuel, target code or compilation assumptions occur in the
  rules. Primitive expressions, actions and switch dispatch have the
  same meaning as in CSemantics.
-/
import LCC.Cfrontend.C2CLoopFuel

namespace LCC.Cparser.CSemantics.Loops

/-- The remaining forms use the existing partial evaluator. An unsupported
    form such as goto has no evaluation and therefore no derivation. -/
def Leaf : C.stmt → Prop
  | .mk .Sbreak _ | .mk .Scontinue _ | .mk (.Sseq ..) _ | .mk (.Sif ..) _
  | .mk (.Swhile ..) _ | .mk (.Sdowhile ..) _ | .mk (.Sfor ..) _ => False
  | _ => True

/-- An abrupt first statement prevents the second one from running. -/
inductive Abrupt : Flow → Prop where
  | stop (ρ) : Abrupt (.broken ρ)
  | cont (ρ) : Abrupt (.continued ρ)
  | ret (v) : Abrupt (.returned v)

/-- The next iteration sees the store after the body's last effect. -/
inductive Again : Flow → Store → Prop where
  | done (ρ) : Again (.normal ρ) ρ
  | cont (ρ) : Again (.continued ρ) ρ

/-- A loop consumes break and leaves return intact. -/
inductive Leave : Flow → Flow → Prop where
  | stop (ρ) : Leave (.broken ρ) (.normal ρ)
  | ret (v) : Leave (.returned v) (.returned v)

/-- Finite structured control, with explicit rules for every loop exit.
    For loops evaluate their initializer just once. Their increment runs
    on continue, and is bypassed on break and return. -/
inductive Executes : Store → C.stmt → Flow → Prop where
  | leaf {ρ s o} : Leaf s → evalStmt ρ s = some o → Executes ρ s (liftOutcome o)
  | stop (ρ loc) : Executes ρ (.mk .Sbreak loc) (.broken ρ)
  | cont (ρ loc) : Executes ρ (.mk .Scontinue loc) (.continued ρ)
  | seq {ρ s σ t o} (loc) : Executes ρ s (.normal σ) → Executes σ t o →
      Executes ρ (.mk (.Sseq s t) loc) o
  | abrupt {ρ s o} (t loc) : Executes ρ s o → Abrupt o →
      Executes ρ (.mk (.Sseq s t) loc) o
  | branch {ρ a s t b o} (loc) : test ρ a = some b → Executes ρ (if b then s else t) o →
      Executes ρ (.mk (.Sif a s t) loc) o
  | whileFalse {ρ a} (s loc) : test ρ a = some false →
      Executes ρ (.mk (.Swhile a s) loc) (.normal ρ)
  | whileExit {ρ a s w o} (loc) : test ρ a = some true → Executes ρ s w → Leave w o →
      Executes ρ (.mk (.Swhile a s) loc) o
  | whileNext {ρ a s loc w σ o} : test ρ a = some true → Executes ρ s w → Again w σ →
      Executes σ (.mk (.Swhile a s) loc) o → Executes ρ (.mk (.Swhile a s) loc) o
  | doExit {ρ s w o} (a loc) : Executes ρ s w → Leave w o →
      Executes ρ (.mk (.Sdowhile s a) loc) o
  | doFalse {ρ s w σ a} (loc) : Executes ρ s w → Again w σ → test σ a = some false →
      Executes ρ (.mk (.Sdowhile s a) loc) (.normal σ)
  | doNext {ρ s w σ a loc o} : Executes ρ s w → Again w σ → test σ a = some true →
      Executes σ (.mk (.Sdowhile s a) loc) o → Executes ρ (.mk (.Sdowhile s a) loc) o
  | forFalse {ρ i σ a} (j s loc) : action ρ i = some σ → test σ a = some false →
      Executes ρ (.mk (.Sfor i a j s) loc) (.normal σ)
  | forExit {ρ i σ a s w o} (j loc) : action ρ i = some σ → test σ a = some true →
      Executes σ s w → Leave w o → Executes ρ (.mk (.Sfor i a j s) loc) o
  | forNext {ρ i σ a s w τ j τ' loc o} : action ρ i = some σ → test σ a = some true →
      Executes σ s w → Again w τ → action τ j = some τ' →
      Executes τ' (.mk (.Sfor (.mk .Sskip loc) a j s) loc) o →
      Executes ρ (.mk (.Sfor i a j s) loc) o

variable {ρ : Store} {s : C.stmt} {n : Nat} {o w : Flow}

private theorem leaf_run (h : Leaf s) :
    run (n+1) ρ s = (evalStmt ρ s).map liftOutcome := by
  rcases s with ⟨desc, _⟩
  cases desc <;> first | rfl | contradiction

private theorem executes_leaf (h : Leaf s) (he : run (n+1) ρ s = some o) :
    Executes ρ s o := by
  rw [leaf_run h] at he
  obtain ⟨_, hv, rfl⟩ := Option.map_eq_some_iff.mp he
  exact .leaf h hv

private theorem repeat_cases {f : Store → Option Flow} (h : repeatFrom w f = some o) :
    Leave w o ∨ ∃ σ, Again w σ ∧ f σ = some o := by
  cases w with
  | normal σ => exact .inr ⟨σ, .done _, h⟩
  | continued σ => exact .inr ⟨σ, .cont _, h⟩
  | broken => cases h; exact .inl (.stop _)
  | returned => cases h; exact .inl (.ret _)

/-- No successful run, even at a small budget, can claim an outcome
    that lacks a finite derivation. -/
theorem run_sound (h : run n ρ s = some o) : Executes ρ s o := by
  induction n generalizing ρ s o with
  | zero => contradiction
  | succ n ih =>
    rcases s with ⟨d, loc⟩
    cases d <;> try exact executes_leaf (by trivial) h
    all_goals rw [run] at h
    case Sbreak => cases h; exact .stop _ _
    case Scontinue => cases h; exact .cont _ _
    case Sseq =>
      obtain ⟨w, hw, tail⟩ := Option.bind_eq_some_iff.mp h
      have head := ih hw
      cases w with
      | normal => exact .seq _ head (ih tail)
      | broken => cases tail; exact .abrupt _ _ head (.stop _)
      | continued => cases tail; exact .abrupt _ _ head (.cont _)
      | returned => cases tail; exact .abrupt _ _ head (.ret _)
    case Sif =>
      obtain ⟨b, hb, tail⟩ := Option.bind_eq_some_iff.mp h
      refine .branch _ hb ?_
      cases b <;> exact ih tail
    case Swhile =>
      obtain ⟨b, hb, tail⟩ := Option.bind_eq_some_iff.mp h
      cases b
      · cases tail; exact .whileFalse _ _ hb
      obtain ⟨w, hw, tail⟩ := Option.bind_eq_some_iff.mp tail
      rcases repeat_cases tail with leave | ⟨σ, again, next⟩
      · exact .whileExit _ hb (ih hw) leave
      · exact .whileNext hb (ih hw) again (ih next)
    case Sdowhile =>
      obtain ⟨w, hw, tail⟩ := Option.bind_eq_some_iff.mp h
      rcases repeat_cases tail with leave | ⟨σ, again, next⟩
      · exact .doExit _ _ (ih hw) leave
      obtain ⟨b, hb, next⟩ := Option.bind_eq_some_iff.mp next
      cases b
      · cases next; exact .doFalse _ (ih hw) again hb
      · exact .doNext (ih hw) again hb (ih next)
    case Sfor =>
      obtain ⟨σ, init, tail⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨b, hb, tail⟩ := Option.bind_eq_some_iff.mp tail
      cases b
      · cases tail; exact .forFalse _ _ _ init hb
      obtain ⟨w, hw, tail⟩ := Option.bind_eq_some_iff.mp tail
      rcases repeat_cases tail with leave | ⟨τ, again, next⟩
      · exact .forExit _ _ init hb (ih hw) leave
      obtain ⟨τ', step, next⟩ := Option.bind_eq_some_iff.mp next
      exact .forNext init hb (ih hw) again step (ih next)

private theorem common_budget {σ : Store} {t : C.stmt}
    (left : ∃ n, run n ρ s = some w) (right : ∃ n, run n σ t = some o) :
    ∃ n, run n ρ s = some w ∧ run n σ t = some o := by
  obtain ⟨n, h⟩ := left
  obtain ⟨m, h'⟩ := right
  exact ⟨max n m, run_increase h (Nat.le_max_left n m), run_increase h' (Nat.le_max_right n m)⟩

/-- Conversely every finite big step is eventually found. A sequence or
    iteration needs only a common bound for its two subderivations. -/
theorem Executes.complete (h : Executes ρ s o) : ∃ n, run n ρ s = some o := by
  induction h with
  | leaf hs he =>
    refine ⟨1, ?_⟩
    rw [leaf_run hs, he]
    rfl
  | stop | cont => exact ⟨1, rfl⟩
  | seq _ _ _ first second =>
    obtain ⟨n, h₁, h₂⟩ := common_budget first second
    refine ⟨n+1, ?_⟩
    rw [run, h₁]
    exact h₂
  | abrupt _ _ _ ha ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨n+1, ?_⟩
    rw [run, hn]
    cases ha <;> rfl
  | @branch _ _ _ _ b _ _ hb _ ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨n+1, ?_⟩
    rw [run, hb]
    cases b <;> exact hn
  | whileFalse _ _ hb =>
    refine ⟨1, ?_⟩
    rw [run, hb]
    rfl
  | whileExit _ hb _ leave ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨n+1, ?_⟩
    rw [run, hb, hn]
    cases leave <;> rfl
  | whileNext hb _ again _ body next =>
    obtain ⟨n, h₁, h₂⟩ := common_budget body next
    refine ⟨n+1, ?_⟩
    rw [run, hb, h₁]
    cases again <;> exact h₂
  | doExit _ _ _ leave ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨n+1, ?_⟩
    rw [run, hn]
    cases leave <;> rfl
  | doFalse _ _ again hb ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨n+1, ?_⟩
    cases again <;> simp only [run, hn, bind, Option.bind_some, repeatFrom, hb] <;> rfl
  | doNext _ again hb _ body next =>
    obtain ⟨n, h₁, h₂⟩ := common_budget body next
    refine ⟨n+1, ?_⟩
    cases again <;> simp only [run, h₁, bind, Option.bind_some, repeatFrom, hb] <;> exact h₂
  | forFalse _ _ _ hi hb =>
    refine ⟨1, ?_⟩
    simp only [run, hi, hb, bind, Option.bind_some]
    rfl
  | forExit _ _ hi hb _ leave ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨n+1, ?_⟩
    simp only [run, hi, hb, hn, bind, Option.bind_some]
    cases leave <;> rfl
  | forNext hi hb _ again hj _ body next =>
    obtain ⟨n, h₁, h₂⟩ := common_budget body next
    refine ⟨n+1, ?_⟩
    cases again <;>
      simp only [run, hi, hb, h₁, bind, Option.bind_some, repeatFrom, hj, if_true] <;>
      exact h₂

theorem executes_iff : Executes ρ s o ↔ ∃ n, run n ρ s = some o :=
  ⟨Executes.complete, fun ⟨_, h⟩ => run_sound h⟩

theorem Executes.unique (h : Executes ρ s o) (h' : Executes ρ s w) : o = w := by
  obtain ⟨_, ho, hw⟩ := common_budget h.complete h'.complete
  exact Option.some.inj (ho.symm.trans hw)

/-- The entry type is the closed, unannotated int main(void) supported
    by the typed observations. -/
def MainHeader (f : C.fundef) : Prop :=
  f.fd_name.name = "main" ∧ f.fd_storage = .Storage_default ∧ f.fd_inline = false ∧
  f.fd_attrib = [] ∧ f.fd_params = [] ∧ f.fd_vararg = false ∧ f.fd_ret = .TInt .IInt []

/-- A unique main with an initialized scope and a finite return derivation.
    Neither the compiler nor a recursion budget occurs here. -/
def Derives (p : C.program) (r : Int32) : Prop :=
  ∃ f ρ, findMain p = some [f] ∧ MainHeader f ∧
    f.fd_locals.foldlM enterLocal [] = some ρ ∧ Executes ρ f.fd_body (.returned r)

private theorem runMain_iff {f : C.fundef} {r : Int32} :
    runMain n f = some r ↔ MainHeader f ∧
      ∃ ρ, f.fd_locals.foldlM enterLocal [] = some ρ ∧ run n ρ f.fd_body = some (.returned r) := by
  unfold runMain MainHeader
  simp [guard, Option.bind_eq_some_iff, and_assoc]

  intros
  split
  · rename_i ht
    rw [ht]
    simp only [true_and, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨ρ, he, o, ho, hv⟩
      cases o <;> try contradiction
      cases hv
      exact ⟨ρ, he, ho⟩
    · rintro ⟨ρ, he, ho⟩
      exact ⟨ρ, he, _, ho, rfl⟩
  · rename_i ht
    exact ⟨fun h => by contradiction, fun h => (ht h.1).elim⟩

variable {p : C.program} {r v : Int32}

/-- Finite return of the executable semantics is equivalent to the
    budget-free entry and control-flow rules. -/
theorem derives_iff : Derives p r ↔ Returns p r := by
  constructor
  · rintro ⟨f, ρ, found, header, locals, body⟩
    obtain ⟨n, hn⟩ := body.complete
    refine ⟨n, ?_⟩
    rw [runProgram, found]
    exact runMain_iff.mpr ⟨header, ρ, locals, hn⟩
  · rintro ⟨n, hn⟩
    unfold runProgram at hn
    obtain ⟨fs, found, run⟩ := Option.bind_eq_some_iff.mp hn
    match fs with
    | [] => contradiction
    | _ :: _ :: _ => contradiction
    | [f] =>
      obtain ⟨header, ρ, locals, body⟩ := runMain_iff.mp (show runMain n f = some r from run)
      exact ⟨f, ρ, found, header, locals, run_sound body⟩

theorem Derives.unique (h : Derives p r) (h' : Derives p v) : r = v :=
  (derives_iff.mp h).unique (derives_iff.mp h')

end LCC.Cparser.CSemantics.Loops
