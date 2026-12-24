/-
  Translation validation for a unit of int functions. Accepting a pair of
  trees implies that every call and the whole program have the same
  observations in both, at each budget. This includes recursion, wrong
  arities, undefined operations and exhaustion, which give no value.
-/
import LCC.Cparser.ElabFunStmtProof
import LCC.Cparser.ElabFunAdequacy

namespace LCC.Cparser.ElabProof.Functions

open Loops (Aligned close)
open CSemantics.Calls (Sigs Oracle functions)

/-- Both languages reject the arguments, or create matching stores. -/
private inductive Entered (Γ : Context) : Option SourceStore → Option CSemantics.Store → Prop where
  | fail : Entered Γ none none
  | store {ρ σ} : MatchStore Γ ρ σ → Entered Γ (some ρ) (some σ)

private theorem TypedParams.bind {Γ xs ps Ξ} (h : TypedParams Γ xs ps Ξ) {ρ σ}
    (env : MatchStore Γ ρ σ) (vs : List Int32) :
    Entered Ξ (bindParams ρ xs vs) (CSemantics.Calls.bindParams σ ps vs) := by
  induction h generalizing ρ σ vs with
  | nil =>
      cases vs with
      | nil => exact .store env
      | cons => exact .fail
  | @cons _ i _ _ _ fresh _ ih =>
      cases vs with
      | nil => exact .fail
      | cons v vs =>
          simp only [bindParams, CSemantics.Calls.bindParams, env.unused _ fresh, guard]
          exact ih (env.declare i fresh (some v)) vs

private def returnedTyped : CSemantics.Loops.Flow → Option Int32
  | .returned v => some v
  | _ => none

private theorem returned_eq {j Γ s t} (h : Aligned j Γ s t) :
    (s >>= returned) = (t >>= returnedTyped) := by
  cases h <;> rfl

private theorem runFun_eq (φ : Oracle) (n : Nat) (f : C.fundef) (vs : List Int32) :
    CSemantics.Calls.runFun φ n f vs = (CSemantics.Calls.enter f vs >>= fun σ =>
      CSemantics.Calls.run φ n σ f.fd_body >>= returnedTyped) := by
  rw [CSemantics.Calls.runFun]
  refine bind_congr fun σ => bind_congr fun x => ?_
  cases x <;> rfl

variable {Δ : Sigs}

/-- Equal calls in the body give equal results of the function itself. -/
theorem TypedFunction.run_eq {d f} (h : TypedFunction Δ d f) {call : Call} {φ : Oracle}
    (calls : Calls ((f.fd_name, d.params.length) :: Δ) call φ) (n : Nat) (vs : List Int32) :
    runFunction call n d vs = CSemantics.Calls.runFun φ n f vs := by
  obtain ⟨hh, _, locals, params, body, target, typed⟩ := h
  have entry := params.bind .empty vs
  rw [runFun_eq, runFunction]
  simp only [CSemantics.Calls.enter, hh, locals, guard, List.foldlM_nil, body, target,
    ↓reduceIte]
  generalize bindParams [] d.params vs = s at entry ⊢
  generalize CSemantics.Calls.bindParams [] f.fd_params vs = t at entry ⊢
  cases entry with
  | fail => rfl
  | store env =>
      cases n with
      | zero => rfl
      | succ n => exact returned_eq (typed.preserve calls n env)

/-- The functions in scope with their definitions in both trees. Every
    suffix is the scope in which its first function runs. -/
inductive TypedFuns (E : CSemantics.Calls.Funs) : Sigs → Funs → Prop where
  | nil : TypedFuns E [] []
  | cons {Δ G d f} : TypedFuns E Δ G → TypedFunction Δ d f →
      E.lookup f.fd_name.stamp = some f →
      TypedFuns E ((f.fd_name, d.params.length) :: Δ) (d :: G)

theorem TypedFuns.find {E Δ G} (h : TypedFuns E Δ G) {x g k} (known : callee Δ x = some (g, k)) :
    ∃ Δ' H d f, find G x = some (d, d :: H) ∧ TypedFuns E Δ' H ∧ TypedFunction Δ' d f ∧
      TypedFuns E ((f.fd_name, d.params.length) :: Δ') (d :: H) ∧
      E.lookup g.stamp = some f := by
  induction h with
  | nil => simp [callee] at known
  | @cons Δ G d f rest typed stored ih =>
      have named : f.fd_name.name = d.name := by obtain ⟨_, named, _⟩ := typed; exact named
      by_cases hx : d.name = x
      · simp [callee, named, hx] at known
        obtain ⟨rfl, _⟩ := known
        exact ⟨Δ, G, d, f, by simp [Functions.find, hx], rest, typed, .cons rest typed stored, stored⟩
      · have tail : callee Δ x = some (g, k) := by simpa [callee, named, hx] using known
        obtain ⟨Δ', H, e, f', found, a, b, c, s⟩ := ih tail
        exact ⟨Δ', H, e, f', by simp [Functions.find, hx, found], a, b, c, s⟩

/-- Calls agree at each budget. The proof is by induction on the budget
    alone, which also covers recursive functions. -/
theorem TypedFuns.calls {E Δ G} (h : TypedFuns E Δ G) (n : Nat) :
    Calls Δ (invoke n G) (CSemantics.Calls.call E n) := by
  induction n generalizing Δ G with
  | zero => intro x g k _ vs; rfl
  | succ n ih =>
      intro x g k known vs
      obtain ⟨Δ', H, d, f, found, _, typed, scope, stored⟩ := h.find known
      simp only [invoke, CSemantics.Calls.call, found, stored]
      exact typed.run_eq (ih scope) n vs

private theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {a b}
    (distinct : (l.map Prod.fst).Nodup) (inside : (a, b) ∈ l) : l.lookup a = some b := by
  induction l with
  | nil => contradiction
  | cons p l ih =>
      obtain ⟨c, d⟩ := p
      simp only [List.map_cons, List.nodup_cons] at distinct
      rcases List.mem_cons.mp inside with eq | mem
      · cases eq; simp
      · have ne : a ≠ c := by
          rintro rfl
          exact distinct.1 (List.mem_map_of_mem (f := Prod.fst) mem)
        rw [List.lookup_cons, beq_eq_false_iff_ne.mpr ne]
        exact ih distinct.2 mem

/-- After all definitions have been read, every function is in scope and
    main is the only function with its name. -/
theorem TypedUnit.entry {ss Δ ds p} (h : TypedUnit ss Δ ds p) {E : CSemantics.Calls.Funs}
    (distinct : (E.map Prod.fst).Nodup) (inside : ∀ x ∈ functions p, x ∈ E)
    (names : ∀ d ∈ ds, d.name ≠ "main") {G} (scope : TypedFuns E Δ G) :
    ∃ Δ' ts q, TypedFuns E Δ' (ds.reverse ++ G) ∧ targetBody q = some ts ∧
      TypedBlock Δ' false .empty [] (expandDecls ss) ts ∧
      CSemantics.findMain p = CSemantics.findMain q := by
  induction h generalizing G with
  | main ht typed => exact ⟨_, _, _, scope, ht, typed, rfl⟩
  | @define Δ d ds f p k typed _ ih =>
      have stored := lookup_mem distinct (inside (f.fd_name.stamp, f) (by simp [functions]))
      obtain ⟨Δ', ts, q, all, ht, body, entry⟩ := ih
        (fun x hx => inside x (by simp [functions, hx]))
        (fun e he => names e (List.mem_cons_of_mem _ he)) (.cons scope typed stored)
      refine ⟨Δ', ts, q, by simpa using all, ht, body, ?_⟩
      have named : f.fd_name.name = d.name := by obtain ⟨_, named, _⟩ := typed; exact named
      have other : f.fd_name.name ≠ "main" := named ▸ names d List.mem_cons_self
      rw [CSemantics.findMain, ← entry]
      cases CSemantics.findMain p <;> simp [other]

private def resultTyped : CSemantics.Loops.Flow → Option Int32
  | .returned v => some v
  | .normal _ => some I32.zero
  | _ => none

/-- The last statement of the body from Elab is the implicit return. -/
private def runEntry (φ : Oracle) (n : Nat) (p : C.program) : Option Int32 := do
  let [f] ← CSemantics.findMain p | none
  CSemantics.Calls.runFun φ n f []

private theorem runTarget {q ts} (h : targetBody q = some ts) (φ : Oracle) (n : Nat) :
    runEntry φ (n+2) q =
      ((CSemantics.TypedLoops.blockWith (CSemantics.Calls.run φ n) [] ts).map
        (CSemantics.ScopedLoops.leave []) >>= resultTyped) := by
  unfold targetBody at h
  split at h
  · cases h
    simp only [runEntry, CSemantics.findMain, bind, Option.bind_some, pure, beq_self_eq_true,
      ↓reduceIte, runFun_eq, CSemantics.Calls.enter, CSemantics.Calls.header,
      CSemantics.Calls.bindParams, CSemantics.Calls.run, List.foldlM_nil, guard]
    simp only [CSemantics.Calls.evalExp]
    change ((CSemantics.ScopedLoops.leave [] <$>
      CSemantics.TypedLoops.blockWith (CSemantics.Calls.run φ n) [] ts).bind _).bind _ = _
    cases CSemantics.TypedLoops.blockWith (CSemantics.Calls.run φ n) [] ts with
    | none => rfl
    | some x => cases x <;> rfl
  · contradiction

private theorem runTarget_low {q ts} (h : targetBody q = some ts) (φ : Oracle) (n : Nat)
    (low : n < 2) : runEntry φ n q = none := by
  unfold targetBody at h
  split at h
  · obtain _ | _ | n := n
    · rfl
    · rfl
    · omega
  · contradiction

private theorem result_eq {Γ s t} (h : Aligned false Γ (close [] s) t) :
    (s >>= result) = (t >>= resultTyped) := by
  rcases s with _ | (_ | _ | _ | _) <;> cases h <;> rfl

private theorem names_ne {ds : List Function} (h : Distinct ds) : ∀ d ∈ ds, d.name ≠ "main" := by
  intro d hd eq
  have first := h.1
  rw [List.nodup_cons] at first
  exact first.1 (eq ▸ List.mem_map_of_mem hd)

private theorem unit_distinct {src ds ss} (h : sourceUnit src = some (ds, ss)) :
    Distinct ds := by
  unfold sourceUnit at h
  obtain ⟨⟨fs, body⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · cases h; assumption
  · contradiction

/-- Elaboration keeps every observation of a checked unit, at every
    budget. No property of the elaborator itself is assumed. -/
theorem TypedProgram.eval_eq {src p} (h : TypedProgram src p) (n : Nat) :
    evalProgram n src = CSemantics.Calls.runProgram n p := by
  obtain ⟨unit, typed, distinct⟩ := h
  obtain ⟨Δ, ts, q, scope, ht, body, entry⟩ := typed.entry distinct (fun _ h => h)
    (names_ne (unit_distinct unit)) .nil
  have start : CSemantics.Calls.runProgram n p =
      runEntry (CSemantics.Calls.call (functions p) n) n q := by
    rw [CSemantics.Calls.runProgram, runEntry, entry]
    cases CSemantics.findMain q with
    | none => rfl
    | some fs => rcases fs with _ | ⟨_, _ | _⟩ <;> rfl
  rw [start]
  obtain _ | _ | n := n
  · rw [runTarget_low ht _ _ (by omega)]; rfl
  · rw [runTarget_low ht _ _ (by omega)]; rfl
  rw [runTarget ht, evalProgram, unit]
  rw [List.append_nil] at scope
  exact result_eq (body.preserve (scope.calls (n+2)) n MatchStore.empty)

/-- An accepted pair of trees has a typing derivation and the same result,
    or the same lack of a result, at each budget. -/
theorem validate_sound {src p} (ok : validate src p = true) :
    TypedProgram src p ∧ ∀ n, evalProgram n src = CSemantics.Calls.runProgram n p := by
  have h := validate_typed ok
  exact ⟨h, h.eval_eq⟩

theorem validate_run {src p n v} (ok : validate src p = true)
    (run : evalProgram n src = some v) : CSemantics.Calls.runProgram n p = some v :=
  ((validate_sound ok).2 n).symm.trans run

/-- A source derivation exists exactly if the typed program returns the
    same value at some budget. -/
theorem validate_terminates_iff {src p v} (ok : validate src p = true) :
    Terminates src v ↔ ∃ n, CSemantics.Calls.runProgram n p = some v := by
  rw [terminates_iff]
  exact exists_congr fun n => by rw [(validate_sound ok).2 n]

theorem validate_eventually_iff {src p v} (ok : validate src p = true) :
    Terminates src v ↔ ∃ n, ∀ m, n ≤ m → CSemantics.Calls.runProgram m p = some v := by
  constructor
  · intro h
    obtain ⟨n, r⟩ := terminates_iff.mp h
    exact ⟨n, fun _ le => validate_run ok (evalProgram_mono r le)⟩
  · rintro ⟨n, r⟩
    exact (validate_terminates_iff ok).mpr ⟨n, r n (Nat.le_refl _)⟩

/-- Two trees of one source text can differ in their locations. If both are
    checked against one typed program, they have the same observations. -/
theorem validate_transport {src₁ src₂ p} (a : validate src₁ p = true)
    (b : validate src₂ p = true) (n : Nat) : evalProgram n src₁ = evalProgram n src₂ :=
  ((validate_sound a).2 n).trans ((validate_sound b).2 n).symm

theorem validate_termination_transport {a b p v} (ha : validate a p = true)
    (hb : validate b p = true) : Terminates a v ↔ Terminates b v :=
  (validate_terminates_iff ha).trans (validate_terminates_iff hb).symm

/-- Run the actual elaborator and its diagnostic checkpoint, check the
    result, and evaluate the typed program within the budget. -/
def checkedElab (n : Nat) (src : List definition) (initial : Elab.ElabState)
    (ds : Diagnostics.DiagState) : Option (C.program × Int32) := do
  let .ok ((p, _), ds') := Diagnostics.Diag.run (StateT.run (Elab.elab_file src) initial) ds
    | none
  let .ok _ := Diagnostics.Diag.run Diagnostics.check_errors ds' | none
  guard (validate src p)
  let v ← CSemantics.Calls.runProgram n p
  return (p, v)

theorem checkedElab_sound {n src initial ds p v}
    (ok : checkedElab n src initial ds = some (p, v)) :
    (∃ final ds' ds'',
      Diagnostics.Diag.run (StateT.run (Elab.elab_file src) initial) ds = .ok ((p, final), ds') ∧
      Diagnostics.Diag.run Diagnostics.check_errors ds' = .ok ((), ds'')) ∧
    TypedProgram src p ∧ evalProgram n src = some v ∧ Terminates src v ∧
    CSemantics.Calls.runProgram n p = some v := by
  unfold checkedElab at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  simp [guard, Option.bind_eq_some_iff] at ok
  rcases ok with ⟨valid, val, rfl⟩
  rcases validate_sound valid with ⟨typed, he⟩
  exact ⟨⟨_, _, _, by assumption, by assumption⟩, typed, (he n).trans val,
    terminates_iff.mpr ⟨n, (he n).trans val⟩, val⟩

end LCC.Cparser.ElabProof.Functions
