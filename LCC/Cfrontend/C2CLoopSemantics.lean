/-
  Finite evaluation of structured loops in the typed C tree. Fuel bounds
  derivation height. Exhaustion, an unsupported path or an undefined
  expression gives none and never supplies evidence of termination.
-/
import LCC.Cparser.CSemantics

namespace LCC.Cparser.CSemantics.Loops

inductive Flow where
  | normal (ρ : Store)
  | broken (ρ : Store)
  | continued (ρ : Store)
  | returned (v : Int32)
  deriving Repr, DecidableEq

def liftOutcome : Outcome → Flow
  | .normal ρ => .normal ρ
  | .returned v => .returned v

def sequence (o : Flow) (k : Store → Option Flow) : Option Flow :=
  match o with
  | .normal ρ => k ρ
  | x => some x

/-- A loop handles its own breaks and continues. A return bypasses
    the rest of the loop, including the increment of a for loop. -/
def repeatFrom (o : Flow) (k : Store → Option Flow) : Option Flow :=
  match o with
  | .normal ρ | .continued ρ => k ρ
  | .broken ρ => some (.normal ρ)
  | .returned v => some (.returned v)

def test (ρ : Store) (a : C.exp) : Option Bool :=
  (evalExp (read ρ) a).map (· != I32.zero)

/-- The initialization and increment clauses in normalized for loops
    are expression statements or skips. -/
def action (ρ : Store) (s : C.stmt) : Option Store := do
  let .normal σ ← evalStmt ρ s | none
  return σ

def run : Nat → Store → C.stmt → Option Flow
  | 0, _, _ => none
  | n+1, ρ, s =>
    match s with
    | .mk .Sbreak _ => some (.broken ρ)
    | .mk .Scontinue _ => some (.continued ρ)
    | .mk (.Sseq s t) _ => do
        sequence (← run n ρ s) (fun σ => run n σ t)
    | .mk (.Sif a t f) _ => do
        if ← test ρ a then run n ρ t else run n ρ f
    | .mk (.Swhile a b) _ => do
        if ← test ρ a then repeatFrom (← run n ρ b) (fun σ => run n σ s)
        else return .normal ρ
    | .mk (.Sdowhile b a) _ => do
        repeatFrom (← run n ρ b) fun σ => do
          if ← test σ a then run n σ s else return .normal σ
    | .mk (.Sfor i a j b) loc => do
        let σ ← action ρ i
        if ← test σ a then
          repeatFrom (← run n σ b) fun τ => do
            let τ' ← action τ j
            run n τ' (.mk (.Sfor (.mk .Sskip loc) a j b) loc)
        else return .normal σ
    | _ => (evalStmt ρ s).map liftOutcome

def runMain (n : Nat) (f : C.fundef) : Option Int32 := do
  guard (f.fd_name.name == "main" && f.fd_storage == .Storage_default &&
    !f.fd_inline && f.fd_attrib.isEmpty && f.fd_params.isEmpty && !f.fd_vararg)
  let .TInt .IInt [] := f.fd_ret | none
  let ρ ← f.fd_locals.foldlM enterLocal []
  let .returned v ← run n ρ f.fd_body | none
  return v

def runProgram (n : Nat) (p : C.program) : Option Int32 := do
  let [f] ← findMain p | none
  runMain n f

/-- Every defined evaluation in the existing source semantics is
    preserved for sufficiently high fuel. -/
theorem run_extends {ρ : Store} {s : C.stmt} {o : Outcome}
    (h : evalStmt ρ s = some o) :
    ∃ k, ∀ n ≥ k, run n ρ s = some (liftOutcome o) := by
  cases heq : s
  rw [heq] at h
  rename_i desc loc
  cases hd : desc
  all_goals rw [hd] at h
  all_goals try
    refine ⟨1, ?_⟩
    rintro (_ | n) hn
    · omega
    exact congrArg (Option.map liftOutcome) h
  all_goals rw [evalStmt] at h <;> try simp
  all_goals try contradiction
  case Sif a t f =>
    simp only [bind, Option.bind_eq_some_iff] at h
    obtain ⟨v, hv, h⟩ := h
    by_cases hv' : v = I32.zero
    · simp [hv'] at h
      obtain ⟨k, hk⟩ := run_extends h
      refine ⟨k+1, ?_⟩
      rintro (_ | n) hn
      · omega
      simp [run, test, hv, hv', hk n (by omega)]
    · simp [hv'] at h
      obtain ⟨k, hk⟩ := run_extends h
      refine ⟨k+1, ?_⟩
      rintro (_ | n) hn
      · omega
      simp [run, test, hv, hv', hk n (by omega)]
  case Sseq s t =>
    cases ho : evalStmt ρ s <;> rw [ho] at h
    · contradiction
    obtain ⟨k, hk⟩ := run_extends ho
    rename_i a
    cases a with
    | returned v =>
      cases h
      refine ⟨k+1, ?_⟩
      rintro (_ | n) hn
      · omega
      rw [run, hk n (by omega)]
      rfl
    | normal σ =>
      change evalStmt σ t = some o at h
      obtain ⟨j, hj⟩ := run_extends h
      refine ⟨max k j + 1, ?_⟩
      rintro (_ | n) hn
      · omega
      rw [run, hk n (by omega)]
      exact hj n (by omega)
termination_by sizeOf s
decreasing_by all_goals subst s; rw [hd]; simp_wf; omega

theorem runMain_extends {f : C.fundef} {r : Int32} (h : evalMain f = some r) :
    ∃ k, ∀ n ≥ k, runMain n f = some r := by
  unfold evalMain at h
  unfold runMain
  cases hguard : (guard (f.fd_name.name == "main" && f.fd_storage == .Storage_default &&
    !f.fd_inline && f.fd_attrib.isEmpty && f.fd_params.isEmpty && !f.fd_vararg : Bool) :
      Option Unit) <;> simp only [hguard, bind, Option.bind_none, Option.bind_some] at h ⊢
  · contradiction
  split at h <;> try contradiction
  rename_i hty
  rw [hty]
  cases he : f.fd_locals.foldlM enterLocal [] <;>
    simp only [he, Option.bind_none, Option.bind_some] at h ⊢
  · contradiction
  rename_i ρ
  cases ho : evalStmt ρ f.fd_body <;> rw [ho] at h
  · contradiction
  rename_i o
  cases o
  · contradiction
  cases h
  obtain ⟨k, hk⟩ := run_extends ho
  refine ⟨k, ?_⟩
  intro n hn
  rw [hk n hn]
  rfl

theorem runProgram_extends {p : C.program} {r : Int32} (h : evalProgram p = some r) :
    ∃ k, ∀ n ≥ k, runProgram n p = some r := by
  unfold evalProgram at h
  unfold runProgram
  cases hf : findMain p <;> rw [hf] at h
  · contradiction
  rename_i fs
  match fs with
  | [] => contradiction
  | _ :: _ :: _ => contradiction
  | [_] => exact runMain_extends h

end LCC.Cparser.CSemantics.Loops
