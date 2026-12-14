/-
  Whole-program loop translation validation, comparing symbolic computations.
  No evaluation result is examined by the validator.
-/
import LCC.Cparser.LoopSource
import LCC.Cparser.LoopTarget

namespace LCC.Cparser.LoopProof
open CSemantics CSemantics.Loops

def frame (f : C.fundef) : Option Store := do
  guard (f.fd_name.name == "main" && f.fd_storage == .Storage_default &&
    !f.fd_inline && f.fd_attrib.isEmpty && f.fd_params.isEmpty && !f.fd_vararg)
  let .TInt .IInt [] := f.fd_ret | none
  f.fd_locals.foldlM enterLocal []

def entry (p : C.program) : Option (Store × C.stmt) := do
  let [f] ← findMain p | none
  return (← frame f, f.fd_body)

theorem frame_read {f : C.fundef} {ρ : Store} (h : frame f = some ρ) :
    read ρ = read [] := by
  unfold frame guard at h
  split at h
  · simp only [bind, pure, Option.bind_some] at h
    split at h
    · exact locals_read h
    · contradiction
  · contradiction

theorem entry_read {p : C.program} {ρ : Store} {s : C.stmt}
    (h : entry p = some (ρ, s)) : read ρ = read [] := by
  unfold entry at h
  obtain ⟨fs, _, h⟩ := Option.bind_eq_some_iff.mp h
  match fs with
  | [f] =>
    obtain ⟨σ, hf, he⟩ := Option.bind_eq_some_iff.mp h
    cases he
    exact frame_read hf
  | [] | _ :: _ :: _ => contradiction

def observe (act : Store → C.stmt → Option Flow) (p : C.program) : Option Int32 := do
  let (ρ, s) ← entry p
  let .returned v ← act ρ s | none
  return v

theorem typed_observe (n : Nat) (p : C.program) :
    TypedLoops.runProgram n p = observe (TypedLoops.run n) p := by
  unfold observe entry TypedLoops.runProgram
  cases hx : findMain p with
  | none => rfl
  | some fs =>
    match fs with
    | [] | _ :: _ :: _ => rfl
    | [f] =>
      simp only [TypedLoops.runMain, frame, bind, Option.bind_some, pure]
      unfold guard
      split
      · simp only [pure, Option.bind_some]
        split <;> split <;> try contradiction
        · cases f.fd_locals.foldlM enterLocal [] <;> rfl
        · rfl
      · rfl

theorem target_observe (n : Nat) (p : C.program) :
    Loops.runProgram n p = observe (Loops.run n) p := by
  unfold observe entry Loops.runProgram
  cases hx : findMain p with
  | none => rfl
  | some fs =>
    match fs with
    | [] | _ :: _ :: _ => rfl
    | [f] =>
      simp only [Loops.runMain, frame, bind, Option.bind_some, pure]
      unfold guard
      split
      · simp only [pure, Option.bind_some]
        split <;> split <;> try contradiction
        · cases f.fd_locals.foldlM enterLocal [] <;> rfl
        · rfl
      · rfl

theorem observe_iff {act : Store → C.stmt → Option Flow} {p : C.program}
    {ρ : Store} {s : C.stmt} {v : Int32} (h : entry p = some (ρ, s)) :
    observe act p = some v ↔ act ρ s = some (.returned v) := by
  unfold observe
  rw [h]
  simp only [bind, Option.bind_some]
  cases he : act ρ s with
  | none => simp
  | some o => cases o <;> simp

private def arithmetic : C.binary_operator → Bool
  | .Oadd | .Osub | .Omul | .Odiv | .Omod | .Oand | .Oor | .Oxor | .Oshl | .Oshr
  | .Oeq | .One | .Olt | .Ogt | .Ole | .Oge | .Ologand | .Ologor | .Ocomma => true
  | _ => false

def Term.closed (ids : List Nat) : Term → Bool
  | .lit _ => true
  | .var i => ids.contains i
  | .un .Oplus a | .un .Ominus a | .un .Onot a | .un .Olognot a => a.closed ids
  | .bin op a b => arithmetic op && a.closed ids && b.closed ids
  | .cond a t f => a.closed ids && t.closed ids && f.closed ids
  | _ => false

def Act.closed (ids : List Nat) : Act → Bool
  | .invalid => false
  | .skip => true
  | .assign i a => ids.contains i && a.closed ids
  | .demand a => a.closed ids

/-- The static check also rules out unsupported subterms in untaken arms. -/
def Code.closed (ids : List Nat) : Code → Bool
  | .bad => false
  | .atom a => a.closed ids
  | .stop | .cont => true
  | .ret a => a.closed ids
  | .seq x y => x.closed ids && y.closed ids
  | .branch a t f => a.closed ids && t.closed ids && f.closed ids
  | .wh a b | .post b a => a.closed ids && b.closed ids
  | .loop i a j b => i.closed ids && a.closed ids && j.closed ids && b.closed ids

/-- Check both program headers, all source and target control constructs,
    every target write slot and equality of the complete symbolic trees. -/
def validate (p q : C.program) : Bool :=
  match entry p, entry q with
  | some (_, s), some (ρ, t) =>
    let code := lower s
    code.closed (slots ρ) && source s && target (slots ρ) t && decide (code = lower t)
  | _, _ => false

/-- Add a syntax-dependent allowance for block-to-sequence expansion.
    The allowance is independent of the number of loop iterations. -/
def targetFuel (p : C.program) (f : Nat) : Nat :=
  match entry p with
  | some (_, s) => extra s + f
  | none => f

theorem validate_bound {p q : C.program} {f : Nat} {v : Int32}
    (hc : validate p q) (h : TypedLoops.runProgram f p = some v) :
    ∀ n ≥ targetFuel p f, Loops.runProgram n q = some v := by
  unfold validate at hc
  split at hc
  · rename_i ρ s τ t hp hq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    rw [typed_observe, observe_iff hp] at h
    have he := source_bound hc.1.1.2 h
    rw [hc.2, entry_read hp, ← entry_read hq] at he
    rw [targetFuel, hp]
    intro n hn
    rw [target_observe, observe_iff hq]
    obtain ⟨o, hr, ho, _⟩ := target_realizes hc.1.2 (live_slots τ) (he n hn)
    cases o <;> try contradiction
    cases ho
    exact hr
  · contradiction

theorem validate_converges {p q : C.program} {f : Nat} {v : Int32}
    (hc : validate p q) (h : TypedLoops.runProgram f p = some v) :
    ∃ k, ∀ n ≥ k, Loops.runProgram n q = some v :=
  ⟨targetFuel p f, validate_bound hc h⟩

theorem validate_sound {p q : C.program} {f : Nat} {v : Int32}
    (hc : validate p q) (h : TypedLoops.runProgram f p = some v) :
    ∃ n, Loops.runProgram n q = some v := by
  obtain ⟨k, hk⟩ := validate_converges hc h
  exact ⟨k, hk k (Nat.le_refl _)⟩

end LCC.Cparser.LoopProof
