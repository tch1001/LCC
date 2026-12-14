/-
  Stability of finite typed-C evaluation. Raising the budget cannot
  change a defined result, even on inputs outside the direct grammar.
-/
import LCC.Cfrontend.C2CLoopSemantics

namespace LCC.Cparser.CSemantics.Loops

private theorem sequence_increase {f g : Store → Option Flow} {w o : Flow}
    (h : sequence w f = some o)
    (step : ∀ ρ, f ρ = some o → g ρ = some o) : sequence w g = some o := by
  cases w <;> first | exact h | exact step _ h

private theorem repeat_increase {f g : Store → Option Flow} {w o : Flow}
    (h : repeatFrom w f = some o)
    (step : ∀ ρ, f ρ = some o → g ρ = some o) : repeatFrom w g = some o := by
  cases w <;> first | exact h | exact step _ h

variable {n m : Nat}

/-- A finite run fixes both its control outcome and its complete local store.
    In particular, exhausting a smaller budget cannot produce another run. -/
theorem run_increase {ρ : Store} {s : C.stmt} {o : Flow}
    (h : run n ρ s = some o) (bound : n ≤ m) : run m ρ s = some o := by
  induction n generalizing m ρ s o with
  | zero => contradiction
  | succ n ih =>
    cases m
    · omega
    rename_i m
    have smaller := Nat.le_of_succ_le_succ bound
    rcases s with ⟨d, loc⟩
    cases d <;> try exact h
    all_goals rw [run] at h ⊢
    case Sseq =>
      obtain ⟨w, hw, tail⟩ := Option.bind_eq_some_iff.mp h
      refine Option.bind_eq_some_iff.mpr ⟨w, ih hw smaller, sequence_increase tail ?_⟩
      exact fun _ he => ih he smaller
    case Sif =>
      obtain ⟨b, hb, tail⟩ := Option.bind_eq_some_iff.mp h
      refine Option.bind_eq_some_iff.mpr ⟨b, hb, ?_⟩
      cases b <;> exact ih tail smaller
    case Swhile =>
      obtain ⟨b, hb, tail⟩ := Option.bind_eq_some_iff.mp h
      refine Option.bind_eq_some_iff.mpr ⟨b, hb, ?_⟩
      cases b
      · exact tail
      obtain ⟨w, hw, tail⟩ := Option.bind_eq_some_iff.mp tail
      refine Option.bind_eq_some_iff.mpr ⟨w, ih hw smaller, repeat_increase tail ?_⟩
      exact fun _ he => ih he smaller
    case Sdowhile =>
      obtain ⟨w, hw, tail⟩ := Option.bind_eq_some_iff.mp h
      refine Option.bind_eq_some_iff.mpr ⟨w, ih hw smaller, repeat_increase tail ?_⟩
      intro σ he
      obtain ⟨b, hb, tail⟩ := Option.bind_eq_some_iff.mp he
      refine Option.bind_eq_some_iff.mpr ⟨b, hb, ?_⟩
      cases b
      · exact tail
      · exact ih tail smaller
    case Sfor =>
      obtain ⟨σ, init, tail⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨b, hb, tail⟩ := Option.bind_eq_some_iff.mp tail
      refine Option.bind_eq_some_iff.mpr ⟨σ, init, Option.bind_eq_some_iff.mpr ⟨b, hb, ?_⟩⟩
      cases b
      · exact tail
      obtain ⟨w, hw, tail⟩ := Option.bind_eq_some_iff.mp tail
      refine Option.bind_eq_some_iff.mpr ⟨w, ih hw smaller, repeat_increase tail ?_⟩
      intro τ he
      obtain ⟨σ', step, tail⟩ := Option.bind_eq_some_iff.mp he
      exact Option.bind_eq_some_iff.mpr ⟨σ', step, ih tail smaller⟩

theorem runMain_increase {f : C.fundef} {r : Int32}
    (h : runMain n f = some r) (bound : n ≤ m) : runMain m f = some r := by
  unfold runMain at h ⊢
  obtain ⟨u, guard, h⟩ := Option.bind_eq_some_iff.mp h
  refine Option.bind_eq_some_iff.mpr ⟨u, guard, ?_⟩
  split at h <;> try contradiction
  obtain ⟨ρ, enter, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨o, ho, finish⟩ := Option.bind_eq_some_iff.mp h
  exact Option.bind_eq_some_iff.mpr ⟨ρ, enter,
    Option.bind_eq_some_iff.mpr ⟨o, run_increase ho bound, finish⟩⟩

theorem runProgram_increase {p : C.program} {r : Int32}
    (h : runProgram n p = some r) (bound : n ≤ m) : runProgram m p = some r := by
  unfold runProgram at h ⊢
  obtain ⟨fs, found, h⟩ := Option.bind_eq_some_iff.mp h
  refine Option.bind_eq_some_iff.mpr ⟨fs, found, ?_⟩
  match fs with
  | [] => contradiction
  | _ :: _ :: _ => contradiction
  | [_] => exact runMain_increase h bound

/-- A finite return independent of the chosen evaluation budget. -/
def Returns (p : C.program) (r : Int32) : Prop := ∃ n, runProgram n p = some r

variable {p : C.program} {r v : Int32}

theorem Returns.unique (h : Returns p r) (h' : Returns p v) : r = v := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨m, hm⟩ := h'
  exact Option.some.inj ((runProgram_increase hn (Nat.le_max_left n m)).symm.trans
    (runProgram_increase hm (Nat.le_max_right n m)))

theorem returns_iff :
    Returns p r ↔ ∃ k, ∀ n ≥ k, runProgram n p = some r := by
  constructor
  · rintro ⟨n, h⟩
    exact ⟨n, fun _ => runProgram_increase h⟩
  · rintro ⟨n, h⟩
    exact ⟨n, h n (Nat.le_refl _)⟩

theorem Returns.of_eval (h : evalProgram p = some r) : Returns p r :=
  returns_iff.mpr (runProgram_extends h)

end LCC.Cparser.CSemantics.Loops
