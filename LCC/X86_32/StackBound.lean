/-
  LCC — Lean C Compiler
  Exact stack requirement of the generated straight-line leaf code. The
  bounded interpreter checks capacity at every step, including entry and
  the state before popping the return address.
-/
import LCC.X86_32.Decode

namespace LCC.X86_32

def grow : Insn → Nat
  | .sub8 => 2
  | _ => 0

def shrink : Insn → Nat
  | .add8 => 2
  | _ => 0

/-- Extra slots at the highest point relative to entry. Saturating
    subtraction includes the initial state in the maximum. -/
def peakWords : Code → Nat
  | [] => 0
  | i :: c => peakWords c + grow i - shrink i

set_option maxHeartbeats 1000000 in
theorem step_length {s s' : State} {i : Insn} (h : step s i = some s') :
    s'.stack.length + shrink i = s.stack.length + grow i := by
  cases i <;> simp only [step, bind, Bind.bind, Option.bind, pure, Pure.pure] at h
  all_goals
    repeat' first | dsimp only at h | split at h | contradiction
  all_goals
    obtain rfl := Option.some.inj h
    simp_all [grow, shrink, arithmetic_stack]

def execBounded (bytes : Nat) : Code → State → Option State
  | [], s => if 4*s.stack.length ≤ bytes then some s else none
  | i :: c, s =>
    if 4*s.stack.length ≤ bytes then (step s i).bind (execBounded bytes c) else none

/-- The static calculation is both necessary and sufficient for every
    successful execution, including states with undefined stack cells. -/
theorem execBounded_iff (bytes : Nat) (c : Code) (s r : State) :
    execBounded bytes c s = some r ↔
    exec c s = some r ∧ 4 * (s.stack.length + peakWords c) ≤ bytes := by
  induction c generalizing s with
  | nil =>
    rw [execBounded, exec, peakWords, Nat.add_zero]
    split <;> simp_all
    rintro rfl
    assumption
  | cons i c ih =>
    rw [execBounded, exec, peakWords]
    split
    · cases h : step s i with
      | none => simp
      | some t =>
        have hl := step_length h
        simp only [Option.bind_some, ih]
        exact and_congr_right fun _ => by omega
    · simp only [reduceCtorEq, false_iff, not_and]
      intro _
      omega

def Function.frameBytes (f : Function) (s : State) : Nat :=
  4 * (s.stack.length + peakWords f.body)

def Function.runBounded (f : Function) (bytes : Nat) (s : State) :
    Option (Int32 × State) := do
  let s' ← execBounded bytes f.body s
  let some ra :: rest := s'.stack | none
  return (ra, { s' with stack := rest })

theorem Function.runBounded_iff (f : Function) (bytes : Nat) (s : State) (ra : Int32) (r : State) :
    f.runBounded bytes s = some (ra, r) ↔
      f.run s = some (ra, r) ∧ f.frameBytes s ≤ bytes := by
  unfold runBounded run frameBytes
  constructor
  · intro h
    obtain ⟨t, hex, hout⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨he, hl⟩ := (execBounded_iff _ _ _ _).mp hex
    exact ⟨Option.bind_eq_some_iff.mpr ⟨t, he, hout⟩, hl⟩
  · rintro ⟨h, hl⟩
    obtain ⟨t, he, hout⟩ := Option.bind_eq_some_iff.mp h
    exact Option.bind_eq_some_iff.mpr ⟨t, (execBounded_iff _ _ _ _).mpr ⟨he, hl⟩, hout⟩

/-- At the computed bound a compiled leaf returns the Cminor result.
    Below it no state can return successfully. -/
theorem compile_bounded [ExternalCalls] {f : Cminor.Function} {g : Function}
    (h : compile f = some g) (ge : Cminor.genv) (m : Mem) (k : Cminor.Cont)
    (args : List Scalar) (ha : args.map Scalar.typ = proj_sig_args f.fn_sig)
    (s : State) (ra : Int32) (tail : Stack) (hs : s.stack = initStack args ra tail) :
    ∃ (v : Scalar) (mid : Cminor.State) (m' : Mem) (s' : State),
      Cminor.Step ge (.Callstate (.Internal f) (args.map Scalar.val) k m) E0 mid ∧
      Cminor.Step ge mid E0 (.Returnstate v.val (Cminor.call_cont k) m') ∧
      v.typ = proj_sig_res f.fn_sig ∧ returned s' v ∧
      s'.stack = (pack args).map some ++ tail ∧
      ∀ bytes, g.runBounded bytes s = if g.frameBytes s ≤ bytes then some (ra, s') else none := by
  obtain ⟨v, mid, m', s', hc, hr, ht, hex, hs', hv⟩ := compile_correct h ge m k args ha s ra tail hs
  refine ⟨v, mid, m', s', hc, hr, ht, hv, hs', ?_⟩
  intro bytes
  split
  · exact (g.runBounded_iff _ _ _ _).mpr ⟨hex, by assumption⟩
  · cases hres : g.runBounded bytes s with
    | none => rfl
    | some p =>
      obtain ⟨pc, r⟩ := p
      have hl := ((g.runBounded_iff _ _ _ _).mp hres).2
      contradiction

end LCC.X86_32
