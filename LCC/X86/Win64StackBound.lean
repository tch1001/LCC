/-
  LCC — Lean C Compiler
  Win64 stack usage including shadow space and any extra arguments.
  The prologue writes to caller-reserved words without moving RSP.
-/
import LCC.X86.Win64Decode
import LCC.X86_32.StackSafety

namespace LCC.X86_64.Win64
open X86_32 (Stack State Scalar)

private theorem putPair_length (v : Int64) (n : Nat) (s r : Stack)
    (h : putPair v n s = some r) : r.length = s.length := by
  induction n generalizing s r with
  | zero =>
    match s with
    | [] | [_] => contradiction
    | _ :: _ :: _ =>
      rw [putPair] at h
      obtain rfl := Option.some.inj h
      rfl
  | succ n ih =>
    cases s with
    | nil => contradiction
    | cons x xs =>
      rw [putPair] at h
      obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.mp h
      simp [ih xs ys hy]

private theorem store_length (regs : Registers) (s r : Stack) (i : Asm.Instruction)
    (h : store regs s i = some r) : r.length = s.length := by
  unfold store at h
  split at h <;> try contradiction
  all_goals
    obtain ⟨n, _, hh⟩ := Option.bind_eq_some_iff.mp h
    exact putPair_length _ _ _ _ hh

theorem prologue_length (regs : Registers) (code : Asm.code) (s r : Stack)
    (h : prologue regs code s = some r) : r.length = s.length := by
  induction code generalizing s with
  | nil => obtain rfl := Option.some.inj h; rfl
  | cons i is ih =>
    rw [prologue] at h
    obtain ⟨t, hs, he⟩ := Option.bind_eq_some_iff.mp h
    exact (ih t he).trans (store_length regs s t i hs)

def Function.frameBytes (f : Function) (s : State) : Nat :=
  4 * (s.stack.length + X86_32.peakWords f.body)

def Function.runBounded (g : Function) (bytes : Nat) (regs : Registers) (s : State) :
    Option (Int64 × Val × Stack) := do
  let stack ← prologue regs g.stores s.stack
  let finished ← X86_32.execBounded bytes g.body { s with stack }
  let some lo :: some hi :: rest := finished.stack | none
  return (I64.ofwords hi lo, result (proj_sig_res g.signature) finished, rest)

theorem Function.runBounded_iff (g : Function) (bytes : Nat) (regs : Registers)
    (s : State) (r : Int64 × Val × Stack) :
    g.runBounded bytes regs s = some r ↔
      g.run regs s = some r ∧ g.frameBytes s ≤ bytes := by
  unfold runBounded run frameBytes
  constructor
  · intro h
    obtain ⟨stack, hs, he⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t, hx, hout⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨hex, hl⟩ := (X86_32.execBounded_iff _ _ _ _).mp hx
    refine ⟨Option.bind_eq_some_iff.mpr ⟨_, hs, Option.bind_eq_some_iff.mpr ⟨_, hex, hout⟩⟩, ?_⟩
    rw [← prologue_length _ _ _ _ hs]
    exact hl
  · rintro ⟨h, hl⟩
    obtain ⟨stack, hs, he⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t, hx, hout⟩ := Option.bind_eq_some_iff.mp he
    rw [← prologue_length _ _ _ _ hs] at hl
    exact Option.bind_eq_some_iff.mpr ⟨_, hs, Option.bind_eq_some_iff.mpr
      ⟨_, (X86_32.execBounded_iff _ _ _ _).mpr ⟨hx, hl⟩, hout⟩⟩

theorem compile_bounded [ExternalCalls] {f : Cminor.Function} {g : Function}
    (h : X86.ScalarLeaf.win64 f = some g) (ge : Cminor.genv) (m : Mem) (k : Cminor.Cont)
    (args : List Scalar) (ha : args.map Scalar.typ = proj_sig_args f.fn_sig)
    (regs : Registers) (s : State) (pads : List Int32) (ra : Int64) (shadow tail : Stack)
    (hi : incoming regs 0 4 args pads) (hsh : shadow.length = 8)
    (hs : s.stack = entryStack args pads ra shadow tail) :
    ∃ (v : Val) (m' : Mem),
      Smallstep.Plus Cminor.Step ge (.Callstate (.Internal f) (args.map Scalar.val) k m) E0
        (.Returnstate v (Cminor.call_cont k) m') ∧
      ∀ bytes, g.runBounded bytes regs s = if g.frameBytes s ≤ bytes then
        some (ra, v, words args pads ++ (shadow.drop (2*args.length) ++ tail)) else none := by
  obtain ⟨v, m', hc, hr⟩ := run_correct h ge m k args ha regs s pads ra shadow tail hi hsh hs
  refine ⟨v, m', hc, ?_⟩
  intro bytes
  split
  · exact (g.runBounded_iff _ _ _ _).mpr ⟨hr, by assumption⟩
  · cases hres : g.runBounded bytes regs s with
    | none => rfl
    | some p =>
      have hl := ((g.runBounded_iff _ _ _ _).mp hres).2
      contradiction

/-- The prologue may change the reserved argument slots. From then on,
    every executed prefix of the compiled body preserves the complete
    post-homing frame and only uses the statically bounded prefix. -/
theorem compile_suffix {f : Cminor.Function} {g : Function} (h : compile f = some g)
    {pre rest : X86_32.Code} (hc : g.body = pre ++ rest) {s r : State}
    (he : X86_32.exec pre s = some r) :
    ∃ n, n ≤ X86_32.peakWords g.body ∧ r.stack.drop n = s.stack := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hl⟩ := compile_spec h
  have hd := X86_32.lower_depth hl 0
  rw [hc] at hd ⊢
  obtain ⟨n, _, hb, hs⟩ := X86_32.prefix_suffix hd he
  exact ⟨n, by simpa using hb, by simpa using hs⟩

end LCC.X86_64.Win64
