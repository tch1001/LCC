/-
  LCC — Lean C Compiler
  A static depth analysis and an invariant for every executed prefix of
  generated IA32 leaf code. Temporary stores and releases must stay below
  the incoming frame, even when the frame contains undefined words.
-/
import LCC.X86_32.StackBound

namespace LCC.X86_32

/-- Depth counts temporary words below the incoming frame. All stores
    in this subset target the topmost eight-byte temporary. -/
def depthStep : Insn → Nat → Option Nat
  | .sub8, d => some (d+2)
  | .add8, d+2 => some d
  | .add8, _ => none
  | .storeA, d | .storeD, d | .storeS, d | .storeF, d =>
    if 2 ≤ d then some d else none
  | _, d => some d

def depth : Code → Nat → Option Nat
  | [], d => some d
  | i :: c, d => (depthStep i d).bind (depth c)

theorem depth_append {a : Code} {d e : Nat} (h : depth a d = some e) (b : Code) :
    depth (a ++ b) d = depth b e := by
  induction a generalizing d with
  | nil => obtain rfl := Option.some.inj h; rfl
  | cons i a ih =>
    rw [depth] at h
    obtain ⟨f, hi, ha⟩ := Option.bind_eq_some_iff.mp h
    rw [List.cons_append, depth, hi]
    exact ih ha

set_option maxHeartbeats 1000000 in
theorem step_suffix {i : Insn} {s s' : State} {d e : Nat}
    (hs : step s i = some s') (hd : depthStep i d = some e) :
    s'.stack.drop e = s.stack.drop d := by
  cases i <;> simp only [step, bind, Bind.bind, Option.bind, pure, Pure.pure] at hs
  all_goals
    repeat' first | dsimp only at hs | split at hs | contradiction
  all_goals
    obtain rfl := Option.some.inj hs
    simp only [depthStep] at hd
    try split at hd <;> try contradiction
  all_goals
    obtain rfl := Option.some.inj hd
    first
    | rfl
    | (simp only [arithmetic_stack]; done)
    | have hz : 2 ≤ d := by assumption
      obtain ⟨n, rfl⟩ : ∃ n, d = n+2 := ⟨d-2, by omega⟩
      simp_all
    | simp_all

private theorem depthStep_effect {i : Insn} {d e : Nat} (h : depthStep i d = some e) :
    e + shrink i = d + grow i := by
  cases i <;> simp [depthStep, grow, shrink] at h ⊢
  all_goals
    try split at h <;> try contradiction
    all_goals simp_all

/-- The incoming suffix remains intact at *every* prefix boundary.
    The number of words below it never exceeds the static peak. -/
theorem prefix_suffix {pre rest : Code} {d e : Nat} {s r : State}
    (hd : depth (pre ++ rest) d = some e) (he : exec pre s = some r) :
    ∃ n, depth pre d = some n ∧ n ≤ d + peakWords (pre ++ rest) ∧
      r.stack.drop n = s.stack.drop d := by
  induction pre generalizing d s with
  | nil =>
    obtain rfl := Option.some.inj he
    exact ⟨_, rfl, by omega, rfl⟩
  | cons i pre ih =>
    rw [List.cons_append, depth] at hd
    rw [exec] at he
    obtain ⟨d', hstep, hd⟩ := Option.bind_eq_some_iff.mp hd
    obtain ⟨s', hs, he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨n, hn, hb, htail⟩ := ih hd he
    refine ⟨n, by rw [depth, hstep]; exact hn, ?_, htail.trans (step_suffix hs hstep)⟩
    rw [List.cons_append, peakWords]
    have heffect := depthStep_effect hstep
    omega

private theorem depth_argument {ids : List Ident} {ts : List Typ} {n : Nat}
    {x : Ident} {t : Typ} {c : Code}
    (h : argument x ids ts n = some (t, c)) (d : Nat) : depth c d = some d := by
  induction ids generalizing ts n with
  | nil => simp [argument] at h
  | cons id ids ih =>
    cases ts with
    | nil => simp [argument] at h
    | cons ty ts =>
      rw [argument] at h
      split at h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        cases ty <;> rfl
      · exact ih h

private theorem depth_literal (v : Scalar) (d : Nat) : depth (literal v) d = some d := by
  cases v <;> simp [literal, depth, depthStep]

private theorem depth_spill (t : Typ) (d : Nat) : depth (spill t) d = some (d+2) := by
  cases t <;> simp [spill, depth, depthStep]

private theorem depth_finish (t : Typ) (d : Nat) : depth (finish t) d = some d := by
  cases t <;> simp [finish, depth, depthStep]

private theorem depth_convert {op : Cminor.UnaryOperation} {src dst : Typ} {c : Code}
    (h : convert op = some (src, dst, c)) (d : Nat) : depth c d = some d := by
  cases op <;> simp [convert] at h
  all_goals obtain ⟨rfl, rfl, rfl⟩ := h; rfl

private theorem depth_binary {op : Cminor.BinaryOperation} {t : Typ} {c : Code}
    (h : binary op = some (t, c)) (d : Nat) : depth c (d+2) = some d := by
  unfold binary at h
  split at h
  all_goals
    first
    | obtain ⟨i, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      cases i <;> rfl
    | obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rename_i c
      cases c <;> rfl
    | obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      simp [splitOp, splitMul, depth, depthStep]

theorem lower_depth {ids : List Ident} {ts : List Typ} {n : Nat} {e : Cminor.Expr}
    {t : Typ} {c : Code} (h : lower ids ts n e = some (t, c)) (d : Nat) :
    depth c d = some d := by
  induction e generalizing n t c d with
  | Evar x => rw [lower] at h; exact depth_argument h d
  | Eload => contradiction
  | Econst k =>
    rw [lower] at h
    obtain ⟨v, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact depth_literal _ _
  | Eunop op a ih =>
    rw [lower] at h
    obtain ⟨⟨src, dst, insns⟩, hi, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨ta, ca⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h <;> try contradiction
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    rw [depth_append (ih ha d)]
    exact depth_convert hi d
  | Ebinop op a b iha ihb =>
    rw [lower] at h
    obtain ⟨⟨ty, insns⟩, hi, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨tb, cb⟩, hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨ta, ca⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h <;> try contradiction
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    rw [depth_append (ihb hb d), depth_append (depth_spill _ d),
      depth_append (iha ha (d+2))]
    exact depth_binary hi d

theorem compile_depth {f : Cminor.Function} {g : Function} (h : compile f = some g) :
    depth g.body 0 = some 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, hl, hb⟩ := compile_spec h
  rw [hb, depth_append (lower_depth hl 0)]
  exact depth_finish _ _

theorem compile_suffix {f : Cminor.Function} {g : Function} (h : compile f = some g)
    {pre rest : Code} (hc : g.body = pre ++ rest) {s r : State} (he : exec pre s = some r) :
    ∃ n, n ≤ peakWords g.body ∧ r.stack.drop n = s.stack := by
  have hd := compile_depth h
  rw [hc] at hd ⊢
  obtain ⟨n, _, hb, hs⟩ := prefix_suffix hd he
  exact ⟨n, by simpa using hb, by simpa using hs⟩

end LCC.X86_32
