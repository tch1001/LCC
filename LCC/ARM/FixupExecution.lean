/- Bit-level semantics of the actual register-copy instructions emitted
   at ABI boundaries. Each D register aliases the corresponding pair of
   single-precision S registers. -/
import LCC.ARM.FixupProof

namespace LCC.ARM.Asmexpand
open Asm

def irNumber : Ireg → Nat
  | .IR0 => 0 | .IR1 => 1 | .IR2 => 2 | .IR3 => 3
  | .IR4 => 4 | .IR5 => 5 | .IR6 => 6 | .IR7 => 7
  | .IR8 => 8 | .IR9 => 9 | .IR10 => 10 | .IR11 => 11
  | .IR12 => 12 | .IR13 => 13 | .IR14 => 14

def frNumber : Freg → Nat
  | .FR0 => 0 | .FR1 => 1 | .FR2 => 2 | .FR3 => 3
  | .FR4 => 4 | .FR5 => 5 | .FR6 => 6 | .FR7 => 7
  | .FR8 => 8 | .FR9 => 9 | .FR10 => 10 | .FR11 => 11
  | .FR12 => 12 | .FR13 => 13 | .FR14 => 14 | .FR15 => 15

def srNumber : Sreg → Nat
  | .SR0 => 0 | .SR1 => 1 | .SR2 => 2 | .SR3 => 3
  | .SR4 => 4 | .SR5 => 5 | .SR6 => 6 | .SR7 => 7
  | .SR8 => 8 | .SR9 => 9 | .SR10 => 10 | .SR11 => 11
  | .SR12 => 12 | .SR13 => 13 | .SR14 => 14 | .SR15 => 15
  | .SR16 => 16 | .SR17 => 17 | .SR18 => 18 | .SR19 => 19
  | .SR20 => 20 | .SR21 => 21 | .SR22 => 22 | .SR23 => 23
  | .SR24 => 24 | .SR25 => 25 | .SR26 => 26 | .SR27 => 27
  | .SR28 => 28 | .SR29 => 29 | .SR30 => 30 | .SR31 => 31

abbrev Lanes := Nat → Int32

def sLane (s : Sreg) := 16 + srNumber s
def dLane (f : Freg) := 16 + 2 * frNumber f

def writeLane (r : Lanes) (d s : Nat) : Lanes :=
  fun k => if k = d then r s else r k

def writePair (r : Lanes) (d d' s s' : Nat) : Lanes :=
  fun k => if k = d then r s else if k = d' then r s' else r k

def runMove (r : Lanes) : Instruction → Option Lanes
  | .Pfcpyd d s => some (writePair r (dLane d) (dLane d+1) (dLane s) (dLane s+1))
  | .Pfcpy_sf d s => some (writeLane r (sLane d) (dLane s))
  | .Pfcpy_fs d s => some (writeLane r (dLane d) (sLane s))
  | .Pfcpy_if d s => some (writeLane r (irNumber d) (dLane s))
  | .Pfcpy_fi d s => some (writeLane r (dLane d) (irNumber s))
  | .Pfcpy_iif lo hi s =>
    some (writePair r (irNumber lo) (irNumber hi) (dLane s) (dLane s+1))
  | .Pfcpy_fii d lo hi =>
    some (writePair r (dLane d) (dLane d+1) (irNumber lo) (irNumber hi))
  | _ => none

def runMoves (r : Lanes) (code : Code) := code.foldlM runMove r

private theorem core_number {i : Nat} (h : i < 4) : irNumber (coreReg i) = i := by
  exact (by decide : ∀ i : Fin 4, irNumber (coreReg i.val) = i.val) ⟨i,h⟩

private theorem d_number {i : Nat} (h : i < 8) : dLane (fpReg i) = 16 + 2*i := by
  exact (by decide : ∀ i : Fin 8, dLane (fpReg i.val) = 16 + 2*i.val) ⟨i,h⟩

private theorem s_number {i : Nat} (h : i < 16) : sLane (singleReg i) = 16 + i := by
  exact (by decide : ∀ i : Fin 16, sLane (singleReg i.val) = 16 + i.val) ⟨i,h⟩

def Copy.src (a : Copy) : Direction → Nat → Nat
  | .outgoing => a.internal
  | .incoming => a.external

def Copy.dst (a : Copy) : Direction → Nat → Nat
  | .outgoing => a.external
  | .incoming => a.internal

def Copies (dir : Direction) (xs : List Copy) (r t : Lanes) : Prop :=
  (∀ a ∈ xs, ∀ i, i < a.width → t (a.dst dir i) = r (a.src dir i)) ∧
  (∀ k, (∀ a ∈ xs, ∀ i, i < a.width → k ≠ a.dst dir i) → t k = r k)

private theorem one (r : Lanes) {a : Copy} {dir} (hw : a.width = 1)
    (he : runMoves r (a.emit dir) =
      some (writeLane r (a.dst dir 0) (a.src dir 0))) :
    ∃ t, runMoves r (a.emit dir) = some t ∧ Copies dir [a] r t := by
  refine ⟨_, he, ?_, ?_⟩
  · simp [hw, writeLane]
  · intro k hk
    exact if_neg (hk _ (by simp) 0 (by omega))

private theorem two (r : Lanes) {a : Copy} {dir} (hw : a.width = 2)
    (hd : a.dst dir 1 ≠ a.dst dir 0)
    (he : runMoves r (a.emit dir) = some (writePair r
      (a.dst dir 0) (a.dst dir 1) (a.src dir 0) (a.src dir 1))) :
    ∃ t, runMoves r (a.emit dir) = some t ∧ Copies dir [a] r t := by
  refine ⟨_, he, ?_, ?_⟩
  · intro b hb i hi
    obtain rfl := List.mem_singleton.mp hb
    rcases (by omega : i = 0 ∨ i = 1) with rfl|rfl <;> simp [writePair, hd]
  · intro k hk
    simp [writePair, hk a (by simp) 0 (by omega), hk a (by simp) 1 (by omega)]

private theorem no_move (r : Lanes) {a : Copy} {dir} (he : a.emit dir = [])
    (hs : ∀ i, a.dst dir i = a.src dir i) :
    ∃ t, runMoves r (a.emit dir) = some t ∧ Copies dir [a] r t := by
  exact ⟨r, by rw [he]; rfl, by simp [Copies, hs]⟩

set_option maxHeartbeats 800000 in
theorem Copy.emit_correct {a : Copy} (ha : a.valid) (dir : Direction) (r : Lanes) :
    ∃ t, runMoves r (a.emit dir) = some t ∧ Copies dir [a] r t := by
  cases a with
  | single f s =>
    by_cases e : 2*f = s
    · apply no_move _ (by simp [emit, e])
      cases dir <;> simp [dst, src, internal, external, e]
    apply one _ rfl
    cases dir <;> simp [emit, e, runMoves, runMove, dst, src, internal, external,
      d_number ha.1, s_number ha.2]
  | double f d =>
    by_cases e : f = d
    · apply no_move _ (by simp [emit, e])
      cases dir <;> simp [dst, src, internal, external, e]
    apply two _ rfl
    · cases dir <;> simp [dst, internal, external]
    cases dir <;> simp [emit, e, runMoves, runMove, dst, src, internal, external,
      d_number ha.1, d_number ha.2]
  | coreSingle i =>
    apply one _ rfl
    have hi : i < 4 := ha
    cases dir <;> simp [emit, runMoves, runMove, dst, src, internal, external,
      core_number hi, d_number (show i < 8 by omega)]
  | coreDouble big i =>
    apply two _ rfl
    · cases big <;> cases dir <;> simp [dst, internal, external]
    have hi : i+1 < 4 := ha.1
    cases big <;> cases dir <;> simp [emit, runMoves, runMove, dst, src, internal, external,
      core_number hi, core_number (show i < 4 by omega), d_number (show i < 8 by omega)]

private theorem append_moves {r s t : Lanes} {xs ys : Code}
    (hx : runMoves r xs = some s) (hy : runMoves s ys = some t) :
    runMoves r (xs ++ ys) = some t := by
  unfold runMoves at *
  rw [List.foldlM_append, hx]
  exact hy

private theorem Copies.compose {r s t : Lanes} {xs ys zs : List Copy} {dir}
    (hx : Copies dir xs r s) (hy : Copies dir ys s t)
    (hs : ∀ a ∈ xs, ∀ b ∈ ys, ∀ i, i < a.width → ∀ j, j < b.width →
      a.dst dir i ≠ b.dst dir j ∧ b.src dir j ≠ a.dst dir i)
    (hm : ∀ a, a ∈ zs ↔ a ∈ xs ∨ a ∈ ys) : Copies dir zs r t := by
  constructor
  · intro a ha i hi
    rcases (hm a).mp ha with h | h
    · exact (hy.2 _ (fun b hb j hj => (hs a h b hb i hi j hj).1)).trans (hx.1 a h i hi)
    · exact (hy.1 a h i hi).trans (hx.2 _ (fun b hb j hj => (hs b hb a h j hj i hi).2))
  · intro k hk
    exact (hy.2 k (fun a ha => hk a ((hm a).mpr (.inr ha)))).trans
      (hx.2 k (fun a ha => hk a ((hm a).mpr (.inl ha))))

theorem Ordered.all_valid {xs : List Copy} (h : Ordered xs) : ∀ a ∈ xs, a.valid := by
  induction h with
  | nil => intro a h; cases h
  | cons hv _ _ ih =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hv
    · exact ih b hb

/-- Copies from core registers overwrite no core register. -/
theorem core_apart {a b : Copy} (hb : b.core = true) (hv : b.valid) {i j : Nat}
    (hj : j < b.width) : b.external j ≠ a.internal i := by
  have l : b.external j < 4 := by
    cases b with
    | single | double => cases hb
    | coreSingle k =>
      have : k < 4 := hv
      have : j < 1 := hj
      change k + j < 4; omega
    | coreDouble big k =>
      have : k + 1 < 4 := hv.1
      have : j < 2 := hj
      cases big <;> simp [Copy.external] <;> omega
  have g : 16 ≤ a.internal i := by cases a <;> simp [Copy.internal] <;> omega
  omega

private theorem emit_forward {xs : List Copy} (ho : Ordered xs) {dir : Direction}
    (hd : dir = .outgoing ∨ xs.all Copy.core = true) (r : Lanes) :
    ∃ t, runMoves r (xs.flatMap (Copy.emit dir)) = some t ∧ Copies dir xs r t := by
  induction ho generalizing r with
  | nil => exact ⟨r, rfl, by simp [Copies]⟩
  | @cons a xs ha hs tail ih =>
    obtain ⟨s, h1, hc⟩ := Copy.emit_correct ha dir r
    obtain ⟨t, h2, ht⟩ := ih (hd.imp_right fun h => by simp at h; simpa using h.2) s
    refine ⟨t, by simpa using append_moves h1 h2, hc.compose ht ?_ (by simp)⟩
    intro c hc' b hb i hi j hj
    obtain rfl := List.mem_singleton.mp hc'
    have h := hs b hb i hi j hj
    cases dir with
    | outgoing => exact ⟨h.2.1, h.2.2.symm⟩
    | incoming =>
      refine ⟨h.1, fun e => ?_⟩
      have hd := hd.resolve_left nofun
      simp only [List.all_cons, Bool.and_eq_true, List.all_eq_true] at hd
      exact core_apart (hd.2 b hb) (tail.all_valid b hb) hj e

private theorem emit_backward {xs : List Copy} (ho : Ordered xs) (r : Lanes) :
    ∃ t, runMoves r (xs.reverse.flatMap (Copy.emit .incoming)) = some t ∧ Copies .incoming xs r t := by
  induction ho generalizing r with
  | nil => exact ⟨r, rfl, by simp [Copies]⟩
  | @cons a xs ha hs _ ih =>
    obtain ⟨s, h1, ht⟩ := ih r
    obtain ⟨t, h2, hc⟩ := Copy.emit_correct ha .incoming s
    refine ⟨t, ?_, ht.compose hc ?_ (by simp [or_comm])⟩
    · simpa using append_moves h1 h2
    intro b hb c hc' j hj i hi
    obtain rfl := List.mem_singleton.mp hc'
    exact ⟨(hs b hb i hi j hj).1.symm, (hs b hb i hi j hj).2.2⟩

theorem emit_correct {xs : List Copy} (ho : Ordered xs) (dir : Direction) (r : Lanes) :
    ∃ t, runMoves r (emitCopies dir xs) = some t ∧ Copies dir xs r t := by
  unfold emitCopies
  split
  next h => obtain rfl := h.1; exact emit_backward ho r
  next h =>
    refine emit_forward ho ?_ r
    cases dir with
    | outgoing => exact .inl rfl
    | incoming => exact .inr (by simpa using h)

theorem arguments_correct (cfg : Config) (sg : Signature) (dir : Direction) (r : Lanes) :
    ∃ t, runMoves r (fixup_arguments cfg dir sg) = some t ∧
      Copies dir (argumentCopies cfg sg) r t :=
  emit_correct (argument_ordered cfg sg) dir r

theorem results_correct (cfg : Config) (sg : Signature) (dir : Direction) (r : Lanes) :
    ∃ t, runMoves r (fixup_result cfg dir sg) = some t ∧
      Copies dir (resultCopies cfg sg) r t :=
  emit_correct (result_ordered cfg sg) dir r

/-- Arbitrary 32-bit payloads, including the high and low parts of a NaN,
    survive packing for a call and unpacking on entry to a callee. -/
theorem call_roundtrip (cfg : Config) (sg : Signature) (r : Lanes) :
    ∃ s t, runMoves r (fixup_arguments cfg .outgoing sg) = some s ∧
      runMoves s (fixup_arguments cfg .incoming sg) = some t ∧
      ∀ a ∈ argumentCopies cfg sg, ∀ i, i < a.width → t (a.internal i) = r (a.internal i) := by
  obtain ⟨s, h1, ho⟩ := arguments_correct cfg sg .outgoing r
  obtain ⟨t, h2, hi⟩ := arguments_correct cfg sg .incoming s
  exact ⟨s,t,h1,h2,fun a ha i h => (hi.1 a ha i h).trans (ho.1 a ha i h)⟩

end LCC.ARM.Asmexpand
