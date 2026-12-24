/- Runs of small pieces of machine code that work on registers only: the
   library functions for 64-bit integers. -/
import LCC.ARM.Machine.State
import LCC.ARM.Machine.Stubs

namespace LCC.ARM.A32

variable {t : Target} {Z : Zones} {l xs ys : List Item} {base : Address} {s s' s₁ s₂ : MState} {n m k : Nat}

/-- `n` steps in the words `l`, which are at address `base`. -/
inductive Walk (t : Target) (Z : Zones) (l : List Item) (base : Address) : Nat → MState → MState → Prop where
  | done (s : MState) : Walk t Z l base 0 s s
  | step {s s₁ s₂ : MState} {c : BitVec 4} {i : Inst} {n : Nat} (k : Nat) (hpc : s.pc = base + BitVec.ofNat 32 (4 * k))
      (hi : l[k]? = some (.inst c i)) (hc : c ≠ 15) (he : perform t c i s = some s₁)
      (quiet : Quiet Z i s s₁) (tail : Walk t Z l base n s₁ s₂) : Walk t Z l base (n + 1) s s₂

theorem Walk.trans (h : Walk t Z l base n s s₁) (h' : Walk t Z l base m s₁ s₂) : Walk t Z l base (n + m) s s₂ := by
  induction h with
  | done => simpa using h'
  | @step _ _ _ c i n k hpc hi hc he quiet tail ih => rw [Nat.add_right_comm]; exact .step k hpc hi hc he quiet (ih h')

/-- Instructions that work on registers and go on with the next one. -/
def simple : Inst → Bool
  | .mem .. | .half .. | .fmem .. | .branch .. | .jump .. => false
  | _ => true

/-- One item after the other. -/
def evals (t : Target) : List Item → MState → Option MState
  | [], s => some s
  | .inst c i :: l, s => (perform t c i s).bind (evals t l)
  | .data _ :: _, _ => none

theorem simple_exec {i : Inst} (h : simple i = true) (e : exec t i s = some s') : s'.mem = s.mem ∧ s'.pc = s.pc + 4 ∧ loads i s = none := by
  cases i with
  | mem | half | fmem | branch | jump => contradiction
  | alu op fl n d o =>
    obtain ⟨b, -, e⟩ := Option.bind_eq_some_iff.mp e
    dsimp only at e
    split at e <;> try contradiction
    split at e <;> cases e <;> exact ⟨rfl, rfl, rfl⟩
  | cmp neg n o =>
    obtain ⟨b, -, e⟩ := Option.bind_eq_some_iff.mp e
    cases e; exact ⟨rfl, rfl, rfl⟩
  | mul op a b c d =>
    simp only [exec] at e
    split at e <;> try contradiction
    split at e <;> (try split at e) <;> cases e <;> exact ⟨rfl, rfl, rfl⟩
  | fp1 op double d m =>
    cases e
    refine ⟨?_, ?_, rfl⟩ <;> cases op <;> cases double <;> rfl
  | fp2 op double n d m => cases e; refine ⟨?_, ?_, rfl⟩ <;> cases double <;> rfl
  | fmovs d m =>
    cases e
    refine ⟨?_, ?_, rfl⟩ <;> simp only [MState.putS] <;> split <;> rfl
  | core toCore f r =>
    simp only [exec] at e
    split at e <;> cases e
    refine ⟨?_, ?_, rfl⟩ <;> cases toCore <;> simp only [MState.putS, MState.setR, if_true, Bool.false_eq_true, if_false] <;>
      first | rfl | (split <;> rfl)
  | core2 toCore a b m =>
    simp only [exec] at e
    split at e <;> cases e
    refine ⟨?_, ?_, rfl⟩ <;> cases toCore <;> rfl
  | fcmpz | fmovd | fflags => cases e; exact ⟨rfl, rfl, rfl⟩
  | wide | div | unary | sbfx =>
    simp only [exec] at e
    split at e <;> cases e <;> exact ⟨rfl, rfl, rfl⟩

/-- Items for `evals`. -/
def simpleItem : Item → Bool
  | .inst c i => simple i && c != 15
  | .data _ => false

theorem Walk.evals {xs : List Item} (h : A32.evals t xs s = some s') (ok : xs.all simpleItem = true) (k : Nat)
    (pc : s.pc = base + BitVec.ofNat 32 (4 * k)) (words : ∀ j x, xs[j]? = some x → l[k + j]? = some x) :
    Walk t Z l base xs.length s s' ∧ s'.mem = s.mem ∧ s'.pc = base + BitVec.ofNat 32 (4 * (k + xs.length)) := by
  induction xs generalizing s k with
  | nil => cases h; exact ⟨.done _, rfl, pc⟩
  | cons x xs ih =>
    cases x with
    | data => contradiction
    | inst c i =>
      obtain ⟨s₁, he, h⟩ := Option.bind_eq_some_iff.mp h
      simp only [List.all_cons, Bool.and_eq_true, simpleItem, bne_iff_ne, ne_eq] at ok
      have one : s₁.mem = s.mem ∧ s₁.pc = s.pc + 4 ∧ loads i s = none ∨ s₁.mem = s.mem ∧ s₁.pc = s.pc + 4 := by
        unfold perform at he
        split at he
        · exact .inl (simple_exec ok.1.1 he)
        · cases he; exact .inr ⟨rfl, rfl⟩
      have mem : s₁.mem = s.mem := by rcases one with h | h <;> exact h.1
      have pc₁ : s₁.pc = s.pc + 4 := by rcases one with h | h <;> first | exact h.2.1 | exact h.2
      have quiet : loads i s = none := by
        have := ok.1.1
        cases i <;> first | rfl | contradiction
      have next : s₁.pc = base + BitVec.ofNat 32 (4 * (k + 1)) := by
        rw [pc₁, pc, BitVec.add_assoc, show 4 * (k + 1) = 4 * k + 4 from rfl, BitVec.ofNat_add]; rfl
      obtain ⟨walk, mem', pc'⟩ := ih h ok.2 (k + 1) next fun j x hx => by
        rw [show k + 1 + j = k + (j + 1) by omega]; exact words (j + 1) x hx
      refine ⟨.step k pc (words 0 _ rfl) ok.1.2 he ⟨fun a _ => congrFun mem a, .none quiet⟩ walk, mem'.trans mem, ?_⟩
      rw [pc', List.length_cons, show k + 1 + xs.length = k + (xs.length + 1) by omega]

/-- The words `l` lead from `s` to a state with `Q`. -/
def After (t : Target) (l : List Item) (s : MState) (Q : MState → Prop) : Prop := ∃ s', evals t l s = some s' ∧ Q s'

variable {Q : MState → Prop}

theorem After.nil : After t [] s Q ↔ Q s := by simp [After, evals]

theorem After.cons {c : BitVec 4} {i : Inst} : After t (.inst c i :: l) s Q ↔ ∃ s₁, perform t c i s = some s₁ ∧ After t l s₁ Q := by
  unfold After
  rw [evals]
  cases h : perform t c i s <;> simp

theorem perform_fourteen (i : Inst) (s : MState) : perform t 14 i s = exec t i s := by
  rw [perform, always_holds, if_pos rfl]

theorem After.append : After t (xs ++ ys) s Q ↔ After t xs s fun s' => After t ys s' Q := by
  unfold After
  induction xs generalizing s with
  | nil => simp [evals]
  | cons x xs ih =>
    cases x with
    | data => simp [evals]
    | inst c i => cases h : perform t c i s <;> simp [evals, h, ih]

theorem After.imp {Q' : MState → Prop} (h : After t l s Q) (sub : ∀ s, Q s → Q' s) : After t l s Q' :=
  let ⟨s', e, q⟩ := h; ⟨s', e, sub _ q⟩

theorem After.always {i : Inst} : After t (A32.always i :: l) s Q ↔ ∃ s₁, exec t i s = some s₁ ∧ After t l s₁ Q := by
  rw [A32.always, After.cons, perform_fourteen]

theorem upd_at {A B : Type} [DecidableEq A] (f : A → B) (a : A) (b : B) (a' : A) : upd f a b a' = if a' = a then b else f a' := rfl

theorem addWithCarry_sub (x y : BitVec 32) : (addWithCarry x (~~~y) true).1 = x - y := by
  simp only [addWithCarry]
  rw [BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add, BitVec.add_assoc]; rfl

theorem addWithCarry_rsb (x y : BitVec 32) : (addWithCarry (~~~x) y true).1 = y - x := by
  rw [← addWithCarry_sub]; simp only [addWithCarry]; rw [BitVec.add_comm (~~~x)]

theorem addWithCarry_add (x y : BitVec 32) : (addWithCarry x y false).1 = x + y := by simp [addWithCarry]

theorem holds_hs (f : Flags) : holds 2#4 f = f.c := by
  simp only [holds, show parts 3 1 (2 : BitVec 4) = (1, 0) by decide]; rfl
theorem holds_ne (f : Flags) : holds 1#4 f = !f.z := by
  simp only [holds, show parts 3 1 (1 : BitVec 4) = (0, 1) by decide]; rfl

/-- A conditional move. -/
theorem After.move {c : BitVec 4} {d : Reg} {o : Operand} {v : BitVec 32} (hd : d ≠ 15#4) (ho : operand s o = some v) :
    After t (.inst c (.alu .mov false 0#4 d o) :: l) s Q ↔ After t l (s.setR d (if holds c s.flags then v else s.x d)).next Q := by
  rw [After.cons]
  have : perform t c (.alu .mov false 0#4 d o) s = some (s.setR d (if holds c s.flags then v else s.x d)).next := by
    unfold perform
    split
    · simp only [exec, ho, alu, Option.bind_eq_bind, Option.bind_some]; exact if_neg (by simp [hd])
    · have same : upd s.x d (s.x d) = s.x := by funext r; simp only [upd]; split <;> simp [*]
      simp only [MState.setR, same]
  rw [this]
  simp

theorem After.move_reg {c : BitVec 4} {d m : Reg} (hd : d ≠ 15#4) (hm : m ≠ 15#4) :
    After t (.inst c (.alu .mov false 0#4 d (.shift m 0#2 0#5)) :: l) s Q ↔ After t l (s.setR d (if holds c s.flags then s.x m else s.x d)).next Q :=
  After.move hd (by simp [operand, MState.r, hm, shiftConst])

theorem After.move_shift {c : BitVec 4} {d m n : Reg} {ty : BitVec 2} (hd : d ≠ 15#4) (hm : m ≠ 15#4) (hn : n ≠ 15#4) :
    After t (.inst c (.alu .mov false 0#4 d (.shiftReg m ty n)) :: l) s Q ↔
      After t l (s.setR d (if holds c s.flags then shiftVar ty ((s.x n).setWidth 8).toNat (s.x m) else s.x d)).next Q :=
  After.move hd (if_neg (by rintro (h | h) <;> contradiction))

theorem carry (x y : BitVec 32) (c : Bool) : (addWithCarry x y c).2.c = decide (4294967296 ≤ x.toNat + y.toNat + c.toNat) := by
  have := x.isLt
  have := y.isLt
  cases c <;> simp only [addWithCarry, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofBool, Bool.toNat_true, Bool.toNat_false] <;>
    rw [Bool.eq_iff_iff] <;> simp only [bne_iff_ne, ne_eq, decide_eq_true_eq] <;> omega

open Lean.Parser.Tactic in
/-- Runs instructions on registers. -/
macro "execute" "[" l:simpLemma,* "]" : tactic => `(tactic|
  simp [$l,*, reg, After.move_reg, After.move_shift, After.always, After.nil, holds_hs, exec, operand, MState.r, alu, shiftVar, shiftConst, MState.setR,
    MState.setD, MState.next, ↓addWithCarry_sub, ↓addWithCarry_rsb, ↓addWithCarry_add, carry, upd_at])

/-! ## Functions that return -/

/-- What a function keeps by the calling convention: R4 to R11, the stack
    pointer, D8 to D15 and here also the memory. -/
structure Keeps (s s' : MState) : Prop where
  x : ∀ r : Reg, r ∈ [4, 5, 6, 7, 8, 9, 10, 11, 13] → s'.x r = s.x r
  d : ∀ r : Reg, 8 ≤ r.toNat → s'.d r = s.d r
  mem : s'.mem = s.mem

/-- The words `l`, wherever they are, return to the address in R14 after `n`
    steps. They keep what they must, and do `post`. -/
def Does (t : Target) (l : List Item) (n : Nat) (post : MState → MState → Prop) : Prop :=
  ∀ (Z : Zones) (s : MState), ∃ s', Walk t Z l s.pc n s s' ∧ s'.pc = s.x 14 ∧ Keeps s s' ∧ post s s'

theorem Does.straight {xs : List Item} {post : MState → MState → Prop} (ok : xs.all simpleItem = true)
    (h : ∀ s, After t xs s fun s' => s'.x 14 = s.x 14 ∧ (∀ r : Reg, r ∈ [4, 5, 6, 7, 8, 9, 10, 11, 13] → s'.x r = s.x r) ∧
      (∀ r : Reg, 8 ≤ r.toNat → s'.d r = s.d r) ∧ ∀ pc, post s { s' with pc }) :
    Does t (xs ++ [ret]) (xs.length + 1) post := by
  intro Z s
  obtain ⟨s', e, link, x, d, p⟩ := h s
  obtain ⟨walk, mem, pc⟩ := Walk.evals (Z := Z) (l := xs ++ [ret]) (base := s.pc) e ok 0 (by simp) fun j x hx => by
    have := (List.getElem?_eq_some_iff.mp hx).1
    rw [Nat.zero_add, List.getElem?_append_left this, hx]
  have here : (xs ++ [ret])[xs.length]? = some (.inst 14 (.jump false 14)) := by simp [ret, A32.always]
  have last : Walk t Z (xs ++ [ret]) s.pc 1 s' { s' with pc := s'.x 14 } :=
    .step (i := .jump false 14) xs.length (by simpa using pc) here (by decide) (perform_always rfl) ⟨fun _ _ => rfl, .none rfl⟩ (.done _)
  exact ⟨_, walk.trans last, link, ⟨x, d, mem⟩, p _⟩

end LCC.ARM.A32
