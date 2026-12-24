/- The register copies at the borders of a call, on values. Copying out and
   back restores every register that the convention covers and does not touch
   the registers outside of it. -/
import LCC.ARM.Flat
import LCC.ARM.FixupExecution

namespace LCC.ARM.Expanded
open Asm Asmexpand Preg

/-! ## Banks and lanes -/

@[simp] theorem word_word (v : Val) : word (word v) = word v := by cases v <;> rfl
@[simp] theorem word_lower (v : Val) : word (lower v) = lower v := by cases v <;> rfl
@[simp] theorem lower_lower (v : Val) : lower (lower v) = lower v := by cases v <;> rfl
@[simp] theorem word_vfp (v : Val) : word (vfp v) = vfp v := by cases v <;> rfl
@[simp] theorem upper_lower (v h : Val) : upper (lower v) h = word h := by cases v <;> rfl
@[simp] theorem word_upper (v h : Val) : word (upper v h) = upper v h := by
  cases v <;> first | rfl | exact word_word h

theorem lower_word {v : Val} (h : word v = v) : lower v = v := by cases v <;> first | rfl | cases h
theorem upper_word {v : Val} (h : word v = v) (o : Val) : upper v o = word o := by
  cases v <;> first | rfl | cases h

namespace Regs

@[simp] theorem word_get (r : Regs) (s : Freg × Bool) : word (r.get s) = r.get s := by
  unfold get; split <;> simp

theorem get_set (r : Regs) (s t : Freg × Bool) {v : Val} (h : word v = v) :
    (r.set s v).get t = if t = s then v else r.get t := by
  obtain ⟨f,b⟩ := s
  obtain ⟨g,c⟩ := t
  by_cases e : g = f
  · subst e
    cases b <;> cases c <;>
      simp [get,set,setOdd,lower_word h,upper_word h,h]
  · have ne : FR g ≠ FR f := fun x => e (by cases x; rfl)
    cases b <;> cases c <;> simp [get,set,setOdd,e,ne]

theorem set_rest (r : Regs) (f : Freg) (b : Bool) (v : Val) {p : Preg} (h : p ≠ FR f) :
    (r.set (f,b) v).rs p = r.rs p := by
  cases b <;> simp [set,h]

theorem set_odd (r : Regs) (f : Freg) (b : Bool) (v : Val) {g : Freg} (h : g ≠ f) :
    (r.set (f,b) v).odd g = r.odd g := by
  cases b <;> simp [set,setOdd,h]

end Regs

private theorem bank_single {s : Nat} (h : s < 16) : bank (singleReg s) = (fpReg (s/2), s%2 == 1) :=
  (by decide : ∀ i : Fin 16, bank (singleReg i.val) = (fpReg (i.val/2), i.val%2 == 1)) ⟨s,h⟩

theorem fpReg_injective {i k : Nat} (h : i < 8) (g : k < 8) (e : fpReg i = fpReg k) : i = k := by
  have := (by decide : ∀ i k : Fin 8, fpReg i.val = fpReg k.val → i = k) ⟨i,h⟩ ⟨k,g⟩ e
  exact Fin.mk.inj this

theorem coreReg_injective {i k : Nat} (h : i < 4) (g : k < 4) (e : coreReg i = coreReg k) : i = k := by
  have := (by decide : ∀ i k : Fin 4, coreReg i.val = coreReg k.val → i = k) ⟨i,h⟩ ⟨k,g⟩ e
  exact Fin.mk.inj this

/-- The S register of a lane. -/
def lane (f : Nat) (b : Bool) : Nat := 16 + 2*f + b.toNat

/-- `r'` agrees with `r` outside of the lanes in `D`. -/
structure Keep (D : Nat → Prop) (r r' : Regs) : Prop where
  core : ∀ i, i < 4 → ¬ D i → r'.rs (IR (coreReg i)) = r.rs (IR (coreReg i))
  half : ∀ f b, f < 8 → ¬ D (lane f b) → r'.get (fpReg f,b) = r.get (fpReg f,b)
  whole : ∀ f, f < 8 → ¬ D (lane f false) → ¬ D (lane f true) →
    r'.rs (FR (fpReg f)) = r.rs (FR (fpReg f))
  one : ∀ f x, f < 8 → ¬ D (lane f false) → r.rs (FR (fpReg f)) = Vsingle x →
    r'.rs (FR (fpReg f)) = Vsingle x
  rest : ∀ p, (∀ i, i < 4 → p ≠ IR (coreReg i)) → (∀ f, f < 8 → p ≠ FR (fpReg f)) → r'.rs p = r.rs p

namespace Keep

variable {D E : Nat → Prop} {r s t : Regs}

theorem refl (r : Regs) : Keep D r r :=
  ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ h => h, fun _ _ _ => rfl⟩

theorem trans (h : Keep D r s) (g : Keep D s t) : Keep D r t where
  core i l n := (g.core i l n).trans (h.core i l n)
  half f b l n := (g.half f b l n).trans (h.half f b l n)
  whole f l n n' := (g.whole f l n n').trans (h.whole f l n n')
  one f x l n e := g.one f x l n (h.one f x l n e)
  rest p a b := (g.rest p a b).trans (h.rest p a b)

theorem mono (h : Keep D r s) (sub : ∀ k, D k → E k) : Keep E r s where
  core i l n := h.core i l (fun d => n (sub _ d))
  half f b l n := h.half f b l (fun d => n (sub _ d))
  whole f l n n' := h.whole f l (fun d => n (sub _ d)) (fun d => n' (sub _ d))
  one f x l n e := h.one f x l (fun d => n (sub _ d)) e
  rest := h.rest

theorem writeCore (r : Regs) {i : Nat} (h : i < 4) (v : Val) :
    Keep (· = i) r ⟨Asm.set r.rs (IR (coreReg i)) v, r.odd⟩ where
  core k l n := set_other _ _ _ _ (fun e => n (coreReg_injective l h (Preg.IR.inj e)))
  half f b _ _ := by simp [Regs.get]
  whole f _ _ _ := by simp
  one f x _ _ e := by simpa using e
  rest p a _ := set_other _ _ _ _ (a i h)

theorem writeHalf (r : Regs) {f : Nat} (b : Bool) (h : f < 8) {v : Val} (hv : word v = v) :
    Keep (· = lane f b) r (r.set (fpReg f,b) v) where
  core k l n := r.set_rest _ _ _ (by simp)
  half g c l n := by
    rw [r.get_set _ _ hv, if_neg]
    intro e
    have e' := fpReg_injective l h (congrArg Prod.fst e)
    exact n (by rw [e', show c = b from congrArg Prod.snd e])
  whole g l n n' := by
    refine r.set_rest _ _ _ fun e => ?_
    have e' := fpReg_injective l h (Preg.FR.inj e)
    cases b
    · exact n (by rw [e'])
    · exact n' (by rw [e'])
  one g x l n e := by
    by_cases q : g = f
    · subst q
      cases b
      · exact (n rfl).elim
      · simp [Regs.set,e,lower,word]
    · rw [r.set_rest _ _ _ (fun e => q (fpReg_injective l h (Preg.FR.inj e)))]; exact e
  rest p _ a := r.set_rest _ _ _ (a f h)

theorem writeWhole (r : Regs) {f : Nat} (h : f < 8) (v o : Val) :
    Keep (fun k => k = lane f false ∨ k = lane f true) r
      ⟨Asm.set r.rs (FR (fpReg f)) v, (r.setOdd (fpReg f) o).odd⟩ := by
  have ne : ∀ {g b}, g < 8 → ¬ (lane g b = lane f false ∨ lane g b = lane f true) → fpReg g ≠ fpReg f := by
    intro g b l n e
    have e' := fpReg_injective l h e
    subst e'
    cases b <;> simp at n
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i _ _; simp
  · intro g b l n
    have := ne l n
    simp [Regs.get,Regs.setOdd,this]
  · intro g l n _
    have := ne l n
    simp [this]
  · intro g x l n e
    have := ne l n
    simpa [this] using e
  · intro p _ a
    exact set_other _ _ _ _ (a f h)

end Keep

/-! ## One copy -/

@[simp] theorem moves_nil (r : Regs) : moves [] r = r := rfl

theorem moves_append (x y : Code) (r : Regs) : moves (x ++ y) r = moves y (moves x r) :=
  List.foldl_append ..

private theorem moves_one {i : Instruction} {r r' : Regs} (h : r.move i = some r') :
    moves [i] r = r' := by simp [moves,h]

/-- The register of the convention before expansion. -/
def slot : Copy → Nat
  | .single f _ | .double f _ | .coreSingle f | .coreDouble _ f => f

/-- A value of the type of the copy is back in its register. -/
def Restored (a : Copy) (r r' : Regs) : Prop :=
  if a.width = 1 then ∀ x, r.rs (FR (fpReg (slot a))) = Vsingle x → r'.rs (FR (fpReg (slot a))) = Vsingle x
  else ∀ d, r.rs (FR (fpReg (slot a))) = Vfloat d → r'.rs (FR (fpReg (slot a))) = Vfloat d

/-- The external lanes of a copy hold what it wrote there. -/
def Holds (a : Copy) (r r' : Regs) : Prop :=
  (∀ i, i < a.width → a.external i < 4 →
    r'.rs (IR (coreReg (a.external i))) = r.rs (IR (coreReg (a.external i)))) ∧
  (∀ f b, f < 8 → (∃ i, i < a.width ∧ a.external i = lane f b) → r'.get (fpReg f,b) = r.get (fpReg f,b)) ∧
  (∀ f, f < 8 → (∃ i, i < a.width ∧ a.external i = lane f false) →
    (∃ i, i < a.width ∧ a.external i = lane f true) → r'.rs (FR (fpReg f)) = r.rs (FR (fpReg f))) ∧
  (a.real = false → ∀ x, r.rs (FR (fpReg (slot a))) = Vsingle x → r'.rs (FR (fpReg (slot a))) = Vsingle x)

/-- The lanes that a copy writes in a direction. -/
def Writes (a : Copy) (dir : Direction) (k : Nat) : Prop :=
  a.real = true ∧ ∃ j, j < a.width ∧ k = a.dst dir j

theorem copy_keep {a : Copy} (ha : a.valid) (dir : Direction) (r : Regs) :
    Keep (Writes a dir) r (moves (a.emit dir) r) := by
  cases a with
  | single f s =>
    obtain ⟨hf,hs⟩ := ha
    by_cases e : 2*f = s
    · simp only [Copy.emit,e,↓reduceIte,moves_nil]; exact .refl r
    have real : (Copy.single f s).real = true := by simp [Copy.real,e]
    cases dir with
    | outgoing =>
      simp only [Copy.emit,e,↓reduceIte]
      rw [moves_one (r' := r.set (bank (singleReg s)) (r.get (fpReg f,false))) rfl, bank_single hs]
      refine (Keep.writeHalf r _ (by omega) (r.word_get _)).mono ?_
      rintro k rfl
      refine ⟨real,0,by simp [Copy.width],?_⟩
      change 16 + 2*(s/2) + (s%2 == 1).toNat = 16 + s + 0
      rcases Nat.mod_two_eq_zero_or_one s with h|h <;> simp [h] <;> omega
    | incoming =>
      simp only [Copy.emit,e,↓reduceIte]
      rw [moves_one (r' := r.set (fpReg f,false) (r.get (bank (singleReg s)))) rfl]
      refine (Keep.writeHalf r _ hf (r.word_get _)).mono ?_
      rintro k rfl
      exact ⟨real,0,by simp [Copy.width],rfl⟩
  | double f d =>
    obtain ⟨hf,hd⟩ := ha
    by_cases e : f = d
    · simp only [Copy.emit,e,↓reduceIte,moves_nil]; exact .refl r
    have real : (Copy.double f d).real = true := by simp [Copy.real,e]
    cases dir with
    | outgoing =>
      simp only [Copy.emit,e,↓reduceIte]
      rw [moves_one rfl]
      refine (Keep.writeWhole r hd _ _).mono ?_
      rintro k (rfl|rfl)
      · exact ⟨real,0,by simp [Copy.width],rfl⟩
      · exact ⟨real,1,by simp [Copy.width],rfl⟩
    | incoming =>
      simp only [Copy.emit,e,↓reduceIte]
      rw [moves_one rfl]
      refine (Keep.writeWhole r hf _ _).mono ?_
      rintro k (rfl|rfl)
      · exact ⟨real,0,by simp [Copy.width],rfl⟩
      · exact ⟨real,1,by simp [Copy.width],rfl⟩
  | coreSingle i =>
    have hi : i < 4 := ha
    cases dir with
    | outgoing =>
      simp only [Copy.emit]
      rw [moves_one rfl]
      refine (Keep.writeCore r hi _).mono ?_
      rintro k rfl
      exact ⟨rfl,0,by simp [Copy.width],rfl⟩
    | incoming =>
      simp only [Copy.emit]
      rw [moves_one (r' := r.set (fpReg i,false) (vfp (r.rs (IR (coreReg i))))) rfl]
      refine (Keep.writeHalf r _ (by omega) (word_vfp _)).mono ?_
      rintro k rfl
      exact ⟨rfl,0,by simp [Copy.width],rfl⟩
  | coreDouble big i =>
    have hi : i+1 < 4 := ha.1
    cases dir with
    | outgoing =>
      simp only [Copy.emit]
      rw [moves_one rfl]
      have w := (Keep.writeCore r (i := if big then i+1 else i) (by split <;> omega)
        (core (r.get (fpReg i,false))))
      have w' := (Keep.writeCore ⟨Asm.set r.rs (IR (coreReg (if big then i+1 else i)))
        (core (r.get (fpReg i,false))), r.odd⟩ (i := if big then i else i+1) (by split <;> omega)
        (core (r.get (fpReg i,true))))
      refine (w.mono ?_).trans (w'.mono ?_)
      · rintro k rfl
        exact ⟨rfl,0,by cases big <;> simp [Copy.width],by cases big <;> rfl⟩
      · rintro k rfl
        exact ⟨rfl,1,by cases big <;> simp [Copy.width],by cases big <;> rfl⟩
    | incoming =>
      simp only [Copy.emit]
      rw [moves_one rfl]
      refine (Keep.writeWhole r (by omega) _ _).mono ?_
      rintro k (rfl|rfl)
      · exact ⟨rfl,0,by cases big <;> simp [Copy.width],by cases big <;> rfl⟩
      · exact ⟨rfl,1,by cases big <;> simp [Copy.width],by cases big <;> rfl⟩

theorem copy_back {a : Copy} (ha : a.valid) {r s : Regs}
    (h : Holds a (moves (a.emit .outgoing) r) s) : Restored a r (moves (a.emit .incoming) s) := by
  obtain ⟨hc,hh,hw,hn⟩ := h
  cases a with
  | single f k =>
    obtain ⟨hf,hk⟩ := ha
    intro x hx
    change r.rs (FR (fpReg f)) = Vsingle x at hx
    change (moves _ s).rs (FR (fpReg f)) = Vsingle x
    by_cases e : 2*f = k
    · simp only [Copy.emit,e,↓reduceIte,moves_nil] at hn ⊢
      exact hn (by simp [Copy.real,e]) x hx
    simp only [Copy.emit,e,↓reduceIte] at hh ⊢
    rw [moves_one (r' := r.set (bank (singleReg k)) (r.get (fpReg f,false))) rfl] at hh
    rw [moves_one (r' := s.set (fpReg f,false) (s.get (bank (singleReg k)))) rfl]
    have g := hh (k/2) (k%2 == 1) (by omega) ⟨0,by simp [Copy.width],by
      change 16 + k + 0 = 16 + 2*(k/2) + (k%2 == 1).toNat
      rcases Nat.mod_two_eq_zero_or_one k with h|h <;> simp [h] <;> omega⟩
    rw [← bank_single hk, r.get_set _ _ (r.word_get _), if_pos rfl] at g
    simp only [Regs.set,Bool.false_eq_true,↓reduceIte,set_same]
    rw [g]
    simp [Regs.get,hx,lower,word]
  | double f d =>
    obtain ⟨hf,hd⟩ := ha
    intro x hx
    change r.rs (FR (fpReg f)) = Vfloat x at hx
    change (moves _ s).rs (FR (fpReg f)) = Vfloat x
    have g := hw d hd ⟨0,by simp [Copy.width],rfl⟩ ⟨1,by simp [Copy.width],rfl⟩
    by_cases e : f = d
    · simp only [Copy.emit,e,↓reduceIte,moves_nil] at g ⊢
      rw [g,← e]; exact hx
    simp only [Copy.emit,e,↓reduceIte] at g ⊢
    rw [moves_one rfl] at g ⊢
    simp only [set_same] at g ⊢
    exact g.trans hx
  | coreSingle i =>
    have hi : i < 4 := ha
    intro x hx
    change r.rs (FR (fpReg i)) = Vsingle x at hx
    change (moves _ s).rs (FR (fpReg i)) = Vsingle x
    have g := hc 0 (by simp [Copy.width]) hi
    change s.rs (IR (coreReg i)) = _ at g
    simp only [Copy.emit] at g ⊢
    rw [moves_one rfl] at g
    rw [moves_one (r' := s.set (fpReg i,false) (vfp (s.rs (IR (coreReg i))))) rfl]
    simp only [Regs.set,Bool.false_eq_true,↓reduceIte,set_same]
    have ge : s.rs (IR (coreReg i)) = core (r.get (fpReg i,false)) := g.trans (set_same ..)
    rw [ge]
    simp [Regs.get,hx,lower,word,core,vfp,Float32'.of_to_bits]
  | coreDouble big i =>
    have hi : i+1 < 4 := ha.1
    intro x hx
    change r.rs (FR (fpReg i)) = Vfloat x at hx
    change (moves _ s).rs (FR (fpReg i)) = Vfloat x
    let lo := if big then i+1 else i
    let hi' := if big then i else i+1
    have ne : IR (coreReg lo) ≠ IR (coreReg hi') := by
      intro e
      have := coreReg_injective (by unfold lo; split <;> omega) (by unfold hi'; split <;> omega) (Preg.IR.inj e)
      unfold lo hi' at this
      split at this <;> omega
    have g : s.rs (IR (coreReg lo)) = core (r.get (fpReg i,false)) := by
      have g := hc 0 (by cases big <;> simp [Copy.width]) (by cases big <;> simp [Copy.external] <;> omega)
      rw [show (Copy.coreDouble big i).external 0 = lo by cases big <;> rfl] at g
      simp only [Copy.emit] at g
      rw [moves_one rfl] at g
      refine g.trans ?_
      change Asm.set (Asm.set r.rs (IR (coreReg lo)) _) (IR (coreReg hi')) _ (IR (coreReg lo)) = _
      rw [set_other _ _ _ _ ne,set_same]
    have g' : s.rs (IR (coreReg hi')) = core (r.get (fpReg i,true)) := by
      have g := hc 1 (by cases big <;> simp [Copy.width]) (by cases big <;> simp [Copy.external] <;> omega)
      rw [show (Copy.coreDouble big i).external 1 = hi' by cases big <;> rfl] at g
      simp only [Copy.emit] at g
      rw [moves_one rfl] at g
      refine g.trans ?_
      change Asm.set (Asm.set r.rs (IR (coreReg lo)) _) (IR (coreReg hi')) _ (IR (coreReg hi')) = _
      rw [set_same]
    simp only [Copy.emit]
    rw [moves_one rfl]
    change Asm.set s.rs (FR (fpReg i)) (pair (s.rs (IR (coreReg lo))) (s.rs (IR (coreReg hi')))) _ = _
    rw [set_same,g,g']
    simp only [Regs.get,hx,lower,upper,core,pair,Bool.false_eq_true,↓reduceIte,Float32'.to_of_bits]
    congr 1
    rw [Float.from_words,I64.ofwords_recompose,Float.of_to_bits]

/-! ## All copies of a call -/

variable {D : Nat → Prop} {r s t : Regs} {a b : Copy}

theorem Keep.holds (h : Keep D r s) (safe : ∀ i, i < a.width → ¬ D (a.external i)) (ha : a.valid) :
    Holds a r s := by
  refine ⟨fun i l l' => h.core _ l' (safe i l), ?_, ?_, ?_⟩
  · rintro f b l ⟨i,li,e⟩
    exact h.half f b l (e ▸ safe i li)
  · rintro f l ⟨i,li,e⟩ ⟨i',li',e'⟩
    exact h.whole f l (e ▸ safe i li) (e' ▸ safe i' li')
  · intro n x hx
    have n0 := safe 0 (by cases a <;> simp [Copy.width])
    cases a with
    | single f k =>
      have e : 2*f = k := by simpa [Copy.real] using n
      refine h.one f x ha.1 ?_ hx
      rwa [show (Copy.single f k).external 0 = lane f false by simp [Copy.external,lane,e]] at n0
    | double f k =>
      have e : f = k := by simpa [Copy.real] using n
      refine h.one f x ha.1 ?_ hx
      rwa [show (Copy.double f k).external 0 = lane f false by simp [Copy.external,lane,e]] at n0
    | coreSingle | coreDouble => cases n

private theorem slot_small (hb : b.valid) : slot b < 8 := by
  cases b with
  | single => exact hb.1
  | double => exact hb.1
  | coreSingle i => have : i < 4 := hb; change i < 8; omega
  | coreDouble _ i => have := hb.1; change i < 8; omega

private theorem internal_lane (i : Nat) : b.internal i = 16 + 2*slot b + i := by cases b <;> rfl

private theorem width_two (h : ¬ b.width = 1) : b.width = 2 := by
  cases b <;> first | rfl | exact (h rfl).elim

theorem Restored.before (h : Keep D r s) (hb : b.valid) (safe : ∀ i, i < b.width → ¬ D (b.internal i))
    (k : Restored b s t) : Restored b r t := by
  unfold Restored at *
  split
  next w =>
    rw [if_pos w] at k
    intro x hx
    refine k x (h.one _ _ (slot_small hb) ?_ hx)
    have := safe 0 (by omega)
    rwa [internal_lane] at this
  next w =>
    rw [if_neg w] at k
    have w := width_two w
    intro d hd
    refine k d ((h.whole _ (slot_small hb) ?_ ?_).trans hd)
    · have := safe 0 (by omega)
      rwa [internal_lane] at this
    · have := safe 1 (by omega)
      rwa [internal_lane] at this

theorem Restored.after (h : Keep D s t) (hb : b.valid) (safe : ∀ i, i < b.width → ¬ D (b.internal i))
    (k : Restored b r s) : Restored b r t := by
  unfold Restored at *
  split
  next w =>
    rw [if_pos w] at k
    intro x hx
    refine h.one _ _ (slot_small hb) ?_ (k x hx)
    have := safe 0 (by omega)
    rwa [internal_lane] at this
  next w =>
    rw [if_neg w] at k
    have w := width_two w
    intro d hd
    refine (h.whole _ (slot_small hb) ?_ ?_).trans (k d hd)
    · have := safe 0 (by omega)
      rwa [internal_lane] at this
    · have := safe 1 (by omega)
      rwa [internal_lane] at this

/-! ## The order of copies from core registers -/

/-- `T` changes nothing but the D register `f`, whose new contents depend on
    the core registers and its old contents. -/
private structure Local (f : Freg) (T : Regs → Regs) : Prop where
  rest : ∀ r p, p ≠ FR f → (T r).rs p = r.rs p
  odd : ∀ r g, g ≠ f → (T r).odd g = r.odd g
  here : ∀ r s : Regs, (∀ i, r.rs (IR i) = s.rs (IR i)) → r.rs (FR f) = s.rs (FR f) → r.odd f = s.odd f →
    (T r).rs (FR f) = (T s).rs (FR f) ∧ (T r).odd f = (T s).odd f

private theorem Local.comm {f g : Freg} {T U : Regs → Regs} (h : Local f T) (k : Local g U) (ne : f ≠ g)
    (r : Regs) : T (U r) = U (T r) := by
  have a := h.here (U r) r (fun i => k.rest _ _ (by simp)) (k.rest _ _ (by simpa using ne)) (k.odd _ _ ne)
  have b := k.here (T r) r (fun i => h.rest _ _ (by simp)) (h.rest _ _ (by simpa using ne.symm)) (h.odd _ _ ne.symm)
  have e₁ : (T (U r)).rs = (U (T r)).rs := by
    funext p
    by_cases hf : p = FR f
    · subst hf; rw [a.1,k.rest _ _ (by simpa using ne)]
    by_cases hg : p = FR g
    · subst hg; rw [b.1,h.rest _ _ hf]
    rw [h.rest _ _ hf,k.rest _ _ hg,k.rest _ _ hg,h.rest _ _ hf]
  have e₂ : (T (U r)).odd = (U (T r)).odd := by
    funext p
    by_cases hf : p = f
    · subst hf; rw [a.2,k.odd _ _ ne]
    by_cases hg : p = g
    · subst hg; rw [b.2,h.odd _ _ hf]
    rw [h.odd _ _ hf,k.odd _ _ hg,k.odd _ _ hg,h.odd _ _ hf]
  cases hx : T (U r); cases hy : U (T r)
  rw [hx,hy] at e₁ e₂
  cases e₁; cases e₂; rfl

private theorem core_local {a : Copy} (h : a.core = true) :
    Local (fpReg (slot a)) (moves (a.emit .incoming)) := by
  cases a with
  | single | double => cases h
  | coreSingle i =>
    have e : ∀ r, moves ((Copy.coreSingle i).emit .incoming) r =
      r.set (fpReg i,false) (vfp (r.rs (IR (coreReg i)))) := fun r => moves_one rfl
    refine ⟨fun r p n => ?_,fun r g n => ?_,fun r s c o d => ?_⟩
    · rw [e]; exact r.set_rest _ _ _ n
    · rw [e]; exact r.set_odd _ _ _ n
    · change r.rs (FR (fpReg i)) = _ at o
      change r.odd (fpReg i) = _ at d
      rw [e,e]; simp [Regs.set,Regs.setOdd,Regs.get,slot,c,o,d]
  | coreDouble big i =>
    have e : ∀ r, moves ((Copy.coreDouble big i).emit .incoming) r =
      ⟨Asm.set r.rs (FR (fpReg i)) (pair (r.rs (IR (coreReg (if big then i+1 else i))))
        (r.rs (IR (coreReg (if big then i else i+1))))),
        (r.setOdd (fpReg i) (vfp (r.rs (IR (coreReg (if big then i else i+1)))))).odd⟩ := fun r => moves_one rfl
    refine ⟨fun r p n => ?_,fun r g n => ?_,fun r s c o d => ?_⟩
    · rw [e]; exact set_other _ _ _ _ n
    · rw [e]; exact if_neg n
    · rw [e,e]; simp [Regs.setOdd,slot,c]

private theorem core_past {a : Copy} {xs : List Copy} (va : a.valid) (ca : a.core = true)
    (h : ∀ b ∈ xs, Before a b ∧ b.valid ∧ b.core = true) (r : Regs) :
    moves (xs.flatMap (Copy.emit .incoming)) (moves (a.emit .incoming) r) =
      moves (a.emit .incoming) (moves (xs.flatMap (Copy.emit .incoming)) r) := by
  induction xs generalizing r with
  | nil => rfl
  | cons b xs ih =>
    simp only [List.flatMap_cons,moves_append]
    obtain ⟨hs,vb,cb⟩ := h b (by simp)
    have ne : fpReg (slot b) ≠ fpReg (slot a) := by
      intro e
      have e := fpReg_injective (slot_small vb) (slot_small va) e
      have := (hs 0 (by cases a <;> simp [Copy.width]) 0 (by cases b <;> simp [Copy.width])).1
      rw [internal_lane,internal_lane] at this
      omega
    rw [(core_local cb).comm (core_local ca) ne]
    exact ih (fun c h' => h c (List.mem_cons_of_mem _ h')) _

private theorem core_reverse {xs : List Copy} (ho : Ordered xs) (hc : xs.all Copy.core = true) (r : Regs) :
    moves (xs.flatMap (Copy.emit .incoming)) r = moves (xs.reverse.flatMap (Copy.emit .incoming)) r := by
  induction ho generalizing r with
  | nil => rfl
  | @cons a xs ha hs tail ih =>
    simp only [List.all_cons,Bool.and_eq_true] at hc
    simp only [List.flatMap_cons,List.reverse_cons,List.flatMap_append,List.flatMap_nil,List.append_nil,moves_append]
    rw [← ih hc.2]
    exact core_past ha hc.1 (fun b h => ⟨hs b h,tail.all_valid b h,List.all_eq_true.mp hc.2 b h⟩) r

/-- On entry the order of the copies is that of a stack, up to exchanges
    without effect. -/
theorem moves_incoming {xs : List Copy} (ho : Ordered xs) (r : Regs) :
    moves (emitCopies .incoming xs) r = moves (xs.reverse.flatMap (Copy.emit .incoming)) r := by
  unfold emitCopies
  split
  · rfl
  next h => exact core_reverse ho (by simpa using h) r

def Written (xs : List Copy) (k : Nat) : Prop :=
  ∃ a ∈ xs, Writes a .outgoing k ∨ Writes a .incoming k

/-- Copying out and back. -/
theorem round_trip {xs : List Copy} (ho : Ordered xs) (r : Regs) :
    let z := moves (emitCopies .incoming xs) (moves (emitCopies .outgoing xs) r)
    Keep (Written xs) r z ∧ ∀ a ∈ xs, Restored a r z := by
  induction ho generalizing r with
  | nil => exact ⟨.refl r, by simp⟩
  | @cons a xs ha hs tail ih =>
    have valid := tail.all_valid
    have eo : emitCopies .outgoing (a :: xs) = a.emit .outgoing ++ emitCopies .outgoing xs := by
      simp [emitCopies]
    have ei : ∀ r, moves (emitCopies .incoming (a :: xs)) r =
        moves (a.emit .incoming) (moves (emitCopies .incoming xs) r) := by
      intro r
      rw [moves_incoming tail,moves_incoming (.cons ha hs tail)]
      simp [moves_append]
    simp only [eo,ei,moves_append]
    generalize hr : moves (a.emit .outgoing) r = r₁
    obtain ⟨keep,back⟩ := ih r₁
    generalize hz : moves (emitCopies .incoming xs) (moves (emitCopies .outgoing xs) r₁) = z₁ at keep back
    have k₁ : Keep (Writes a .outgoing) r r₁ := hr ▸ copy_keep ha _ r
    have k₂ : Keep (Writes a .incoming) z₁ (moves (a.emit .incoming) z₁) := copy_keep ha _ z₁
    refine ⟨((k₁.mono ?_).trans (keep.mono ?_)).trans (k₂.mono ?_), ?_⟩
    · exact fun k h => ⟨a,by simp,.inl h⟩
    · rintro k ⟨b,hb,h⟩
      exact ⟨b,List.mem_cons_of_mem _ hb,h⟩
    · exact fun k h => ⟨a,by simp,.inr h⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · apply copy_back ha
      rw [hr]
      refine keep.holds ?_ ha
      rintro i hi ⟨c,hc,⟨_,j,hj,e⟩|⟨_,j,hj,e⟩⟩
      · exact (hs c hc i hi j hj).2.1 e
      · exact (hs c hc i hi j hj).2.2 e
    · refine Restored.after k₂ (valid b hb) ?_ (Restored.before k₁ (valid b hb) ?_ (back b hb))
      · rintro i hi ⟨_,j,hj,e⟩
        exact (hs b hb j hj i hi).1 e.symm
      · rintro i hi ⟨_,j,hj,e⟩
        exact (hs b hb j hj i hi).2.2 e.symm

/-! ## Registers of the internal convention -/

private theorem fpReg_param {f : Nat} (h : f < 8) : FR (fpReg f) = preg_of (freg_param f) :=
  (by decide : ∀ f : Fin 8, FR (fpReg f.val) = preg_of (freg_param (f.val : Nat))) ⟨f,h⟩

private theorem coreReg_param {i : Nat} (h : i < 4) : IR (coreReg i) = preg_of (ireg_param i) :=
  (by decide : ∀ i : Fin 4, IR (coreReg i.val) = preg_of (ireg_param (i.val : Nat))) ⟨i,h⟩

theorem mreg_slot (hb : b.valid) : preg_of b.mreg = FR (fpReg (slot b)) := by
  rw [fpReg_param (slot_small hb)]
  cases b <;> rfl

/-- A lane of a register that no copy overwrites in either direction. -/
private theorem unwritten {xs : List Copy} (ho : ∀ a ∈ xs, a.valid) {m : Mreg}
    (h : xs.any (fun a => a.real && (a.touches m || a.mreg == m)) = false) :
    (∀ i : Nat, i < 4 → m = ireg_param i → ¬ Written xs i) ∧
    (∀ (f : Nat) b, f < 8 → m = freg_param f → ¬ Written xs (lane f b)) := by
  have none : ∀ a ∈ xs, a.real = true → a.touches m = false ∧ a.mreg ≠ m := by
    intro a ha r
    have := List.any_eq_false.mp h a ha
    simpa [r] using this
  constructor
  · rintro i hi rfl ⟨a,ha,⟨r,j,hj,e⟩|⟨r,j,hj,e⟩⟩
    · have t := (none a ha r).1
      cases a with
      | single => change i = 16 + _ + _ at e; omega
      | double => change i = 16 + _ + _ at e; omega
      | coreSingle k =>
        have : j < 1 := hj
        change i = k + j at e
        obtain rfl : k = i := by omega
        simp [Copy.touches] at t
      | coreDouble big k =>
        have : j < 2 := hj
        have e : i = k ∨ i = k+1 := by cases big <;> simp [Copy.dst,Copy.external] at e <;> omega
        rcases e with rfl|rfl <;> simp [Copy.touches] at t
    · change i = a.internal j at e
      rw [internal_lane] at e; omega
  · rintro f b hf rfl ⟨a,ha,⟨r,j,hj,e⟩|⟨r,j,hj,e⟩⟩
    · have t := (none a ha r).1
      have v := ho a ha
      have hb : b.toNat ≤ 1 := by cases b <;> decide
      cases a with
      | single g k =>
        have : j < 1 := hj
        change 16 + 2*f + b.toNat = 16 + k + j at e
        obtain rfl : k/2 = f := by omega
        simp [Copy.touches] at t
      | double g k =>
        have : j < 2 := hj
        change 16 + 2*f + b.toNat = 16 + 2*k + j at e
        obtain rfl : k = f := by omega
        simp [Copy.touches] at t
      | coreSingle k =>
        have : j < 1 := hj
        have : k < 4 := v
        change 16 + 2*f + b.toNat = k + j at e; omega
      | coreDouble big k =>
        have : j < 2 := hj
        have := v.1
        cases big <;> simp [Copy.dst,Copy.external,lane] at e <;> omega
    · have t := (none a ha r).2
      have hb : b.toNat ≤ 1 := by cases b <;> decide
      have : j < 2 := by cases a <;> simp [Copy.width] at hj <;> omega
      change 16 + 2*f + b.toNat = a.internal j at e
      rw [internal_lane] at e
      obtain rfl : slot a = f := by omega
      exact t (by cases a <;> rfl)

private theorem registers (m : Mreg) :
    (∃ i, i < 4 ∧ m = ireg_param (i : Nat)) ∨ (∃ f, f < 8 ∧ m = freg_param (f : Nat)) ∨
    ((∀ i, i < 4 → preg_of m ≠ IR (coreReg i)) ∧ ∀ f, f < 8 → preg_of m ≠ FR (fpReg f)) := by
  by_cases hi : ∃ i : Fin 4, m = ireg_param (i.val : Nat)
  · obtain ⟨i,e⟩ := hi; exact .inl ⟨i,i.2,e⟩
  by_cases hf : ∃ f : Fin 8, m = freg_param (f.val : Nat)
  · obtain ⟨f,e⟩ := hf; exact .inr (.inl ⟨f,f.2,e⟩)
  refine .inr (.inr ⟨fun i h e => hi ⟨⟨i,h⟩,?_⟩, fun f h e => hf ⟨⟨f,h⟩,?_⟩⟩)
  · rw [coreReg_param h] at e; exact preg_of_injective e
  · rw [fpReg_param h] at e; exact preg_of_injective e

/-- The filter on registers describes what the physical convention keeps. -/
theorem cross_moves {xs : List Copy} (ho : Ordered xs) {rs : Mach.regset} {r : Regs}
    (h : ∀ m, Asmgen.Lessdef (rs m) (r.rs (preg_of m))) (m : Mreg) :
    Asmgen.Lessdef (Flat.cross xs rs m)
      ((moves (emitCopies .incoming xs) (moves (emitCopies .outgoing xs) r)).rs (preg_of m)) := by
  obtain ⟨keep,back⟩ := round_trip ho r
  generalize moves (emitCopies .incoming xs) (moves (emitCopies .outgoing xs) r) = z at keep back
  unfold Flat.cross Passing.regs Flat.border
  split
  next =>
    cases e : xs.find? (fun a => a.mreg == m) with
    | none => exact .inl rfl
    | some a =>
      have ha := List.mem_of_find?_eq_some e
      have em : a.mreg = m := by simpa using List.find?_some e
      have back := back a ha
      have old := h m
      rw [← em, mreg_slot (ho.all_valid a ha)] at old ⊢
      unfold Restored at back
      dsimp only
      split
      next w =>
        rw [if_pos w] at back
        cases hv : rs a.mreg <;> first
          | exact .inl rfl
          | (rw [hv] at old
             rcases old with old|old
             · cases old
             · exact .inr (back _ old.symm).symm)
      next w =>
        rw [if_neg w] at back
        cases hv : rs a.mreg <;> first
          | exact .inl rfl
          | (rw [hv] at old
             rcases old with old|old
             · cases old
             · exact .inr (back _ old.symm).symm)
  next n =>
    have n := unwritten (ho.all_valid) (by simpa using n)
    have eq : z.rs (preg_of m) = r.rs (preg_of m) := by
      rcases registers m with ⟨i,hi,e⟩|⟨f,hf,e⟩|⟨hi,hf⟩
      · rw [e,← coreReg_param hi]; exact keep.core i hi (n.1 i hi e)
      · rw [e,← fpReg_param hf]; exact keep.whole f hf (n.2 f _ hf e) (n.2 f _ hf e)
      · exact keep.rest _ hi hf
    rw [eq]; exact h m

/-- Everything that is not an argument register of the hardware. -/
theorem moves_rest {xs : List Copy} (hv : Ordered xs) (dir : Direction) (r : Regs) {p : Preg}
    (hi : ∀ i, i < 4 → p ≠ IR (coreReg i)) (hf : ∀ f, f < 8 → p ≠ FR (fpReg f)) :
    (moves (emitCopies dir xs) r).rs p = r.rs p := by
  have aux : ∀ ys : List Copy, (∀ a ∈ ys, a.valid) → ∀ r,
      (moves (ys.flatMap (Copy.emit dir)) r).rs p = r.rs p := by
    intro ys
    induction ys with
    | nil => intro _ r; rfl
    | cons a ys ih =>
      intro v r
      rw [List.flatMap_cons,moves_append,ih fun b hb => v b (List.mem_cons_of_mem _ hb)]
      exact (copy_keep (v a (by simp)) dir r).rest p hi hf
  unfold emitCopies
  apply aux
  intro a ha
  refine hv.all_valid a ?_
  revert ha; split <;> simp

/-- A register that the copies on the way out do not overwrite. -/
theorem moves_clear {xs : List Copy} (ho : Ordered xs) (r : Regs) {m : Mreg}
    (h : ∀ a ∈ xs, a.touches m = false) (int : is_float_reg m = false) :
    (moves (emitCopies .outgoing xs) r).rs (preg_of m) = r.rs (preg_of m) := by
  have aux : ∀ ys : List Copy, (∀ a ∈ ys, a.valid ∧ a.touches m = false) → ∀ r,
      (moves (ys.flatMap (Copy.emit .outgoing)) r).rs (preg_of m) = r.rs (preg_of m) := by
    intro ys
    induction ys with
    | nil => intro _ r; rfl
    | cons a ys ih =>
      intro v r
      rw [List.flatMap_cons,moves_append,ih fun b hb => v b (List.mem_cons_of_mem _ hb)]
      obtain ⟨va,t⟩ := v a (by simp)
      have keep := copy_keep va .outgoing r
      rcases registers m with ⟨i,hi,e⟩|⟨f,hf,e⟩|⟨hi,hf⟩
      · rw [e,← coreReg_param hi]
        refine keep.core i hi ?_
        subst e
        rintro ⟨_,j,hj,e⟩
        cases a with
        | single => change i = 16 + _ + _ at e; omega
        | double => change i = 16 + _ + _ at e; omega
        | coreSingle k =>
          have : j < 1 := hj
          change i = k + j at e
          obtain rfl : k = i := by omega
          simp [Copy.touches] at t
        | coreDouble big k =>
          have : j < 2 := hj
          have e : i = k ∨ i = k+1 := by cases big <;> simp [Copy.dst,Copy.external] at e <;> omega
          rcases e with rfl|rfl <;> simp [Copy.touches] at t
      · subst e
        rw [show is_float_reg (freg_param f) = true from
          (by decide : ∀ f : Fin 8, is_float_reg (freg_param (f.val : Nat)) = true) ⟨f,hf⟩] at int
        cases int
      · exact keep.rest _ hi hf
  exact aux xs (fun a ha => ⟨ho.all_valid a ha,h a ha⟩) r

end LCC.ARM.Expanded
