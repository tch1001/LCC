/-
  Condition flags hold 0, 1 or no value. The long form of a conditional
  branch tests the opposite condition, which is the negation only for such
  flags.
-/
import LCC.AArch64.Expand
import LCC.AArch64.ExpandRun

namespace LCC.AArch64.Expand
open Asm Smallstep

def Bit (v : Val) : Prop := v = .Vundef ∨ v = .Vint 0 ∨ v = .Vint 1

def Flags (rs : Regset) : Prop := ∀ c, Bit (rs (.CR c))

theorem Bit.undef : Bit .Vundef := .inl rfl

theorem bit_of_bool (b : Bool) : Bit (Val.of_bool b) := by
  cases b
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

theorem bit_of_optbool (b : Option Bool) : Bit (Val.of_optbool b) := by
  cases b with
  | none => exact .inl rfl
  | some b => cases b <;> first | exact .inr (.inl rfl) | exact .inr (.inr rfl)

theorem Flags.keep {rs t : Regset} (h : Flags rs) (k : ∀ c, t (.CR c) = rs (.CR c)) : Flags t :=
  fun c => k c ▸ h c

theorem Flags.set {rs : Regset} {r : Preg} {v : Val} (h : Flags rs) (hr : ∀ c, r ≠ .CR c) :
    Flags (Asm.set rs r v) :=
  h.keep fun c => if_neg (Ne.symm (hr c))

theorem Flags.next {rs : Regset} (h : Flags rs) : Flags (nextinstr rs) := h.set (by simp)

theorem Flags.write {rs : Regset} {r : Preg} {v : Val} (h : Flags rs) (hr : ∀ c, r ≠ .CR c) :
    Flags (write rs r v) := (h.set hr).next

theorem Flags.set_flags {rs : Regset} {n z c v : Val} (hn : Bit n) (hz : Bit z) (hc : Bit c)
    (hv : Bit v) : Flags (set_flags rs n z c v) := by
  intro r
  cases r <;> assumption

theorem bit_negative (v : Val) : Bit (Val.negative v) := by
  cases v <;> try exact .undef
  simp only [Val.negative, I32.negative]
  split
  · exact .inr (.inr rfl)
  · exact .inr (.inl rfl)

theorem bit_negativel (v : Val) : Bit (Val.negativel v) := by
  cases v <;> try exact .undef
  simp only [Val.negativel, I64.negative]
  split
  · exact .inr (.inr rfl)
  · exact .inr (.inl rfl)

theorem flags_compare_int (rs : Regset) (v w : Val) (m : Mem) : Flags (compare_int rs v w m) := by
  refine .set_flags (bit_negative _) (bit_of_optbool _) (bit_of_optbool _) ?_
  cases v <;> cases w <;> try exact .undef
  simp only [Val.sub_overflow, I32.sub_overflow]
  split
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

theorem flags_compare_long (rs : Regset) (v w : Val) (m : Mem) : Flags (compare_long rs v w m) := by
  have cmp : ∀ c, Bit (Val.maketotal (Val.cmplu (Mem.valid_pointer m) c v w)) := by
    intro c
    unfold Val.cmplu
    cases Val.cmplu_bool (Mem.valid_pointer m) c v w with
    | none => exact .undef
    | some b => exact bit_of_bool b
  refine .set_flags (bit_negativel _) (cmp _) (cmp _) ?_
  cases v <;> cases w <;> try exact .undef
  simp only [Val.subl_overflow, I64.sub_overflow]
  split
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

theorem flags_compare_float (rs : Regset) (v w : Val) : Flags (compare_float rs v w) := by
  unfold compare_float
  split
  · exact .set_flags (bit_of_bool _) (bit_of_bool _) (bit_of_bool _) (bit_of_bool _)
  · exact fun c => .undef

theorem flags_compare_single (rs : Regset) (v w : Val) : Flags (compare_single rs v w) := by
  unfold compare_single
  split
  · exact .set_flags (bit_of_bool _) (bit_of_bool _) (bit_of_bool _) (bit_of_bool _)
  · exact fun c => .undef

theorem flags_load {rel ge chunk transf a r rs m rs' m'} (h : Flags rs)
    (e : exec_load rel ge chunk transf a r rs m = .Next rs' m') (hr : ∀ c, r ≠ .CR c) : Flags rs' := by
  unfold exec_load at e
  split at e
  · contradiction
  · cases e
    exact h.write hr

theorem flags_store {rel ge chunk a v rs m rs' m'} (h : Flags rs)
    (e : exec_store rel ge chunk a v rs m = .Next rs' m') : Flags rs' := by
  unfold exec_store at e
  split at e
  · contradiction
  · cases e
    exact h.next

private theorem flags_write {rs : Regset} {r : Preg} {v : Val} (h : Flags rs)
    (hr : (match r with | .CR _ => false | _ => true) = true) : Flags (write rs r v) :=
  h.write (by rintro c rfl; cases hr)

set_option maxHeartbeats 4000000 in
theorem plain_flags {rel ge f i rs m rs' m'} (p : plain i = true) (fl : Flags rs)
    (h : exec_instr rel ge f i rs m = .Next rs' m') : Flags rs' := by
  cases i
  case Paddimm sz rd r1 n =>
    cases sz <;> cases rd <;> cases h <;> exact flags_write fl rfl
  case Psubimm sz rd r1 n =>
    cases sz <;> cases rd <;> cases h <;> exact flags_write fl rfl
  case Pmov rd r1 => cases rd <;> cases h <;> exact flags_write fl rfl
  case Paddext rd r1 r2 x => cases rd <;> cases h <;> exact flags_write fl rfl
  case Psubext rd r1 r2 x => cases rd <;> cases h <;> exact flags_write fl rfl
  case Pfcmp sz _ _ =>
    cases sz <;> cases h <;>
      first | exact (flags_compare_float _ _ _).next | exact (flags_compare_single _ _ _).next
  case Pfcmp0 sz _ =>
    cases sz <;> cases h <;>
      first | exact (flags_compare_float _ _ _).next | exact (flags_compare_single _ _ _).next
  case Pcmpimm sz _ _ | Pcmnimm sz _ _ | Ptstimm sz _ _ | Pcmp sz _ _ _ | Pcmn sz _ _ _ | Ptst sz _ _ _ =>
    cases sz <;> cases h <;>
      first | exact (flags_compare_int _ _ _ _).next | exact (flags_compare_long _ _ _ _).next
  case Pcmpext | Pcmnext => cases h; exact (flags_compare_long _ _ _ _).next
  case Pfmovimms | Pfmovimmd => cases h; exact flags_write (fl.set (by simp)) rfl
  all_goals first
    | (cases p; done)
    | (cases h; exact flags_write fl rfl)
    | (cases h; exact fl.next)
    | (cases ‹Isize› <;> cases h <;> exact flags_write fl rfl)
    | (cases ‹Fsize› <;> cases h <;> exact flags_write fl rfl)
    | (cases ‹Isize› <;> cases ‹Fsize› <;> cases h <;> exact flags_write fl rfl)
    | exact flags_load fl h (by simp)
    | exact flags_store fl h
    | (cases ‹Isize› <;> exact flags_load fl h (by simp))

theorem Run.flags {rel ge c rs m t m'} (run : Run rel ge c rs m t m') (p : ∀ i ∈ c, plain i = true)
    (fl : Flags rs) : Flags t := by
  induction run with
  | nil => exact fl
  | cons h _ ih =>
    exact ih (fun j hj => p j (by simp [hj])) (plain_flags (p _ (by simp)) fl (h ⟨signature_main, []⟩))

/-! ## Permissions -/

/-- `m'` permits nothing that `m` did not. -/
def Bounded (m m' : Mem) : Prop := ∀ b x k p, Mem.perm m' b x k p → Mem.perm m b x k p

theorem Bounded.refl (m : Mem) : Bounded m m := fun _ _ _ _ h => h

theorem Bounded.trans {m m₁ m₂ : Mem} (h : Bounded m m₁) (h' : Bounded m₁ m₂) : Bounded m m₂ :=
  fun _ _ _ _ hp => h _ _ _ _ (h' _ _ _ _ hp)

theorem bounded_storev {chunk : MemoryChunk} {m m' : Mem} {a v : Val}
    (s : Mem.storev chunk m a v = some m') : Bounded m m' := by
  cases a <;> simp only [Mem.storev] at s <;> try contradiction
  split at s
  · exact fun _ _ _ _ => Mem.perm_store_2 _ _ _ _ _ _ s _ _ _ _
  · contradiction

theorem bounded_load {rel ge chunk transf a r rs m rs' m'}
    (e : exec_load rel ge chunk transf a r rs m = .Next rs' m') : Bounded m m' := by
  unfold exec_load at e
  split at e
  · contradiction
  · cases e
    exact .refl _

theorem bounded_store {rel ge chunk a v rs m rs' m'}
    (e : exec_store rel ge chunk a v rs m = .Next rs' m') : Bounded m m' := by
  unfold exec_store at e
  split at e
  · contradiction
  · rename_i s
    cases e
    exact bounded_storev s

set_option maxHeartbeats 4000000 in
theorem plain_bounded {rel ge f i rs m rs' m'} (p : plain i = true)
    (h : exec_instr rel ge f i rs m = .Next rs' m') : Bounded m m' := by
  cases i
  all_goals first
    | (cases p; done)
    | (cases h; exact .refl _)
    | exact bounded_load h
    | exact bounded_store h
    | (cases ‹Isize› <;> first | exact bounded_load h | (cases h; exact .refl _))
    | (cases ‹Fsize› <;> cases h <;> exact .refl _)
    | (cases ‹Isize› <;> cases ‹Fsize› <;> cases h <;> exact .refl _)

theorem Run.bounded {rel ge c rs m t m'} (run : Run rel ge c rs m t m')
    (p : ∀ i ∈ c, plain i = true) : Bounded m m' := by
  induction run with
  | nil => exact .refl _
  | cons h _ ih =>
    exact (plain_bounded (p _ (by simp)) (h ⟨signature_main, []⟩)).trans
      (ih (fun j hj => p j (by simp [hj])))

/-! ## Conditional branches -/

/-- Whether a conditional branch is taken. -/
def taken : Instruction → Regset → Mem → Option Bool
  | .Pbc c _, rs, _ => eval_testcond c rs
  | .Pcbnz sz r _, rs, m => (eval_testzero sz (rs (.IR r)) m).map not
  | .Pcbz sz r _, rs, m => eval_testzero sz (rs (.IR r)) m
  | .Ptbnz sz r n _, rs, _ => eval_testbit sz (rs (.IR r)) n
  | .Ptbz sz r n _, rs, _ => (eval_testbit sz (rs (.IR r)) n).map not
  | _, _, _ => none

def destination : Instruction → Option Label
  | .Pbc _ l | .Pcbnz _ _ l | .Pcbz _ _ l | .Ptbnz _ _ _ l | .Ptbz _ _ _ l => some l
  | _ => none

theorem exec_taken {i : Instruction} {lbl : Label} {rs : Regset} {m : Mem} {b : Bool}
    (d : destination i = some lbl) (h : taken i rs m = some b) (rel : Relocation) (ge : Genv)
    (f : Function) : Expanded.exec rel ge f i rs m =
      if b then goto_label f lbl rs m else .Next (nextinstr rs) m := by
  cases i <;> cases d
  case Pbc => show branch f lbl rs m true _ = _; simp only [taken] at h; rw [h]; rfl
  case Pcbz => show branch f lbl rs m true _ = _; simp only [taken] at h; rw [h]; rfl
  case Ptbnz => show branch f lbl rs m true _ = _; simp only [taken] at h; rw [h]; rfl
  case Pcbnz sz r =>
    show branch f lbl rs m false (eval_testzero sz (rs (.IR r)) m) = _
    simp only [taken, Option.map_eq_some_iff] at h
    obtain ⟨c, hc, rfl⟩ := h
    rw [hc]
    cases c <;> rfl
  case Ptbz sz r n =>
    show branch f lbl rs m false (eval_testbit sz (rs (.IR r)) n) = _
    simp only [taken, Option.map_eq_some_iff] at h
    obtain ⟨c, hc, rfl⟩ := h
    rw [hc]
    cases c <;> rfl

theorem flag_bit {rs : Regset} (fl : Flags rs) (c : Crbit) :
    flag rs c = none ∨ flag rs c = some 0 ∨ flag rs c = some 1 := by
  unfold flag
  rcases fl c with h | h | h <;> rw [h] <;> simp

theorem eval_negate (c : Testcond) {rs : Regset} (fl : Flags rs) :
    eval_testcond (negate_testcond c) rs = (eval_testcond c rs).map not := by
  cases c <;> simp only [negate_testcond, eval_testcond, bind, pure]
  case TCeq | TCne => rcases flag_bit fl .CZ with h | h | h <;> rw [h] <;> rfl
  case TClo | TChs => rcases flag_bit fl .CC with h | h | h <;> rw [h] <;> rfl
  case TCpl | TCmi => rcases flag_bit fl .CN with h | h | h <;> rw [h] <;> rfl
  case TCls | TChi =>
    rcases flag_bit fl .CC with h | h | h <;> rcases flag_bit fl .CZ with h' | h' | h' <;>
      rw [h, h'] <;> rfl
  case TClt | TCge =>
    rcases flag_bit fl .CV with h | h | h <;> rcases flag_bit fl .CN with h' | h' | h' <;>
      rw [h, h'] <;> rfl
  case TCle | TCgt =>
    rcases flag_bit fl .CV with h | h | h <;> rcases flag_bit fl .CN with h' | h' | h' <;>
      rcases flag_bit fl .CZ with h'' | h'' | h'' <;> rw [h, h', h''] <;> rfl

theorem relaxed_shape {l target : Label} {i : Instruction} {n : Int} {c : Code}
    (h : relaxed l i = some (target, n, c)) :
    destination i = some target ∧ ∃ i', c = [i', .Pb target, .Plabel l] ∧ destination i' = some l ∧
      ∀ rs m, Flags rs → taken i' rs m = (taken i rs m).map not := by
  cases i <;> simp only [relaxed] at h <;> try contradiction
  all_goals
    cases h
    refine ⟨rfl, _, rfl, rfl, ?_⟩
    intro rs m fl
    first
      | exact eval_negate _ fl
      | rfl
      | (simp only [taken, Option.map_map]; cases eval_testzero _ (rs _) m <;> simp; done)
      | (simp only [taken, Option.map_map]; cases eval_testbit _ (rs _) _ <;> simp; done)

end LCC.AArch64.Expand
