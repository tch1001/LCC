/- Division by a variable. Processors without an instruction for it divide in
   double precision, in registers that the semantics has lost by then. -/
import LCC.ARM.Machine.Floating
import LCC.ARM.Machine.Quotient

namespace LCC.ARM.A32
open Asm Preg
open Expanded (Regs)

variable {A : Place} {Z : Zones} {cfg : Config} {rs rs' : Regset} {r r' : Regs} {m m' : Mem} {s s' s₁ s₂ : MState}
  {v v₁ v₂ : Val} {w : BitVec 32} {i : Instruction} {t : Target} {l : List Item} {e : Env} {ge : Symbols} {fn : Function}
  {st' : Expanded.State}

/-- Instructions in sequence that only work on registers. -/
inductive Straight (t : Target) : List Inst → MState → MState → Prop where
  | nil (s : MState) : Straight t [] s s
  | cons {x : Inst} {xs : List Inst} {s s₁ s₂ : MState} (he : exec t x s = some s₁.next) (pc : s₁.pc = s.pc)
      (mem : s₁.mem = s.mem) (quiet : loads x s = none) (tail : Straight t xs s₁.next s₂) : Straight t (x :: xs) s s₂

theorem Straight.run {xs : List Inst} {base : Address} (h : Straight t xs s s') (k : Nat) (pc : s.pc = base + BitVec.ofNat 32 (4 * k))
    (words : ∀ j x, xs[j]? = some x → l[k + j]? = some (always x)) : Run t Z l base s s' := by
  induction h generalizing k with
  | nil => exact .done _
  | @cons x xs s s₁ s₂ he pc' mem quiet _ ih =>
    refine .step k pc (words 0 x rfl) (by decide) (perform_always he) ⟨fun a _ => congrFun mem a, .none quiet⟩ (ih (k + 1) ?_ ?_)
    · rw [next_pc, pc', pc, BitVec.add_assoc, show 4 * (k + 1) = 4 * k + 4 from rfl, BitVec.ofNat_add]; rfl
    · intro j y hy
      rw [show k + 1 + j = k + (j + 1) by omega]
      exact words (j + 1) y hy

theorem Straight.ends {xs : List Inst} (h : Straight t xs s s') :
    s'.mem = s.mem ∧ s'.pc = s.pc + BitVec.ofNat 32 (4 * xs.length) := by
  induction h with
  | nil => simp
  | @cons x xs s s₁ s₂ he pc mem quiet _ ih =>
    refine ⟨ih.1.trans mem, ?_⟩
    rw [ih.2, next_pc, pc, BitVec.add_assoc, List.length_cons, show 4 * (xs.length + 1) = 4 + 4 * xs.length by omega, BitVec.ofNat_add]
    rfl

/-- A sequence that works on registers. -/
theorem Fits.straight {xs : List Inst} (st : Start A Z r m s) (hl : l = xs.map always) (hw : words i = xs.length)
    (h : Straight t xs s s') (hc : Core A (nextinstr rs) s') : Fits A Z t i l s ⟨.of (nextinstr rs), m⟩ := by
  refine ⟨s', h.run 0 (by simp) ?_, ⟨hc.of, h.ends.1 ▸ st.mem, st.layout⟩, by rw [hw]; exact h.ends.2⟩
  intro j x hx
  simp [hl, hx]

/-- The processor has no instruction for division, and stores numbers with
    their low byte first. -/
structure Plain (cfg : Config) : Prop where
  little : cfg.big_endian = false
  soft : cfg.hardware_idiv = false

def divides : Instruction → Bool
  | .Psdiv .. | .Pudiv .. => true
  | _ => false

theorem convert_exec (signed : Bool) (n : Reg) (s : MState) :
    exec t (.fp1 (if signed then .ofInt else .ofIntu) true n n) s =
      some (s.setD n (Float.to_bits ((if signed then Float.of_int else Float.of_intu) (low (s.d n))))).next := by
  cases signed <;> rfl

theorem truncate_exec (signed : Bool) (n : Reg) (s : MState) :
    exec t (.fp1 (if signed then .toInt else .toIntu) true n n) s = some (s.setS n (intOfDouble (!signed) (s.d n))).next := by
  cases signed <;> rfl

/-- What the seven words do. -/
theorem divide_straight (signed : Bool) (d a b : Ireg) (s : MState) {q : BitVec 32}
    (hq : q = intOfDouble (!signed) (Float.to_bits (Target.fp64.div t ((if signed then Float.of_int else Float.of_intu) (s.x (num a)))
      ((if signed then Float.of_int else Float.of_intu) (s.x (num b)))))) :
    ∃ s', Straight t [.core false (snum (.FR6,false)) (num a), .fp1 (if signed then .ofInt else .ofIntu) true 6 6,
        .core false (snum (.FR7,false)) (num b), .fp1 (if signed then .ofInt else .ofIntu) true 7 7,
        .fp2 .div true 6 6 7, .fp1 (if signed then .toInt else .toIntu) true 6 6,
        .core true (snum (.FR6,false)) (num d)] s s' ∧
      s'.x = upd s.x (num d) q ∧ s'.flags = s.flags ∧ ∀ f : Freg, f ≠ .FR6 → f ≠ .FR7 → s'.d (fnum f) = s.d (fnum f) := by
  generalize from' : (if signed then Float.of_int else Float.of_intu) = conv at hq
  have in' : ∀ (f : Freg) (r : Ireg) (s : MState), exec t (.core false (snum (f,false)) (num r)) s = some (s.setS (fnum f) (s.x (num r))).next := by
    intro f r s
    have := putS_eq s (f,false) (s.x (num r))
    simp only [Bool.false_eq_true, if_false] at this
    simp [exec, this]
  have out : ∀ s : MState, exec t (.core true (snum (.FR6,false)) (num d)) s = some (s.setR (num d) (low (s.d 6))).next := by
    intro s
    have := getS_eq s (.FR6,false)
    simp only [Bool.false_eq_true, if_false] at this
    simp only [exec, num_fifteen, if_false, if_true, this]
    exact if_neg (num_ne d)
  obtain ⟨xa, ea⟩ : ∃ w, w = Float.to_bits (conv (s.x (num a))) := ⟨_, rfl⟩
  obtain ⟨xb, eb⟩ : ∃ w, w = Float.to_bits (conv (s.x (num b))) := ⟨_, rfl⟩
  obtain ⟨xq, eq⟩ : ∃ w, w = Float.to_bits (Target.fp64.div t (conv (s.x (num a))) (conv (s.x (num b)))) := ⟨_, rfl⟩
  rw [← eq] at hq
  -- What an instruction that writes to a D register leaves.
  have write : ∀ (n : Reg) (w : BitVec 64) (s : MState), ∃ s' : MState, s' = s.setD n w ∧ s'.d n = w ∧ s'.x = s.x ∧ s'.flags = s.flags ∧
      s'.pc = s.pc ∧ s'.mem = s.mem ∧ ∀ k, k ≠ n → s'.d k = s.d k :=
    fun n w s => ⟨_, rfl, setD_at s n w, rfl, rfl, rfl, rfl, fun k hk => if_neg hk⟩
  obtain ⟨s₁, e₁, d₁, x₁, f₁, p₁, m₁, k₁⟩ := write 6 (join (high (s.d 6)) (s.x (num a))) s
  obtain ⟨s₂, e₂, d₂, x₂, f₂, p₂, m₂, k₂⟩ := write 6 xa s₁.next
  obtain ⟨s₃, e₃, d₃, x₃, f₃, p₃, m₃, k₃⟩ := write 7 (join (high (s₂.next.d 7)) (s.x (num b))) s₂.next
  obtain ⟨s₄, e₄, d₄, x₄, f₄, p₄, m₄, k₄⟩ := write 7 xb s₃.next
  obtain ⟨s₅, e₅, d₅, x₅, f₅, p₅, m₅, k₅⟩ := write 6 xq s₄.next
  obtain ⟨s₆, e₆, d₆, x₆, f₆, p₆, m₆, k₆⟩ := write 6 (join (high (s₅.next.d 6)) q) s₅.next
  have next_x (s : MState) : s.next.x = s.x := rfl
  have next_d (s : MState) : s.next.d = s.d := rfl
  have next_f (s : MState) : s.next.flags = s.flags := rfl
  have h₁ : exec t (.core false (snum (.FR6,false)) (num a)) s = some s₁.next := by rw [e₁]; exact in' .FR6 a s
  have h₂ : exec t (.fp1 (if signed then .ofInt else .ofIntu) true 6 6) s₁.next = some s₂.next := by
    rw [e₂, convert_exec, from', next_d, d₁, low_join, ← ea]
  have h₃ : exec t (.core false (snum (.FR7,false)) (num b)) s₂.next = some s₃.next := by
    have := in' .FR7 b s₂.next
    rw [next_x, x₂, next_x, x₁] at this
    rw [e₃]; exact this
  have h₄ : exec t (.fp1 (if signed then .ofInt else .ofIntu) true 7 7) s₃.next = some s₄.next := by
    rw [e₄, convert_exec, from', next_d, d₃, low_join, ← eb]
  have h₅ : exec t (.fp2 .div true 6 6 7) s₄.next = some s₅.next := by
    have v₆ : s₄.next.d 6 = xa := by rw [next_d, k₄ 6 (by decide), next_d, k₃ 6 (by decide), next_d, d₂]
    have v₇ : s₄.next.d 7 = xb := by rw [next_d, d₄]
    have v : fp2Double t .div xa xb = xq := by
      rw [ea, eb, eq]
      simp only [fp2Double, dbl, Float.of_to_bits]
    have step (s : MState) : exec t (.fp2 .div true 6 6 7) s = some (s.setD 6 (fp2Double t .div (s.d 6) (s.d 7))).next := rfl
    rw [step, v₆, v₇, v, e₅]
  have h₆ : exec t (.fp1 (if signed then .toInt else .toIntu) true 6 6) s₅.next = some s₆.next := by
    have v₆ : s₅.next.d 6 = xq := by rw [next_d, d₅]
    refine (truncate_exec signed 6 s₅.next).trans ?_
    rw [v₆, ← hq, e₆]
    rfl
  have h₇ : exec t (.core true (snum (.FR6,false)) (num d)) s₆.next = some (s₆.next.setR (num d) q).next := by
    rw [out, next_d, d₆, low_join]
  have quiet₁ (s : MState) (n : Reg) : loads (.fp1 (if signed then .ofInt else .ofIntu) true n n) s = none := by cases signed <;> rfl
  have quiet₂ (s : MState) (n : Reg) : loads (.fp1 (if signed then .toInt else .toIntu) true n n) s = none := by cases signed <;> rfl
  refine ⟨_, .cons h₁ p₁ m₁ rfl (.cons h₂ p₂ m₂ (quiet₁ _ _) (.cons h₃ p₃ m₃ rfl (.cons h₄ p₄ m₄ (quiet₁ _ _)
    (.cons h₅ p₅ m₅ rfl (.cons h₆ p₆ m₆ (quiet₂ _ _) (.cons h₇ rfl rfl rfl (.nil _))))))), ?_, ?_, ?_⟩
  · change upd s₆.x (num d) q = _
    rw [x₆, next_x, x₅, next_x, x₄, next_x, x₃, next_x, x₂, next_x, x₁]
  · change s₆.flags = _
    rw [f₆, next_f, f₅, next_f, f₄, next_f, f₃, next_f, f₂, next_f, f₁]
  · intro f h6 h7
    have n₆ : fnum f ≠ 6 := fun h => h6 (fnum_inj (r' := .FR6) h)
    have n₇ : fnum f ≠ 7 := fun h => h7 (fnum_inj (r' := .FR7) h)
    change s₆.d (fnum f) = _
    rw [k₆ _ n₆, next_d, k₅ _ n₆, next_d, k₄ _ n₇, next_d, k₃ _ n₇, next_d, k₂ _ n₆, next_d, k₁ _ n₆]

theorem division_core (h : Core A rs s) (d : Ireg) {q : BitVec 32} (hv : Rep A v q) (hx : s'.x = upd s.x (num d) q)
    (hf : s'.flags = s.flags) (hd : ∀ f : Freg, f ≠ .FR6 → f ≠ .FR7 → s'.d (fnum f) = s.d (fnum f)) :
    Core A (nextinstr (set (undef_regs [IR .IR0, IR .IR1, IR .IR2, IR .IR3, IR .IR12, FR .FR0, FR .FR1, FR .FR2, FR .FR3,
      FR .FR4, FR .FR5, FR .FR6, FR .FR7] rs) (IR d) v)) s' := by
  refine ⟨fun j => ?_, fun f => ?_, fun c => ?_⟩
  · rw [hx]
    by_cases e : j = d
    · subst e
      simpa [nextinstr, Asm.set, upd] using hv
    · have ne : num j ≠ num d := fun h => e (num_inj h)
      rw [show upd s.x (num d) q (num j) = s.x (num j) from if_neg ne]
      have := h.x j
      cases j <;> simp [nextinstr, Asm.set, undef_regs, e] <;> first | exact trivial | exact this
  · have := h.d f
    have hd := hd f
    cases f <;> simp [nextinstr, Asm.set, undef_regs] <;> first | exact trivial | (rw [hd (by simp) (by simp)]; exact this)
  · have := h.flags c
    rw [hf]
    simpa [nextinstr, Asm.set, undef_regs] using this

theorem division_exec {op : Val → Val → Option Val} {d a b : Ireg} (soft : cfg.hardware_idiv = false)
    (e : Expanded.exec cfg ge fn i ⟨r,m⟩ = (exec_instr cfg ge fn i r.rs m).bind fun t => some ⟨.of t.rs, t.m⟩)
    (data : exec_data cfg ge (Mem.valid_pointer m) i r.rs = (op (r.rs (.IR a)) (r.rs (.IR b))).bind fun v =>
      some (nextinstr (set (if cfg.hardware_idiv then r.rs else undef_regs [IR .IR0, IR .IR1, IR .IR2, IR .IR3, IR .IR12, FR .FR0, FR .FR1,
        FR .FR2, FR .FR3, FR .FR4, FR .FR5, FR .FR6, FR .FR7] r.rs) (IR d) v)))
    (misc : exec_misc cfg ge fn i r.rs m = none)
    (h : Expanded.exec cfg ge fn i ⟨r,m⟩ = some st') :
    ∃ v, op (r.rs (.IR a)) (r.rs (.IR b)) = some v ∧ st' = ⟨.of (nextinstr (set (undef_regs
      [IR .IR0, IR .IR1, IR .IR2, IR .IR3, IR .IR12, FR .FR0, FR .FR1, FR .FR2, FR .FR3, FR .FR4, FR .FR5, FR .FR6, FR .FR7]
      r.rs) (IR d) v)), m⟩ := by
  rw [e, exec_instr, data, soft, misc] at h
  cases hv : op (r.rs (.IR a)) (r.rs (.IR b)) with
  | none => rw [hv] at h; contradiction
  | some v => rw [hv] at h; cases h; exact ⟨v, rfl, rfl⟩

theorem division_step (st : Start A Z r m s) (soft : cfg.hardware_idiv = false) (hi : divides i = true)
    (hl : lower e s.pc i = some l) (h : Expanded.exec cfg ge fn i ⟨r,m⟩ = some st') : Fits A Z cfg.target i l s st' := by
  have core := st.regs.core
  cases i <;> first | contradiction | skip
  case Psdiv d a b =>
    obtain ⟨v, hv, rfl⟩ : ∃ v, Val.divs (r.rs (.IR a)) (r.rs (.IR b)) = some v ∧ st' = ⟨.of (nextinstr (set (undef_regs
        [IR .IR0, IR .IR1, IR .IR2, IR .IR3, IR .IR12, FR .FR0, FR .FR1, FR .FR2, FR .FR3, FR .FR4, FR .FR5, FR .FR6, FR .FR7]
        r.rs) (IR d) v)), m⟩ :=
      division_exec soft rfl rfl rfl h
    have ha := core.x a
    have hb := core.x b
    unfold Val.divs at hv
    split at hv <;> try contradiction
    rename_i n₁ n₂ e₁ e₂
    rw [e₁] at ha
    rw [e₂] at hb
    split at hv <;> try contradiction
    rename_i ok
    cases hv
    obtain ⟨nz, over⟩ : I32.eq n₂ I32.zero = false ∧ (I32.eq n₁ (I32.repr I32.min_signed) && I32.eq n₂ I32.mone) = false := by
      simpa only [Bool.or_eq_true, not_or, Bool.not_eq_true] using ok
    obtain ⟨s', run, hx, hf, hd⟩ := divide_straight (t := cfg.target) (q := I32.divs n₁ n₂) true d a b s (by
      rw [show s.x (num a) = n₁ from ha, show s.x (num b) = n₂ from hb]
      simp only [intOfDouble, dbl, Float.of_to_bits, if_true, Bool.not_true, Bool.false_eq_true, if_false]
      rw [show Float.to_int (Target.fp64.div cfg.target (Float.of_int n₁) (Float.of_int n₂)) = some (I32.divs n₁ n₂) from
        to_int_quotient _ n₁ n₂ nz over]
      rfl)
    exact .straight st ((Option.some.inj hl).symm.trans (by rfl)) rfl run (division_core core d rfl hx hf hd)
  case Pudiv d a b =>
    obtain ⟨v, hv, rfl⟩ : ∃ v, Val.divu (r.rs (.IR a)) (r.rs (.IR b)) = some v ∧ st' = ⟨.of (nextinstr (set (undef_regs
        [IR .IR0, IR .IR1, IR .IR2, IR .IR3, IR .IR12, FR .FR0, FR .FR1, FR .FR2, FR .FR3, FR .FR4, FR .FR5, FR .FR6, FR .FR7]
        r.rs) (IR d) v)), m⟩ :=
      division_exec soft rfl rfl rfl h
    have ha := core.x a
    have hb := core.x b
    unfold Val.divu at hv
    split at hv <;> try contradiction
    rename_i n₁ n₂ e₁ e₂
    rw [e₁] at ha
    rw [e₂] at hb
    split at hv <;> try contradiction
    rename_i nz
    cases hv
    obtain ⟨s', run, hx, hf, hd⟩ := divide_straight (t := cfg.target) (q := I32.divu n₁ n₂) false d a b s (by
      rw [show s.x (num a) = n₁ from ha, show s.x (num b) = n₂ from hb]
      simp only [intOfDouble, dbl, Float.of_to_bits, if_true, Bool.not_false, Bool.false_eq_true, if_false]
      rw [show Float.to_intu (Target.fp64.div cfg.target (Float.of_intu n₁) (Float.of_intu n₂)) = some (I32.divu n₁ n₂) from
        to_intu_quotient _ n₁ n₂ (by simpa using nz)]
      rfl)
    exact .straight st ((Option.some.inj hl).symm.trans (by rfl)) rfl run (division_core core d rfl hx hf hd)

end LCC.ARM.A32
