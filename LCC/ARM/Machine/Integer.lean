/- Instructions on core registers. -/
import LCC.ARM.Machine.State

namespace LCC.ARM.A32
open Asm Preg
open Expanded (Regs)

variable {A : Place} {Z : Zones} {cfg : Config} {rs rs' : Regset} {r r' : Regs} {m m' : Mem} {s s' s₁ s₂ : MState}
  {v v₁ v₂ : Val} {w w₁ w₂ : BitVec 32} {i : Instruction} {t : Target} {l : List Item} {d a b c : Ireg} {so so' : ShiftOp} {op : Alu}

/-! ## Operands -/

theorem shift_operand (h : Core A rs s) {q : Reg} {ty ty' : BitVec 2} {n : Int32} {k : BitVec 5} {g : Val → Val → Val}
    (hs : shift a ty n = some (q, ty', k)) (zero : ∀ v w, Rep A v w → Rep A (g v (.Vint 0)) w)
    (some' : 0 < n.toNat → n.toNat < 32 → ∀ x v w, shiftConst ty n.toNat w = some x → Rep A v w → Rep A (g v (.Vint n)) x)
    (ok : 0 < n.toNat → ∀ w, ∃ x, shiftConst ty n.toNat w = some x) :
    ∃ w, operand s (.shift q ty' k) = some w ∧ Rep A (g (rs (.IR a)) (.Vint n)) w := by
  obtain ⟨rfl, ⟨rfl, rfl, rfl⟩ | ⟨rfl, hk, pos, lt⟩⟩ := shift_some hs
  · refine ⟨s.x (num a), ?_, zero _ _ (h.x a)⟩
    simp [operand, shiftConst]
  · obtain ⟨x, hx⟩ := ok pos (s.x (num a))
    exact ⟨x, by simp [operand, hk, hx], some' pos lt x _ _ hx (h.x a)⟩

theorem small_ltu {n : Int32} (h : n.toNat < 32) : I32.ltu n I32.iwordsize = true := by
  simpa [I32.ltu, BitVec.ult_eq_decide, I32.iwordsize, I32.repr] using h

theorem operand_rep (h : Core A rs s) {o : Operand} (ho : operandOf so = some o) :
    ∃ w, operand s o = some w ∧ Rep A (eval_shift_op so rs) w := by
  cases so with
  | SOimm n => exact ⟨n, immediate_some ho s, rfl⟩
  | SOreg a =>
    cases ho
    refine ⟨s.x (num a), ?_, h.x a⟩
    simp [operand, shiftConst]
  | SOlsl a n =>
    obtain ⟨⟨q, ty, k⟩, hs, rfl⟩ := Option.map_eq_some_iff.mp ho
    refine shift_operand (g := Val.shl) h hs ?_ ?_ ?_
    · intro v w hv; values; simpa [Val.shl, I32.ltu, I32.iwordsize, I32.repr, I32.shl, Rep] using hv
    · intro pos lt x v w hx hv
      values
      cases hx
      simp only [Val.shl, small_ltu lt, if_true, Rep, I32.shl, BitVec.shiftLeft_eq']
      rw [show w = _ from hv]
    · intro _ w; exact ⟨_, rfl⟩
  | SOlsr a n =>
    obtain ⟨⟨q, ty, k⟩, hs, rfl⟩ := Option.map_eq_some_iff.mp ho
    refine shift_operand (g := Val.shru) h hs ?_ ?_ ?_
    · intro v w hv; values; simpa [Val.shru, I32.ltu, I32.iwordsize, I32.repr, I32.shru, Rep] using hv
    · intro pos lt x v w hx hv
      values
      simp only [shiftConst, show (1 : BitVec 2) ≠ 0 by decide, if_false, if_true, show n.toNat ≠ 0 by omega, Option.some.injEq] at hx
      simp only [Val.shru, small_ltu lt, if_true, Rep, I32.shru, BitVec.ushiftRight_eq', ← hx]
      rw [show w = _ from hv]
    · intro _ w; exact ⟨_, rfl⟩
  | SOasr a n =>
    obtain ⟨⟨q, ty, k⟩, hs, rfl⟩ := Option.map_eq_some_iff.mp ho
    refine shift_operand (g := Val.shr) h hs ?_ ?_ ?_
    · intro v w hv; values; simpa [Val.shr, I32.ltu, I32.iwordsize, I32.repr, I32.shr, Rep] using hv
    · intro pos lt x v w hx hv
      values
      simp only [shiftConst, show (2 : BitVec 2) ≠ 0 by decide, show (2 : BitVec 2) ≠ 1 by decide, if_false, if_true,
        show n.toNat ≠ 0 by omega, Option.some.injEq] at hx
      simp only [Val.shr, small_ltu lt, if_true, Rep, I32.shr, BitVec.sshiftRight_eq', ← hx]
      rw [show w = _ from hv]
    · intro _ w; exact ⟨_, rfl⟩
  | SOror a n =>
    obtain ⟨⟨q, ty, k⟩, hs, rfl⟩ := Option.map_eq_some_iff.mp ho
    refine shift_operand (g := Val.ror) h hs ?_ ?_ ?_
    · intro v w hv; values; simpa [Val.ror, I32.ror, Rep, BitVec.rotateRight, BitVec.rotateRightAux] using hv
    · intro pos lt x v w hx hv
      values
      simp only [shiftConst, show (3 : BitVec 2) ≠ 0 by decide, show (3 : BitVec 2) ≠ 1 by decide, show (3 : BitVec 2) ≠ 2 by decide,
        if_false, show n.toNat ≠ 0 by omega, Option.some.injEq] at hx
      simp only [Val.ror, Rep, I32.ror, ← hx]
      rw [show w = _ from hv]
    · intro pos w
      simp only [shiftConst, show (3 : BitVec 2) ≠ 0 by decide, show (3 : BitVec 2) ≠ 1 by decide, show (3 : BitVec 2) ≠ 2 by decide,
        if_false, show n.toNat ≠ 0 by omega]
      exact ⟨_, rfl⟩

/-! ## Arithmetic -/

/-- `mov` and `mvn` have no first operand, and its field is 0. -/
theorem exec_alu {n : Reg} {o : Operand} (h : operand s o = some w) (hn : op = .mov ∨ op = .mvn → n = 0 := by decide) :
    exec t (.alu op false n (num d) o) s = some (s.setR (num d) (alu op (s.r n) w s.flags.c).1).next := by
  simp [exec, h]
  exact hn

theorem alu_fits (st : Start A Z r m s) (hw : words i = 1) (hl : aluOp op false d a so = some l)
    (hv : ∀ w, Rep A (eval_shift_op so r.rs) w → Rep A v (alu op (s.x (num a)) w s.flags.c).1)
    (hn : op = .mov ∨ op = .mvn → a = .IR0 := by first | exact fun _ => rfl | (rintro (h | h) <;> cases h)) :
    Fits A Z t i l s ⟨.of (nextinstr (set r.rs (.IR d) v)), m⟩ := by
  obtain ⟨o, ho, hl⟩ := Option.bind_eq_some_iff.mp hl
  obtain ⟨w, hw', hr⟩ := operand_rep st.regs.core ho
  have he := exec_alu (t := t) (op := op) (d := d) (n := num a) hw' fun h => by rw [hn h]; rfl
  rw [r_num] at he
  exact .reg st (Option.some.inj hl).symm hw he rfl rfl (st.regs.core.setR d (hv w hr))

theorem alu_fits_nf (st : Start A Z r m s) (hw : words i = 1) (hl : aluOp op false d a so = some l)
    (hv : ∀ w, Rep A (eval_shift_op so r.rs) w → Rep A v (alu op (s.x (num a)) w s.flags.c).1)
    (hn : op = .mov ∨ op = .mvn → a = .IR0 := by first | exact fun _ => rfl | (rintro (h | h) <;> cases h)) :
    Fits A Z t i l s ⟨.of (nextinstr_nf (set r.rs (.IR d) v)), m⟩ := by
  obtain ⟨o, ho, hl⟩ := Option.bind_eq_some_iff.mp hl
  obtain ⟨w, hw', hr⟩ := operand_rep st.regs.core ho
  have he := exec_alu (t := t) (op := op) (d := d) (n := num a) hw' fun h => by rw [hn h]; rfl
  rw [r_num] at he
  exact .reg st (Option.some.inj hl).symm hw he rfl rfl (st.regs.core.setR d (hv w hr)).lose

theorem set_rest {q : Preg} (hq : ∀ c, q ≠ .CR c) (rs₁ rs₂ : Regset) (h : ∀ r, (∀ c, r ≠ .CR c) → rs₁ r = rs₂ r) (v : Val) :
    ∀ r, (∀ c, r ≠ .CR c) → set rs₁ q v r = set rs₂ q v r := by
  intro r hr
  simp only [Asm.set]
  split
  · rfl
  · exact h r hr

/-- Arithmetic that sets the flags. -/
theorem alus_fits (st : Start A Z r m s) (hw : words i = 1) (hl : aluOp op true d a so = some l)
    (hop : ∀ x y c, (alu op x y c).2 ≠ none)
    (hv : ∀ w, Rep A (eval_shift_op so r.rs) w → Rep A v (alu op (s.x (num a)) w s.flags.c).1)
    (keep : ∀ q, (∀ c, q ≠ .CR c) → rs' q = r.rs q)
    (hf : ∀ w, Rep A (eval_shift_op so r.rs) w → ∀ f, (alu op (s.x (num a)) w s.flags.c).2 = some f → Match rs' f) :
    Fits A Z t i l s ⟨.of (nextinstr (set rs' (.IR d) v)), m⟩ := by
  obtain ⟨o, ho, hl⟩ := Option.bind_eq_some_iff.mp hl
  obtain ⟨w, hw', hr⟩ := operand_rep st.regs.core ho
  obtain ⟨f, hf'⟩ := Option.ne_none_iff_exists'.mp (hop (s.x (num a)) w s.flags.c)
  have he : exec t (.alu op true (num a) (num d) o) s =
      some ({ s.setR (num d) (alu op (s.x (num a)) w s.flags.c).1 with flags := f } : MState).next := by
    have hn : ¬(op = .mov ∨ op = .mvn) := by rintro (rfl | rfl) <;> exact hop 0 0 false rfl
    simp only [exec, hw', r_num, Option.bind_eq_bind, Option.bind_some, num_ne, hn, false_and, or_self, if_false]
    rw [show alu op (s.x (num a)) w s.flags.c = ((alu op (s.x (num a)) w s.flags.c).1, some f) from by rw [← hf']]
    rfl
  refine .reg st (Option.some.inj hl).symm hw he rfl rfl ?_
  refine (st.regs.core.setR d (hv w hr)).reflag (set_rest (by simp) _ _ keep v) fun c => ?_
  have := hf w hr f hf' c
  simpa [Asm.set] using this

theorem sub_carry_value (x y : BitVec 32) (c : Bool) : x + ~~~y + (BitVec.ofBool c).setWidth 32 = x - y - (1 - bitVal c) := by
  have e : ~~~y = -y - 1#32 := by
    apply BitVec.eq_of_toNat_eq
    have := y.isLt
    simp only [BitVec.toNat_not, BitVec.toNat_sub, BitVec.toNat_neg, BitVec.toNat_ofNat]
    omega
  rw [e]
  cases c
  · rw [show (BitVec.ofBool false).setWidth 32 = 0#32 from rfl, show bitVal false = 0#32 from rfl, show (1 : Int32) = 1#32 from rfl]
    bv_omega
  · rw [show (BitVec.ofBool true).setWidth 32 = 1#32 from rfl, show bitVal true = 1#32 from rfl, show (1 : Int32) = 1#32 from rfl]
    bv_omega

theorem add_carry_value (x y : BitVec 32) (c : Bool) : x + y + (BitVec.ofBool c).setWidth 32 = x + y + bitVal c := by
  cases c <;> rfl

theorem Rep.subCarry {c : Bool} (h₁ : Rep A v₁ w₁) (h₂ : Rep A v₂ w₂) {vc : Val} (hc : Bit vc c) :
    Rep A (Expanded.subCarry v₁ v₂ vc) (w₁ + ~~~w₂ + (BitVec.ofBool c).setWidth 32) := by
  rw [sub_carry_value]
  exact (h₁.sub h₂).sub ((Rep.int 1).sub hc.rep)

theorem exec_cmp {neg : Bool} {o : Operand} (h : operand s o = some w) :
    exec t (.cmp neg (num a) o) s =
      some ({ s with flags := (addWithCarry (s.x (num a)) (if neg then w else ~~~w) (!neg)).2 } : MState).next := by
  simp [exec, h]
  rfl

/-- The unary instructions of `lower`, whose result is a function of their operands. -/
theorem set_fits {x : Inst} (st : Start A Z r m s) (hw : words i = 1) (hl : l = [always x])
    (he : exec t x s = some (s.setR (num d) w).next) (hv : Rep A v w) (hr : Reads Z x s := by exact .none rfl) :
    Fits A Z t i l s ⟨.of (nextinstr (set r.rs (.IR d) v)), m⟩ :=
  .reg st hl hw he rfl rfl (st.regs.core.setR d hv) hr

theorem set_fits_nf {x : Inst} (st : Start A Z r m s) (hw : words i = 1) (hl : l = [always x])
    (he : exec t x s = some (s.setR (num d) w).next) (hv : Rep A v w) (hr : Reads Z x s := by exact .none rfl) :
    Fits A Z t i l s ⟨.of (nextinstr_nf (set r.rs (.IR d) v)), m⟩ :=
  .reg st hl hw he rfl rfl (st.regs.core.setR d hv).lose hr

theorem exec_shiftReg {ty : BitVec 2} :
    exec t (.alu .mov false 0 (num d) (.shiftReg (num a) ty (num b))) s =
      some (s.setR (num d) (shiftVar ty ((s.x (num b)).setWidth 8).toNat (s.x (num a)))).next := by
  simp [exec, operand, alu]

/-! ## Conditional moves -/

theorem opposite_holds (c : Testcond) (f : Flags) : holds (opposite c) f = !holds (condition c) f := by
  obtain ⟨n, z, k, v⟩ := f
  cases c <;> cases n <;> cases z <;> cases k <;> cases v <;> decide

theorem Rep.ite (h : Match rs s.flags) (h₁ : Rep A v₁ w₁) (h₂ : Rep A v₂ w₂) (c : Testcond) :
    Rep A (ite_val (eval_testcond c rs) v₁ v₂) (if holds (condition c) s.flags then w₁ else w₂) := by
  cases e : eval_testcond c rs with
  | none => trivial
  | some b =>
    rw [(h.cond e).1]
    cases b
    · exact h₂
    · exact h₁

theorem perform_not {c : BitVec 4} {x : Inst} (h : holds c s.flags = false) : perform t c x s = some s.next := by
  rw [perform, h]; rfl

theorem perform_do {c : BitVec 4} {x : Inst} (h : holds c s.flags = true) : perform t c x s = exec t x s := by
  rw [perform, h]; rfl

/-- One of two instructions with opposite conditions is executed. -/
theorem either {x y : Inst} {c : Testcond} {s₁ s₂ : MState} (hl : l = [.inst (condition c) x, .inst (opposite c) y])
    (hw : words i = 2) (hx : exec t x s = some s₁) (hy : exec t y s.next = some s₂) (f₁ : s₁.flags = s.flags)
    (p₁ : s₁.pc = s.pc + 4) (p₂ : s₂.pc = s.pc + 4 + 4) (k₁ : s₁.mem = s.mem) (k₂ : s₂.mem = s.mem)
    (hr₁ : ∀ s, Reads Z x s := by exact fun _ => .none rfl) (hr₂ : ∀ s, Reads Z y s := by exact fun _ => .none rfl) :
    Run t Z l s.pc s (if holds (condition c) s.flags then s₁.next else s₂) ∧
      (if holds (condition c) s.flags then s₁.next else s₂).pc = s.pc + BitVec.ofNat 32 (4 * words i) ∧
      (if holds (condition c) s.flags then s₁.next else s₂).mem = s.mem := by
  subst hl
  have eight : s.pc + 4 + 4 = s.pc + BitVec.ofNat 32 (4 * words i) := by rw [hw, BitVec.add_assoc]; rfl
  cases h : holds (condition c) s.flags
  · simp only [Bool.false_eq_true, if_false]
    refine ⟨.two (perform_not h) ((perform_do ?_).trans hy) rfl rfl (condition_ne c).1 (condition_ne c).2 rfl ⟨fun _ _ => rfl, hr₁ _⟩
      ⟨fun x _ => congrFun k₂ x, hr₂ _⟩, by rw [p₂, eight], k₂⟩
    change holds (opposite c) s.flags = true
    rw [opposite_holds, h]; rfl
  · simp only [if_true]
    refine ⟨.two ((perform_do h).trans hx) (perform_not ?_) rfl rfl (condition_ne c).1 (condition_ne c).2 p₁
      ⟨fun x _ => congrFun k₁ x, hr₁ _⟩ ⟨fun _ _ => rfl, hr₂ _⟩, by rw [next_pc, p₁, eight], k₁⟩
    rw [f₁, opposite_holds, h]; rfl

end LCC.ARM.A32
