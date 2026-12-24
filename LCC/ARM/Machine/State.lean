/- Machine states that stand for states of expanded assembly, and what one
   instruction does to them. -/
import LCC.ARM.Machine.Flags

namespace LCC.ARM.A32
open Asm Preg
open Expanded (Regs)

variable {A : Place} {Z : Zones} {cfg : Config} {rs rs' : Regset} {r r' : Regs} {m m' : Mem} {s s' s₁ s₂ : MState}
  {v : Val} {w : BitVec 32} {i : Instruction} {t : Target}

/-! ## Registers -/

/-- Registers without the upper halves that only expanded code knows. -/
structure Core (A : Place) (rs : Regset) (s : MState) : Prop where
  x : ∀ i, Rep A (rs (.IR i)) (s.x (num i))
  d : ∀ f, RepD A (rs (.FR f)) (s.d (fnum f))
  flags : Match rs s.flags

structure Stands (A : Place) (r : Regs) (s : MState) : Prop where
  core : Core A r.rs s
  upper : ∀ f, Rep A (r.get (f,true)) (high (s.d (fnum f)))

theorem num_ne (r : Ireg) : num r ≠ 15 := by cases r <;> decide
@[simp] theorem num_fifteen (r : Ireg) : (num r = 15#4) = False := eq_false (num_ne r)
theorem num_inj {r r' : Ireg} (h : num r = num r') : r = r' := by cases r <;> cases r' <;> first | rfl | contradiction
theorem fnum_inj {r r' : Freg} (h : fnum r = fnum r') : r = r' := by cases r <;> cases r' <;> first | rfl | contradiction

@[simp] theorem r_num (s : MState) (i : Ireg) : s.r (num i) = s.x (num i) := if_neg (num_ne i)

@[simp] theorem setR_x (s : MState) (i j : Ireg) (w : BitVec 32) :
    (s.setR (num i) w).x (num j) = if j = i then w else s.x (num j) := by
  simp only [MState.setR, upd]
  by_cases h : j = i
  · simp [h]
  · rw [if_neg h, if_neg fun e => h (num_inj e)]

@[simp] theorem setD_d (s : MState) (i j : Freg) (w : BitVec 64) :
    (s.setD (fnum i) w).d (fnum j) = if j = i then w else s.d (fnum j) := by
  simp only [MState.setD, upd]
  by_cases h : j = i
  · simp [h]
  · rw [if_neg h, if_neg fun e => h (fnum_inj e)]

theorem upper_lower (h : RepD A v d) : Rep A (Expanded.lower v) (low d) := by
  cases v with
  | Vfloat f =>
    rw [show d = _ from h]
    simp only [Expanded.lower, Rep, Float32'.to_of_bits]
    simp [low, I64.loword]
  | Vlong n => trivial
  | _ => exact h

theorem Core.of (h : Core A rs s) : Stands A (.of rs) s := by
  refine ⟨h, fun f => ?_⟩
  have := h.d f
  simp only [Expanded.Regs.of, Expanded.Regs.get, if_true]
  generalize rs (.FR f) = v at this
  cases v <;> try exact trivial
  rw [show s.d (fnum f) = _ from this]
  simp only [Expanded.upper, Rep, Float32'.to_of_bits]
  simp [high, I64.hiword, BitVec.extractLsb']

/-- The program counter and the memory do not matter. -/
theorem Core.congr (h : Core A rs s) (hrs : ∀ r, r ≠ .PC → rs' r = rs r) (hx : s'.x = s.x) (hd : s'.d = s.d)
    (hf : s'.flags = s.flags) : Core A rs' s' :=
  ⟨fun i => by rw [hrs _ (by simp), hx]; exact h.x i, fun f => by rw [hrs _ (by simp), hd]; exact h.d f,
    fun c => by rw [hrs _ (by simp), hf]; exact h.flags c⟩

theorem Core.setR (h : Core A rs s) (i : Ireg) (hv : Rep A v w) : Core A (set rs (.IR i) v) (s.setR (num i) w) := by
  refine ⟨fun j => ?_, fun f => by simpa [Asm.set, MState.setR] using h.d f, fun c => by simpa [Asm.set, MState.setR] using h.flags c⟩
  rw [setR_x]
  by_cases e : j = i
  · subst e; simpa [Asm.set] using hv
  · simpa [Asm.set, e] using h.x j

theorem Core.setD {d : BitVec 64} (h : Core A rs s) (f : Freg) (hv : RepD A v d) :
    Core A (set rs (.FR f) v) (s.setD (fnum f) d) := by
  refine ⟨fun j => by simpa [Asm.set, MState.setD] using h.x j, fun g => ?_, fun c => by simpa [Asm.set, MState.setD] using h.flags c⟩
  rw [setD_d]
  by_cases e : g = f
  · subst e; simpa [Asm.set] using hv
  · simpa [Asm.set, e] using h.d g

/-- A value that has its place in an S register. -/
def Narrow : Val → Prop
  | .Vfloat _ | .Vlong _ => False
  | _ => True

theorem Rep.narrow {d : BitVec 64} (h : Rep A v (low d)) (hv : Narrow v) : RepD A v d := by
  cases v <;> first | exact h | cases hv

theorem Core.setS (h : Core A rs s) (f : Freg) (hv : Rep A v w) (hn : Narrow v) :
    Core A (set rs (.FR f) v) (s.setS (fnum f) w) :=
  h.setD f (Rep.narrow (by rw [low_join]; exact hv) hn)

theorem Core.next (h : Core A rs s) : Core A (nextinstr rs) s.next :=
  h.congr (fun r hr => by simp [nextinstr, Asm.set, hr]) rfl rfl rfl

theorem Core.lose (h : Core A rs s) : Core A (undef_flags rs) s := ⟨h.x, h.d, .undef _ _⟩

theorem Core.forgetR (h : Core A rs s) (i : Ireg) : Core A (set rs (.IR i) .Vundef) s := by
  refine ⟨fun j => ?_, fun f => by simpa [Asm.set] using h.d f, fun c => by simpa [Asm.set] using h.flags c⟩
  by_cases e : j = i
  · subst e; simp only [Asm.set, if_true]; trivial
  · simpa [Asm.set, e] using h.x j

theorem Core.forgetD (h : Core A rs s) (f : Freg) : Core A (set rs (.FR f) .Vundef) s := by
  refine ⟨fun j => by simpa [Asm.set] using h.x j, fun g => ?_, fun c => by simpa [Asm.set] using h.flags c⟩
  by_cases e : g = f
  · subst e; simp only [Asm.set, if_true]; trivial
  · simpa [Asm.set, e] using h.d g

/-- New flags. -/
theorem Core.reflag {fl : Flags} (h : Core A rs s) (hrs : ∀ r, (∀ c, r ≠ .CR c) → rs' r = rs r) (hf : Match rs' fl) :
    Core A rs' { s with flags := fl } :=
  ⟨fun i => by rw [hrs _ (by simp)]; exact h.x i, fun f => by rw [hrs _ (by simp)]; exact h.d f, hf⟩

theorem compare_int_keeps {x y : Val} {vp : ValidPtr} (q : Preg) (h : ∀ c, q ≠ .CR c) : compare_int rs x y vp q = rs q := by
  cases q <;> first | rfl | exact absurd rfl (h _)

theorem addFlags_keeps {x y : Val} (q : Preg) (h : ∀ c, q ≠ .CR c) : addFlags rs x y q = rs q := by
  unfold addFlags
  split <;> cases q <;> first | rfl | exact absurd rfl (h _)

theorem compare_float_keeps {x y : Val} (q : Preg) (h : ∀ c, q ≠ .CR c) : compare_float rs x y q = rs q := by
  unfold compare_float
  split <;> cases q <;> first | rfl | exact absurd rfl (h _)

theorem compare_float32_keeps {x y : Val} (q : Preg) (h : ∀ c, q ≠ .CR c) : compare_float32 rs x y q = rs q := by
  unfold compare_float32
  split <;> cases q <;> first | rfl | exact absurd rfl (h _)

theorem Core.mono {A' : Place} (sub : ∀ b a, A b = some a → A' b = some a) (h : Core A rs s) : Core A' rs s :=
  ⟨fun r => (h.x r).mono sub, fun r => (h.d r).mono sub, h.flags⟩

theorem Stands.mono {A' : Place} (sub : ∀ b a, A b = some a → A' b = some a) (h : Stands A r s) : Stands A' r s :=
  ⟨h.core.mono sub, fun f => (h.upper f).mono sub⟩

/-! ## Instructions in sequence -/

/-- What an instruction with a condition does. -/
def perform (t : Target) (c : BitVec 4) (i : Inst) (s : MState) : Option MState :=
  if holds c s.flags then exec t i s else some s.next

/-- The bytes that an instruction loads: their address and number. -/
def loads (i : Inst) (s : MState) : Option (Address × Nat) :=
  match i with
  | .mem true byte up idx n _ o =>
    (match o with
      | .imm v => some (v.setWidth 32)
      | .shift m ty k => if m = 15 then none else shiftConst ty k.toNat (s.x m)).map fun offset =>
      ((indexed idx up (s.r n) offset).1, if byte then 1 else 4)
  | .half op up idx n _ o =>
    if op.load then
      (match o with
        | .imm v => some (v.setWidth 32)
        | .reg m => if m = 15 then none else some (s.x m)).map fun offset => ((indexed idx up (s.r n) offset).1, op.bytes)
    else none
  | .fmem true double up imm n _ =>
    let offset := imm.setWidth 32 <<< 2
    some (if up then s.r n + offset else s.r n - offset, if double then 8 else 4)
  | _ => none

/-- The instruction loads only what may be read. -/
def Reads (Z : Zones) (i : Inst) (s : MState) : Prop :=
  ∀ a n, loads i s = some (a, n) → ∀ k < n, Z.readable (a + BitVec.ofNat 32 k)

theorem Reads.none {i : Inst} (h : loads i s = none) : Reads Z i s := by
  intro a n e
  rw [h] at e
  contradiction

theorem Reads.of {i : Inst} {a : Address} {n : Nat} (h : loads i s = some (a, n)) (hr : ∀ k < n, Z.readable (a + BitVec.ofNat 32 k)) :
    Reads Z i s := by
  intro a' n' e
  cases h.symm.trans e
  exact hr

/-- The instruction `i`, which leads from `s` to `s'`, respects the rights. -/
structure Quiet (Z : Zones) (i : Inst) (s s' : MState) : Prop where
  keep : ∀ x, Z.fixed x → s'.mem x = s.mem x
  reads : Reads Z i s := by exact .none rfl

/-- Execution of the words `l` from address `base` on. The addresses `fixed`
    keep their contents. -/
inductive Run (t : Target) (Z : Zones) (l : List Item) (base : Address) : MState → MState → Prop where
  | done (s : MState) : Run t Z l base s s
  | step {s s₁ s₂ : MState} {c : BitVec 4} {i : Inst} (k : Nat) (hpc : s.pc = base + BitVec.ofNat 32 (4 * k))
      (hi : l[k]? = some (.inst c i)) (hc : c ≠ 15) (he : perform t c i s = some s₁)
      (quiet : Quiet Z i s s₁) (tail : Run t Z l base s₁ s₂) : Run t Z l base s s₂

theorem always_holds (f : Flags) : holds 14 f = true := by
  have h : parts 3 1 (14 : BitVec 4) = (7, 0) := by decide
  simp only [holds, h]
  rfl

theorem perform_always {i : Inst} (h : exec t i s = some s') : perform t 14 i s = some s' := by
  rw [perform, always_holds, if_pos rfl, h]

theorem next_pc (s : MState) : s.next.pc = s.pc + 4 := rfl

theorem Run.one {x : Inst} {l : List Item} (h : exec t x s = some s') (hl : l[0]? = some (always x))
    (quiet : Quiet Z x s s') : Run t Z l s.pc s s' :=
  .step 0 (by simp) hl (by decide) (perform_always h) quiet (.done _)

theorem Run.two {x y : Inst} {c d : BitVec 4} {l : List Item} (h₁ : perform t c x s = some s₁) (h₂ : perform t d y s₁ = some s₂)
    (hx : l[0]? = some (.inst c x)) (hy : l[1]? = some (.inst d y)) (hc : c ≠ 15) (hd : d ≠ 15) (hpc : s₁.pc = s.pc + 4)
    (k₁ : Quiet Z x s s₁) (k₂ : Quiet Z y s₁ s₂) : Run t Z l s.pc s s₂ :=
  .step 0 (by simp) hx hc h₁ k₁ (.step 1 hpc hy hd h₂ k₂ (.done _))

structure Start (A : Place) (Z : Zones) (r : Regs) (m : Mem) (s : MState) : Prop where
  regs : Stands A r s
  mem : MemRel A m s.mem
  layout : Layout A Z m

/-- The words `l` do what the instruction `i` does, if it is not a jump. -/
def Fits (A : Place) (Z : Zones) (t : Target) (i : Instruction) (l : List Item) (s : MState) (st : Expanded.State) : Prop :=
  ∃ s', Run t Z l s.pc s s' ∧ Start A Z st.regs st.m s' ∧ s'.pc = s.pc + BitVec.ofNat 32 (4 * words i)

/-- One word that works on registers. -/
theorem Fits.reg {x : Inst} {l : List Item} (st : Start A Z r m s) (hl : l = [always x]) (hw : words i = 1)
    (he : exec t x s = some s'.next) (hm : s'.mem = s.mem) (hpc : s'.pc = s.pc) (hc : Core A rs s')
    (hr : Reads Z x s := by exact .none rfl) : Fits A Z t i l s ⟨.of (nextinstr rs), m⟩ := by
  subst hl
  refine ⟨_, .one he rfl ⟨fun x _ => congrFun hm x, hr⟩, ⟨hc.next.of, ?_, st.layout⟩, ?_⟩
  · exact (show s'.mem = s.mem from hm) ▸ st.mem
  · rw [hw, next_pc, hpc]; rfl

end LCC.ARM.A32
