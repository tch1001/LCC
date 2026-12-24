/- Loads and stores. -/
import LCC.ARM.Machine.Floating

namespace LCC.ARM.A32
open Asm Preg
open Expanded (Regs)

variable {A : Place} {Z : Zones} {cfg : Config} {rs rs' : Regset} {r r' : Regs} {m m' : Mem} {s s' s₁ s₂ : MState}
  {v v₁ v₂ : Val} {w w₁ w₂ : BitVec 32} {i : Instruction} {t : Target} {l : List Item} {e : Env} {ge : Symbols} {fn : Function}
  {st' : Expanded.State} {d b : Ireg} {so : ShiftOp} {chunk : MemoryChunk} {up : Bool}

/-! ## Addresses -/

/-- A base with an offset added or subtracted. -/
def shifted (up : Bool) (base x : BitVec 32) : BitVec 32 := if up then base + x else base - x

theorem small_imm {n : Int32} {k : Nat} (h : n.toNat < 2 ^ k) (hk : k ≤ 32) : (n.setWidth k).setWidth 32 = n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt n.isLt]

theorem offset_rep (h : Core A rs s) {o : Offset} (ho : offsetOf so = some (up, o)) :
    ∃ x, (match o with
      | .imm v => some (v.setWidth 32)
      | .shift m ty k => if m = 15 then none else shiftConst ty k.toNat (s.x m)) = some x ∧
      ∀ v w, Rep A v w → Rep A (Val.add v (eval_shift_op so rs)) (shifted up w x) := by
  have shifts : ∀ {a : Ireg} {ty : BitVec 2} {n : Int32}, ((shift a ty n).map fun (r,t,k) => (true, Offset.shift r t k)) = some (up, o) →
      ((shift a ty n).map fun (r,t,k) => Operand.shift r t k) = operandOf so → ∃ x, (match o with
      | .imm v => some (v.setWidth 32)
      | .shift m ty k => if m = 15 then none else shiftConst ty k.toNat (s.x m)) = some x ∧
      ∀ v w, Rep A v w → Rep A (Val.add v (eval_shift_op so rs)) (shifted up w x) := by
    intro a ty n h₁ h₂
    obtain ⟨⟨q, ty', k⟩, hs, h₁⟩ := Option.map_eq_some_iff.mp h₁
    cases h₁
    rw [hs] at h₂
    obtain ⟨x, hx, hr⟩ := operand_rep h h₂.symm
    obtain ⟨rfl, -⟩ := shift_some hs
    simp only [operand, r_num] at hx
    exact ⟨x, by simpa [num_ne] using hx, fun v w hv => hv.add hr⟩
  cases so with
  | SOimm n =>
    have ho : (if n.toNat < 4096 then some (true, Offset.imm (n.setWidth 12))
      else if (-n).toNat < 4096 then some (false, .imm ((-n).setWidth 12)) else none) = some (up, o) := ho
    split at ho
    · rename_i hn
      cases ho
      refine ⟨_, rfl, fun v w hv => ?_⟩
      rw [small_imm (k := 12) hn (by decide)]
      exact hv.add (.int n)
    · split at ho <;> cases ho
      rename_i hn
      refine ⟨_, rfl, fun v w hv => ?_⟩
      rw [small_imm (k := 12) hn (by decide)]
      simp only [shifted, Bool.false_eq_true, if_false]
      rw [show w - -n = w + n by rw [BitVec.sub_eq_add_neg, BitVec.neg_neg]]
      exact hv.add (.int n)
  | SOreg a =>
    cases ho
    refine ⟨s.x (num a), by simp [shiftConst], fun v w hv => hv.add (h.x a)⟩
  | SOlsl a n => exact shifts ho rfl
  | SOlsr a n => exact shifts ho rfl
  | SOasr a n => exact shifts ho rfl
  | SOror a n => exact shifts ho rfl

theorem offset8_rep (h : Core A rs s) {o : Offset8} (ho : offset8Of so = some (up, o)) :
    ∃ x, (match o with
      | .imm v => some (v.setWidth 32)
      | .reg m => if m = 15 then none else some (s.x m)) = some x ∧
      ∀ v w, Rep A v w → Rep A (Val.add v (eval_shift_op so rs)) (shifted up w x) := by
  cases so <;> try contradiction
  case SOimm n =>
    have ho : (if n.toNat < 256 then some (true, Offset8.imm (n.setWidth 8))
      else if (-n).toNat < 256 then some (false, .imm ((-n).setWidth 8)) else none) = some (up, o) := ho
    split at ho
    · rename_i hn
      cases ho
      refine ⟨_, rfl, fun v w hv => ?_⟩
      rw [small_imm (k := 8) hn (by decide)]
      exact hv.add (.int n)
    · split at ho <;> cases ho
      rename_i hn
      refine ⟨_, rfl, fun v w hv => ?_⟩
      rw [small_imm (k := 8) hn (by decide)]
      simp only [shifted, Bool.false_eq_true, if_false]
      rw [show w - -n = w + n by rw [BitVec.sub_eq_add_neg, BitVec.neg_neg]]
      exact hv.add (.int n)
  case SOreg a =>
    cases ho
    exact ⟨s.x (num a), by simp, fun v w hv => hv.add (h.x a)⟩

theorem offsetFloat_rep {n : Int32} {o : BitVec 8} (ho : offsetFloat n = some (up, o)) (h : Rep A v w) :
    Rep A (Val.add v (.Vint n)) (shifted up w (o.setWidth 32 <<< 2)) := by
  unfold offsetFloat at ho
  split at ho
  · rename_i hn
    cases ho
    rw [hn]
    exact h.add (.int n)
  · split at ho <;> cases ho
    rename_i hn
    rw [hn]
    simp only [shifted, Bool.false_eq_true, if_false]
    rw [show w - -n = w + n by rw [BitVec.sub_eq_add_neg, BitVec.neg_neg]]
    exact h.add (.int n)

/-! ## Execution -/

theorem exec_mem {load byte : Bool} {idx : Index} {o : Offset} {x : BitVec 32} (hx : (match o with
      | .imm v => some (v.setWidth 32)
      | .shift m ty k => if m = 15 then none else shiftConst ty k.toNat (s.x m)) = some x) :
    exec t (.mem load byte up idx (num b) (num d) o) s =
      (transfer s load (if byte then 1 else 4) (BitVec.ofNat 32) idx up (num b) (num d) x).bind fun s' => some s'.next := by
  cases o with
  | imm v => cases hx; rfl
  | shift q ty k =>
    by_cases hq : q = 15
    · simp [hq] at hx
    · simp only [hq, if_false] at hx
      simp only [exec, hq, if_false, hx]
      rfl

theorem exec_half {op : Half} {idx : Index} {o : Offset8} {x : BitVec 32} (hx : (match o with
      | .imm v => some (v.setWidth 32)
      | .reg m => if m = 15 then none else some (s.x m)) = some x) :
    exec t (.half op up idx (num b) (num d) o) s =
      (transfer s op.load op.bytes op.extend idx up (num b) (num d) x).bind fun s' => some s'.next := by
  cases o with
  | imm v => cases hx; rfl
  | reg q =>
    by_cases hq : q = 15
    · simp [hq] at hx
    · simp only [hq, if_false] at hx
      cases hx
      simp only [exec, hq, if_false]
      rfl

theorem loads_mem {byte : Bool} {idx : Index} {o : Offset} {x : BitVec 32} (hx : (match o with
      | .imm v => some (v.setWidth 32)
      | .shift m ty k => if m = 15 then none else shiftConst ty k.toNat (s.x m)) = some x) :
    loads (.mem true byte up idx (num b) (num d) o) s = some ((indexed idx up (s.x (num b)) x).1, if byte then 1 else 4) := by
  simp only [loads, r_num]
  exact congrArg (Option.map _) hx

theorem loads_half {op : Half} {idx : Index} {o : Offset8} {x : BitVec 32} (load : op.load = true) (hx : (match o with
      | .imm v => some (v.setWidth 32)
      | .reg m => if m = 15 then none else some (s.x m)) = some x) :
    loads (.half op up idx (num b) (num d) o) s = some ((indexed idx up (s.x (num b)) x).1, op.bytes) := by
  simp only [loads, r_num, load, if_true]
  exact congrArg (Option.map _) hx

theorem transfer_off {n : Nat} {ext : Nat → BitVec 32} {load : Bool} {x : BitVec 32}
    (al : aligned (shifted up (s.x (num b)) x) n = true) :
    transfer s load n ext .off up (num b) (num d) x = some (if load then s.setR (num d) (ext (readBytes s.mem (shifted up (s.x (num b)) x) n))
      else { s with mem := writeBytes s.mem (shifted up (s.x (num b)) x) n ((s.x (num d)).setWidth 64) }) := by
  unfold shifted at *
  simp [transfer, indexed, al]

theorem transfer_post {n : Nat} {ext : Nat → BitVec 32} {load : Bool} {x : BitVec 32} (al : aligned (s.x (num b)) n = true) (ne : d ≠ b) :
    transfer s load n ext .post up (num b) (num d) x = some ((if load then s.setR (num d) (ext (readBytes s.mem (s.x (num b)) n))
      else { s with mem := writeBytes s.mem (s.x (num b)) n ((s.x (num d)).setWidth 64) }).setR (num b) (shifted up (s.x (num b)) x)) := by
  have : num b ≠ num d := fun h => ne (num_inj h).symm
  unfold shifted
  simp [transfer, indexed, al, this]

/-! ## Steps -/

/-- One word that writes memory. -/
theorem Fits.store {x : Inst} {mem : Memory} (st : Start A Z r m s) (hl : l = [always x]) (hw : words i = 1)
    (he : exec t x s = some s'.next) (hmem : s'.mem = mem) (hpc : s'.pc = s.pc) (hc : Core A rs s')
    (hm : MemRel A m' mem ∧ Layout A Z m' ∧ ∀ x, Z.fixed x → mem x = s.mem x) (hr : Reads Z x s := by exact .none rfl) :
    Fits A Z t i l s ⟨.of (nextinstr rs), m'⟩ := by
  subst hl hmem
  refine ⟨_, .one he rfl ⟨hm.2.2, hr⟩, ⟨hc.next.of, hm.1, hm.2.1⟩, ?_⟩
  rw [hw, next_pc, hpc]; rfl

theorem bind_twice {X α β : Type} {x : Option X} {g : X → α} {k : α → β} {y : β}
    (h : (x.bind fun v => some (g v)).bind (fun t => some (k t)) = some y) : ∃ v, x = some v ∧ y = k (g v) := by
  cases x with
  | none => contradiction
  | some v => exact ⟨v, rfl, (Option.some.inj h).symm⟩

theorem Core.memory (h : Core A rs s) (mem : Memory) : Core A rs { s with mem := mem } := ⟨h.x, h.d, h.flags⟩

theorem Fits.stored {x : Inst} {mem : Memory} (st : Start A Z r m s) (hl : l = [always x]) (hw : words i = 1)
    (hm : MemRel A m' mem ∧ Layout A Z m' ∧ ∀ x, Z.fixed x → mem x = s.mem x)
    (he : exec t x s = some ({ s with mem := mem } : MState).next) (hr : Reads Z x s := by exact .none rfl) :
    Fits A Z t i l s ⟨.of (nextinstr r.rs), m'⟩ :=
  .store st hl hw he rfl rfl (st.regs.core.memory _) hm hr

theorem Fits.stored_set {x : Inst} {mem : Memory} (st : Start A Z r m s) (hl : l = [always x]) (hw : words i = 1)
    (hm : MemRel A m' mem ∧ Layout A Z m' ∧ ∀ x, Z.fixed x → mem x = s.mem x) (hv : Rep A v w)
    (he : exec t x s = some (({ s with mem := mem } : MState).setR (num b) w).next) (hr : Reads Z x s := by exact .none rfl) :
    Fits A Z t i l s ⟨.of (nextinstr (set r.rs (.IR b) v)), m'⟩ :=
  .store st hl hw he rfl rfl ((st.regs.core.memory _).setR b hv) hm hr

theorem Fits.set2 {x : Inst} (st : Start A Z r m s) (hl : l = [always x]) (hw : words i = 1)
    (h₁ : Rep A v₁ w₁) (h₂ : Rep A v₂ w₂) (he : exec t x s = some ((s.setR (num d) w₁).setR (num b) w₂).next) (hr : Reads Z x s := by exact .none rfl) :
    Fits A Z t i l s ⟨.of (nextinstr (set (set r.rs (.IR d) v₁) (.IR b) v₂)), m⟩ :=
  .reg st hl hw he rfl rfl ((st.regs.core.setR d h₁).setR b h₂) hr

/-- Loads of a word or a byte. -/
theorem ldr_fits (st : Start A Z r m s) (little : cfg.big_endian = false) {byte : Bool} (hw : words i = 1)
    (hl : access true byte .off d b so = some l) (hc : size_chunk_nat chunk = if byte then 1 else 4)
    (plain : ∀ r, loaded chunk r = BitVec.ofNat 32 r) (hb : chunk ≠ .Mbool)
    (h : Memory.loadv cfg chunk m (Val.add (r.rs (.IR b)) (eval_shift_op so r.rs)) = some v) :
    Fits A Z t i l s ⟨.of (nextinstr (set r.rs (.IR d) v)), m⟩ := by
  obtain ⟨⟨up, o⟩, ho, hl⟩ := Option.bind_eq_some_iff.mp hl
  obtain ⟨x, hx, addr⟩ := offset_rep st.regs.core ho
  have addr := addr _ _ (st.regs.core.x b)
  have small : size_chunk_nat chunk ≤ 4 := by rw [hc]; split <;> decide
  have al := st.layout.load_aligned h addr
  rw [alignment, Nat.min_eq_left small, hc] at al
  have hv := st.mem.load little h addr small hb
  rw [plain, hc] at hv
  exact set_fits st hw (Option.some.inj hl).symm (by rw [exec_mem hx, transfer_off al]; rfl) hv (.of (loads_mem hx) (hc ▸ st.layout.load h addr))

theorem str_fits (st : Start A Z r m s) (little : cfg.big_endian = false) {byte : Bool} (hw : words i = 1)
    (hl : access false byte .off d b so = some l) (hc : size_chunk_nat chunk = if byte then 1 else 4)
    (h : Memory.storev cfg chunk m (Val.add (r.rs (.IR b)) (eval_shift_op so r.rs)) (r.rs (.IR d)) = some m') :
    Fits A Z t i l s ⟨.of (nextinstr r.rs), m'⟩ := by
  obtain ⟨⟨up, o⟩, ho, hl⟩ := Option.bind_eq_some_iff.mp hl
  obtain ⟨x, hx, addr⟩ := offset_rep st.regs.core ho
  have addr := addr _ _ (st.regs.core.x b)
  have small : size_chunk_nat chunk ≤ 4 := by rw [hc]; split <;> decide
  have al := st.layout.store_aligned h addr
  rw [alignment, Nat.min_eq_left small, hc] at al
  have hm := st.mem.store little st.layout h addr (st.regs.core.x d) small
  rw [hc] at hm
  exact .stored st (Option.some.inj hl).symm hw hm (by rw [exec_mem hx, transfer_off al]; rfl)

theorem ldrh_fits (st : Start A Z r m s) (little : cfg.big_endian = false) {op : Half} (hw : words i = 1)
    (hl : accessHalf op .off d b so = some l) (load : op.load = true) (hc : size_chunk_nat chunk = op.bytes)
    (plain : ∀ r, loaded chunk r = op.extend r) (hb : chunk ≠ .Mbool)
    (h : Memory.loadv cfg chunk m (Val.add (r.rs (.IR b)) (eval_shift_op so r.rs)) = some v) :
    Fits A Z t i l s ⟨.of (nextinstr (set r.rs (.IR d) v)), m⟩ := by
  obtain ⟨⟨up, o⟩, ho, hl⟩ := Option.bind_eq_some_iff.mp hl
  obtain ⟨x, hx, addr⟩ := offset8_rep st.regs.core ho
  have addr := addr _ _ (st.regs.core.x b)
  have small : size_chunk_nat chunk ≤ 4 := by rw [hc]; cases op <;> decide
  have al := st.layout.load_aligned h addr
  rw [alignment, Nat.min_eq_left small, hc] at al
  have hv := st.mem.load little h addr small hb
  rw [plain, hc] at hv
  exact set_fits st hw (Option.some.inj hl).symm (by rw [exec_half hx, transfer_off al, load]; rfl) hv
    (.of (loads_half load hx) (hc ▸ st.layout.load h addr))

theorem strh_fits (st : Start A Z r m s) (little : cfg.big_endian = false) (hw : words i = 1)
    (hl : accessHalf .strh .off d b so = some l) (hc : size_chunk_nat chunk = 2)
    (h : Memory.storev cfg chunk m (Val.add (r.rs (.IR b)) (eval_shift_op so r.rs)) (r.rs (.IR d)) = some m') :
    Fits A Z t i l s ⟨.of (nextinstr r.rs), m'⟩ := by
  obtain ⟨⟨up, o⟩, ho, hl⟩ := Option.bind_eq_some_iff.mp hl
  obtain ⟨x, hx, addr⟩ := offset8_rep st.regs.core ho
  have addr := addr _ _ (st.regs.core.x b)
  have small : size_chunk_nat chunk ≤ 4 := by rw [hc]; decide
  have al := st.layout.store_aligned h addr
  rw [alignment, Nat.min_eq_left small, hc] at al
  have hm := st.mem.store little st.layout h addr (st.regs.core.x d) small
  rw [hc] at hm
  exact .stored st (Option.some.inj hl).symm hw hm (by rw [exec_half hx, transfer_off (n := Half.bytes .strh) al]; rfl)

/-! ## Accesses that move the base -/

theorem ldr_post_fits (st : Start A Z r m s) (little : cfg.big_endian = false) {byte : Bool} (hw : words i = 1)
    (hl : access true byte .post d b so = some l) (hc : size_chunk_nat chunk = if byte then 1 else 4)
    (plain : ∀ r, loaded chunk r = BitVec.ofNat 32 r) (hb : chunk ≠ .Mbool) (ne : d ≠ b)
    (h : Memory.loadv cfg chunk m (r.rs (.IR b)) = some v) :
    Fits A Z t i l s ⟨.of (nextinstr (set (set r.rs (.IR d) v) (.IR b) (Val.add (r.rs (.IR b)) (eval_shift_op so r.rs)))), m⟩ := by
  obtain ⟨⟨up, o⟩, ho, hl⟩ := Option.bind_eq_some_iff.mp hl
  obtain ⟨x, hx, addr⟩ := offset_rep st.regs.core ho
  have base := st.regs.core.x b
  have small : size_chunk_nat chunk ≤ 4 := by rw [hc]; split <;> decide
  have al := st.layout.load_aligned h base
  rw [alignment, Nat.min_eq_left small, hc] at al
  have hv := st.mem.load little h base small hb
  rw [plain, hc] at hv
  exact .set2 st (Option.some.inj hl).symm hw hv (addr _ _ base) (by rw [exec_mem hx, transfer_post al ne]; rfl)
    (.of (loads_mem hx) (hc ▸ st.layout.load h base))

theorem str_post_fits (st : Start A Z r m s) (little : cfg.big_endian = false) {byte : Bool} (hw : words i = 1)
    (hl : access false byte .post d b so = some l) (hc : size_chunk_nat chunk = if byte then 1 else 4) (ne : d ≠ b)
    (h : Memory.storev cfg chunk m (r.rs (.IR b)) (r.rs (.IR d)) = some m') :
    Fits A Z t i l s ⟨.of (nextinstr (set r.rs (.IR b) (Val.add (r.rs (.IR b)) (eval_shift_op so r.rs)))), m'⟩ := by
  obtain ⟨⟨up, o⟩, ho, hl⟩ := Option.bind_eq_some_iff.mp hl
  obtain ⟨x, hx, addr⟩ := offset_rep st.regs.core ho
  have base := st.regs.core.x b
  have small : size_chunk_nat chunk ≤ 4 := by rw [hc]; split <;> decide
  have al := st.layout.store_aligned h base
  rw [alignment, Nat.min_eq_left small, hc] at al
  have hm := st.mem.store little st.layout h base (st.regs.core.x d) small
  rw [hc] at hm
  exact .stored_set st (Option.some.inj hl).symm hw hm (addr _ _ base) (by rw [exec_mem hx, transfer_post al ne]; rfl)

theorem ldrh_post_fits (st : Start A Z r m s) (little : cfg.big_endian = false) (hw : words i = 1)
    (hl : accessHalf .ldrh .post d b so = some l) (ne : d ≠ b)
    (h : Memory.loadv cfg .Mint16unsigned m (r.rs (.IR b)) = some v) :
    Fits A Z t i l s ⟨.of (nextinstr (set (set r.rs (.IR d) v) (.IR b) (Val.add (r.rs (.IR b)) (eval_shift_op so r.rs)))), m⟩ := by
  obtain ⟨⟨up, o⟩, ho, hl⟩ := Option.bind_eq_some_iff.mp hl
  obtain ⟨x, hx, addr⟩ := offset8_rep st.regs.core ho
  have base := st.regs.core.x b
  have al : aligned _ 2 = true := st.layout.load_aligned h base
  have hv := st.mem.load little h base (by decide) (by decide)
  exact .set2 st (Option.some.inj hl).symm hw hv (addr _ _ base) (by rw [exec_half hx, transfer_post (n := Half.bytes .ldrh) al ne]; rfl)
    (.of (loads_half rfl hx) (st.layout.load h base))

theorem strh_post_fits (st : Start A Z r m s) (little : cfg.big_endian = false) (hw : words i = 1)
    (hl : accessHalf .strh .post d b so = some l) (ne : d ≠ b)
    (h : Memory.storev cfg .Mint16unsigned m (r.rs (.IR b)) (r.rs (.IR d)) = some m') :
    Fits A Z t i l s ⟨.of (nextinstr (set r.rs (.IR b) (Val.add (r.rs (.IR b)) (eval_shift_op so r.rs)))), m'⟩ := by
  obtain ⟨⟨up, o⟩, ho, hl⟩ := Option.bind_eq_some_iff.mp hl
  obtain ⟨x, hx, addr⟩ := offset8_rep st.regs.core ho
  have base := st.regs.core.x b
  have al : aligned _ 2 = true := st.layout.store_aligned h base
  have hm := st.mem.store little st.layout h base (st.regs.core.x d) (by decide)
  exact .stored_set st (Option.some.inj hl).symm hw hm (addr _ _ base) (by rw [exec_half hx, transfer_post (n := Half.bytes .strh) al ne]; rfl)

/-! ## Floating point -/

theorem loadv_single_narrow (h : Memory.loadv cfg .Mfloat32 m v₁ = some v) : Narrow v := by
  cases v₁ <;> try contradiction
  simp only [Memory.loadv, Memory.load] at h
  split at h <;> try contradiction
  obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.mp h
  unfold Target.decode_val
  cases proj_bytes l <;> trivial

theorem exec_fmem {load double : Bool} {f : Freg} {o : BitVec 8} (al : aligned (shifted up (s.x (num b)) (o.setWidth 32 <<< 2)) 4 = true) :
    exec t (.fmem load double up o (num b) (fnum f)) s = some (if load then
      (if double then s.setD (fnum f) (BitVec.ofNat 64 (readBytes s.mem (shifted up (s.x (num b)) (o.setWidth 32 <<< 2)) 8))
        else s.setS (fnum f) (BitVec.ofNat 32 (readBytes s.mem (shifted up (s.x (num b)) (o.setWidth 32 <<< 2)) 4)))
      else { s with mem := writeBytes s.mem (shifted up (s.x (num b)) (o.setWidth 32 <<< 2)) (if double then 8 else 4) (s.d (fnum f)) }).next := by
  unfold shifted at *
  simp only [exec, r_num, al, Bool.true_eq_false, if_false]

theorem loads_fmem {double : Bool} {f : Freg} {o : BitVec 8} : loads (.fmem true double up o (num b) (fnum f)) s =
    some (shifted up (s.x (num b)) (o.setWidth 32 <<< 2), if double then 8 else 4) := by
  simp only [loads, r_num]; rfl

theorem fldd_fits (st : Start A Z r m s) (little : cfg.big_endian = false) {f : Freg} {n : Int32} (hw : words i = 1)
    (hl : accessFloat true true f b n = some l) (hc : chunk = .Mfloat64 ∨ chunk = .Many64)
    (h : Memory.loadv cfg chunk m (Val.add (r.rs (.IR b)) (.Vint n)) = some v) :
    Fits A Z t i l s ⟨.of (nextinstr (set r.rs (.FR f) v)), m⟩ := by
  obtain ⟨⟨up, o⟩, ho, hl⟩ := Option.bind_eq_some_iff.mp hl
  have addr := offsetFloat_rep ho (st.regs.core.x b)
  have al : A32.aligned (shifted up (s.x (num b)) (o.setWidth 32 <<< 2)) 4 = true := by
    have := st.layout.load_aligned h addr
    rcases hc with rfl | rfl <;> exact this
  exact setD_fits st hw (Option.some.inj hl).symm (by rw [exec_fmem al]; rfl) (st.mem.loadD little h addr hc)
    (.of loads_fmem (by have := st.layout.load h addr; rcases hc with rfl | rfl <;> exact this))

theorem flds_fits (st : Start A Z r m s) (little : cfg.big_endian = false) {f : Freg} {n : Int32} (hw : words i = 1)
    (hl : accessFloat true false f b n = some l)
    (h : Memory.loadv cfg .Mfloat32 m (Val.add (r.rs (.IR b)) (.Vint n)) = some v) :
    Fits A Z t i l s ⟨.of (nextinstr (set r.rs (.FR f) v)), m⟩ := by
  obtain ⟨⟨up, o⟩, ho, hl⟩ := Option.bind_eq_some_iff.mp hl
  have addr := offsetFloat_rep ho (st.regs.core.x b)
  have al : aligned _ 4 = true := st.layout.load_aligned h addr
  exact setS_fits st hw (Option.some.inj hl).symm (by rw [exec_fmem al]; rfl) (st.mem.load little h addr (by decide) (by decide))
    (loadv_single_narrow h) (.of loads_fmem (st.layout.load h addr))

theorem fst_fits (st : Start A Z r m s) (little : cfg.big_endian = false) {f : Freg} {n : Int32} {double : Bool} (hw : words i = 1)
    (hl : accessFloat false double f b n = some l) (hc : chunk = .Mfloat32 ∨ chunk = .Mfloat64 ∨ chunk = .Many64)
    (hd : size_chunk_nat chunk = if double then 8 else 4)
    (h : Memory.storev cfg chunk m (Val.add (r.rs (.IR b)) (.Vint n)) (r.rs (.FR f)) = some m') :
    Fits A Z t i l s ⟨.of (nextinstr r.rs), m'⟩ := by
  obtain ⟨⟨up, o⟩, ho, hl⟩ := Option.bind_eq_some_iff.mp hl
  have addr := offsetFloat_rep ho (st.regs.core.x b)
  have al : A32.aligned (shifted up (s.x (num b)) (o.setWidth 32 <<< 2)) 4 = true := by
    have := st.layout.store_aligned h addr
    rcases hc with rfl | rfl | rfl <;> exact this
  have hm := st.mem.storeD little st.layout h addr (st.regs.core.d f) hc
  rw [hd] at hm
  exact .stored st (Option.some.inj hl).symm hw hm (by rw [exec_fmem al]; rfl)

/-! ## All instructions -/

def memory : Instruction → Bool
  | .Pldr .. | .Pldr_a .. | .Pldrb .. | .Pldrh .. | .Pldrsb .. | .Pldrsh .. | .Pstr .. | .Pstr_a .. | .Pstrb .. | .Pstrh .. | .Pldr_p ..
  | .Pldrb_p .. | .Pldrh_p .. | .Pstr_p .. | .Pstrb_p .. | .Pstrh_p .. | .Pfldd .. | .Pfldd_a .. | .Pflds .. | .Pfstd .. | .Pfstd_a ..
  | .Pfsts .. | .Ppush .. => true
  | _ => false

theorem loadPost_some {c : MemoryChunk} {t : Asm.State} (h : Expanded.loadPost cfg c d b so rs m = some t) :
    d ≠ b ∧ ∃ v, Memory.loadv cfg c m (rs (.IR b)) = some v ∧
      t = ⟨nextinstr (set (set rs (.IR d) v) (.IR b) (Val.add (rs (.IR b)) (eval_shift_op so rs))), m⟩ := by
  unfold Expanded.loadPost at h
  split at h
  · contradiction
  · obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨by assumption, v, hv, (Option.some.inj h).symm⟩

theorem storePost_some {c : MemoryChunk} {t : Asm.State} (h : Expanded.storePost cfg c d b so rs m = some t) :
    d ≠ b ∧ ∃ m', Memory.storev cfg c m (rs (.IR b)) (rs (.IR d)) = some m' ∧
      t = ⟨nextinstr (set rs (.IR b) (Val.add (rs (.IR b)) (eval_shift_op so rs))), m'⟩ := by
  unfold Expanded.storePost at h
  split at h
  · contradiction
  · obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨by assumption, v, hv, (Option.some.inj h).symm⟩

theorem orElse_none {α : Type} {x : Option α} {β : Type} {k : α → β} {y : β}
    (h : ((x.orElse fun _ => none).bind fun t => some (k t)) = some y) : ∃ t, x = some t ∧ y = k t := by
  cases x with
  | none => contradiction
  | some v => exact ⟨v, rfl, (Option.some.inj h).symm⟩

theorem Rep.offset_ptr {k : Int32} (h : Rep A v w) : Rep A (Val.offset_ptr v k) (w + k) := by
  cases v <;> try trivial
  obtain ⟨a, ha, rfl⟩ := h
  exact ⟨a, ha, by simp only [I32.add, BitVec.add_assoc]⟩

theorem memory_step (st : Start A Z r m s) (little : cfg.big_endian = false) (hi : memory i = true) (hl : lower e s.pc i = some l)
    (h : Expanded.exec cfg ge fn i ⟨r,m⟩ = some st') : Fits A Z cfg.target i l s st' := by
  cases i <;> first | contradiction | skip
  case Pldr d b so =>
    obtain ⟨v, hv, rfl⟩ := bind_twice (x := Memory.loadv cfg .Mint32 m _) h
    exact ldr_fits st little rfl hl rfl (fun _ => rfl) (by decide) hv
  case Pldr_a d b so =>
    obtain ⟨v, hv, rfl⟩ := bind_twice (x := Memory.loadv cfg .Many32 m _) h
    exact ldr_fits st little rfl hl rfl (fun _ => rfl) (by decide) hv
  case Pldrb d b so =>
    obtain ⟨v, hv, rfl⟩ := bind_twice (x := Memory.loadv cfg .Mint8unsigned m _) h
    exact ldr_fits st little rfl hl rfl (fun _ => rfl) (by decide) hv
  case Pldrh d b so =>
    obtain ⟨v, hv, rfl⟩ := bind_twice (x := Memory.loadv cfg .Mint16unsigned m _) h
    exact ldrh_fits st little rfl hl rfl rfl (fun _ => rfl) (by decide) hv
  case Pldrsb d b so =>
    obtain ⟨v, hv, rfl⟩ := bind_twice (x := Memory.loadv cfg .Mint8signed m _) h
    exact ldrh_fits st little rfl hl rfl rfl (fun _ => rfl) (by decide) hv
  case Pldrsh d b so =>
    obtain ⟨v, hv, rfl⟩ := bind_twice (x := Memory.loadv cfg .Mint16signed m _) h
    exact ldrh_fits st little rfl hl rfl rfl (fun _ => rfl) (by decide) hv
  case Pstr d b so =>
    obtain ⟨v, hv, rfl⟩ := bind_twice (x := Memory.storev cfg .Mint32 m _ _) h
    exact str_fits st little rfl hl rfl hv
  case Pstr_a d b so =>
    obtain ⟨v, hv, rfl⟩ := bind_twice (x := Memory.storev cfg .Many32 m _ _) h
    exact str_fits st little rfl hl rfl hv
  case Pstrb d b so =>
    obtain ⟨v, hv, rfl⟩ := bind_twice (x := Memory.storev cfg .Mint8unsigned m _ _) h
    exact str_fits st little rfl hl rfl hv
  case Pstrh d b so =>
    obtain ⟨v, hv, rfl⟩ := bind_twice (x := Memory.storev cfg .Mint16unsigned m _ _) h
    exact strh_fits st little rfl hl rfl hv
  case Pldr_p d b so =>
    obtain ⟨_, h', rfl⟩ := orElse_none (x := Expanded.loadPost cfg .Mint32 d b so r.rs m) h
    obtain ⟨ne, v, hv, rfl⟩ := loadPost_some h'
    exact ldr_post_fits st little rfl hl rfl (fun _ => rfl) (by decide) ne hv
  case Pldrb_p d b so =>
    obtain ⟨_, h', rfl⟩ := orElse_none (x := Expanded.loadPost cfg .Mint8unsigned d b so r.rs m) h
    obtain ⟨ne, v, hv, rfl⟩ := loadPost_some h'
    exact ldr_post_fits st little rfl hl rfl (fun _ => rfl) (by decide) ne hv
  case Pldrh_p d b so =>
    obtain ⟨_, h', rfl⟩ := orElse_none (x := Expanded.loadPost cfg .Mint16unsigned d b so r.rs m) h
    obtain ⟨ne, v, hv, rfl⟩ := loadPost_some h'
    exact ldrh_post_fits st little rfl hl ne hv
  case Pstr_p d b so =>
    obtain ⟨_, h', rfl⟩ := orElse_none (x := Expanded.storePost cfg .Mint32 d b so r.rs m) h
    obtain ⟨ne, v, hv, rfl⟩ := storePost_some h'
    exact str_post_fits st little rfl hl rfl ne hv
  case Pstrb_p d b so =>
    obtain ⟨_, h', rfl⟩ := orElse_none (x := Expanded.storePost cfg .Mint8unsigned d b so r.rs m) h
    obtain ⟨ne, v, hv, rfl⟩ := storePost_some h'
    exact str_post_fits st little rfl hl rfl ne hv
  case Pstrh_p d b so =>
    obtain ⟨_, h', rfl⟩ := orElse_none (x := Expanded.storePost cfg .Mint16unsigned d b so r.rs m) h
    obtain ⟨ne, v, hv, rfl⟩ := storePost_some h'
    exact strh_post_fits st little rfl hl ne hv
  case Pfldd f b n =>
    obtain ⟨v, hv, rfl⟩ := bind_twice (x := Memory.loadv cfg .Mfloat64 m _) h
    exact fldd_fits st little rfl hl (.inl rfl) hv
  case Pfldd_a f b n =>
    obtain ⟨v, hv, rfl⟩ := bind_twice (x := Memory.loadv cfg .Many64 m _) h
    exact fldd_fits st little rfl hl (.inr rfl) hv
  case Pflds f b n =>
    obtain ⟨v, hv, rfl⟩ := bind_twice (x := Memory.loadv cfg .Mfloat32 m _) h
    exact flds_fits st little rfl hl hv
  case Pfstd f b n =>
    obtain ⟨v, hv, rfl⟩ := bind_twice (x := Memory.storev cfg .Mfloat64 m _ _) h
    exact fst_fits st little rfl hl (.inr (.inl rfl)) rfl hv
  case Pfstd_a f b n =>
    obtain ⟨v, hv, rfl⟩ := bind_twice (x := Memory.storev cfg .Many64 m _ _) h
    exact fst_fits st little rfl hl (.inr (.inr rfl)) rfl hv
  case Pfsts f b n =>
    obtain ⟨v, hv, rfl⟩ := bind_twice (x := Memory.storev cfg .Mfloat32 m _ _) h
    exact fst_fits st little rfl hl (.inl rfl) rfl hv
  case Ppush regs =>
    match regs, hl with
    | [q], hl =>
      have hl : (if q = .IR13 then none else some [always (.mem false false false .pre 13 (num q) (.imm 4))]) = some l := hl
      by_cases ne : q = .IR13
      · rw [if_pos ne] at hl; cases hl
      rw [if_neg ne] at hl
      cases hl
      obtain ⟨_, h', rfl⟩ := orElse_none (x := do
        let sp := Val.offset_ptr (r.rs (.IR .IR13)) (I32.repr (-4 * ([q] : List Ireg).length))
        let m' ← Expanded.push cfg r.rs [q] sp m
        return (⟨nextinstr (set r.rs (.IR .IR13) sp), m'⟩ : Asm.State)) h
      obtain ⟨m₁, hp, h'⟩ := Option.bind_eq_some_iff.mp h'
      cases h'
      obtain ⟨m₂, hm, hp⟩ := Option.bind_eq_some_iff.mp hp
      cases hp
      have addr : Rep A (Val.offset_ptr (r.rs (.IR .IR13)) (I32.repr (-4 * ([q] : List Ireg).length))) (s.x (num .IR13) - 4) := by
        have := (st.regs.core.x .IR13).offset_ptr (k := I32.repr (-4 * ([q] : List Ireg).length))
        rwa [show I32.repr (-4 * (([q] : List Ireg).length : Int)) = -4#32 from rfl, ← BitVec.sub_eq_add_neg] at this
      have al : aligned _ 4 = true := st.layout.store_aligned hm addr
      have store := st.mem.store little st.layout hm addr (st.regs.core.x q) (by decide)
      have hne : num .IR13 ≠ num q := fun h => ne (num_inj h).symm
      refine .store (s' := ({ s with mem := writeBytes s.mem (s.x (num .IR13) - 4) 4 ((s.x (num q)).setWidth 64) } : MState).setR (num .IR13) (s.x (num .IR13) - 4))
        st rfl rfl ?_ rfl rfl ((st.regs.core.memory _).setR .IR13 addr) store
      have hx := exec_mem (t := cfg.target) (s := s) (load := false) (byte := false) (up := false) (idx := .pre) (b := .IR13) (d := q) (o := .imm 4)
        (x := 4) rfl
      refine hx.trans ?_
      have al' : aligned (s.x (num .IR13) - 4#32) 4 = true := al
      simp [transfer, indexed, al', hne]

end LCC.ARM.A32
