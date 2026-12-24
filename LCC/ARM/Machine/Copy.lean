/- Copies of memory blocks. In expanded assembly the load and the store are
   one step on bytes. The machine has these bytes in a scratch register in
   between, whatever values they are parts of. -/
import LCC.ARM.Machine.LoadStore

namespace LCC.ARM.A32
open Asm Preg
open Expanded (Regs)

variable {A : Place} {Z : Zones} {cfg : Config} {rs rs' : Regset} {r r' : Regs} {m m' : Mem} {s s' s₁ s₂ s₃ : MState}
  {v v₁ v₂ : Val} {w w₁ w₂ : BitVec 32} {i : Instruction} {t : Target} {l : List Item} {e : Env} {ge : Symbols} {fn : Function}
  {st' : Expanded.State} {d b : Ireg} {up : Bool} {n : Nat}

/-! ## Memory -/

theorem word_bytes {mem : Memory} {a : Address} {n k : Nat} (hk : k < n) (hn : n ≤ 4) :
    byte k ((BitVec.ofNat 32 (readBytes mem a n)).setWidth 64) = mem (a + BitVec.ofNat 32 k) := by
  have := byte_low (k := k) (by omega) (BitVec.ofNat 64 (readBytes mem a n))
  rw [low, setWidth_ofNat' (by decide)] at this
  rw [this, byte_read hk (by omega)]

theorem copyBytes_memory (rel : MemRel A m s.mem) (lay : Layout A Z m) (h : Expanded.copyBytes n v₁ v₂ m = some m')
    (h₁ : Rep A v₁ w₁) (h₂ : Rep A v₂ w₂) :
    n ∈ [1,2,4,8] ∧ aligned w₁ (min n 4) = true ∧ (aligned w₂ (min n 4) = true ∧ ∀ k < n, Z.readable (w₂ + BitVec.ofNat 32 k)) ∧
      ∀ c : BitVec 64, (∀ k < n, byte k c = s.mem (w₂ + BitVec.ofNat 32 k)) →
        MemRel A m' (writeBytes s.mem w₁ n c) ∧ Layout A Z m' ∧ ∀ x, Z.fixed x → writeBytes s.mem w₁ n c x = s.mem x := by
  unfold Expanded.copyBytes at h
  split at h <;> try contradiction
  rename_i bd od bs os
  split at h <;> try contradiction
  rename_i ok
  obtain ⟨l, hl, hs⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨a₁, ha₁, rfl⟩ := h₁
  obtain ⟨a₂, ha₂, rfl⟩ := h₂
  have len := Mem.loadbytes_length _ _ _ _ _ hl
  rw [Int.toNat_natCast] at len
  have small : n ≤ 8 := by have := ok.1; simp at this; omega
  have al : ∀ {a : Address} {b : Block} {o : Int32}, A b = some a → Expanded.copyAlign n ∣ I32.unsigned o → aligned (a + o) (min n 4) = true := by
    intro a b o ha hd
    have hn := ok.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl <;> exact lay.address ha (by decide) hd
  refine ⟨ok.1, al ha₁ ok.2.1.1, ⟨al ha₂ ok.2.2.1, lay.bytes ha₂ (Mem.loadbytes_range_perm _ _ _ _ _ hl)⟩, fun c hc => ?_⟩
  have src := rel.loadbytes ha₂ hl
  rw [ofInt_unsigned] at src
  have := rel.storebytes lay hs ha₁ (by omega) (w := c) fun k hk => by
    rw [hc k (by omega)]
    exact src k hk
  rwa [ofInt_unsigned, len] at this

/-! ## Accesses at constant offsets -/

theorem offset_imm {n : Int32} {o : Offset} (ho : offsetOf (.SOimm n) = some (up, o)) :
    ∃ v : BitVec 12, o = .imm v ∧ ∀ x w, Rep A x w → Rep A (Val.add x (.Vint n)) (shifted up w (v.setWidth 32)) := by
  have trivially : Core A (fun _ => .Vundef) ⟨fun _ => 0, 0, fun _ => 0, ⟨false, false, false, false⟩, ⟨false, false, false, false⟩, fun _ => 0⟩ :=
    ⟨fun _ => trivial, fun _ => trivial, fun _ => .undef _⟩
  obtain ⟨x, hx, hr⟩ := offset_rep trivially ho
  have ho : (if n.toNat < 4096 then some (true, Offset.imm (n.setWidth 12))
      else if (-n).toNat < 4096 then some (false, .imm ((-n).setWidth 12)) else none) = some (up, o) := ho
  split at ho
  · cases ho; cases hx; exact ⟨_, rfl, hr⟩
  · split at ho <;> cases ho
    cases hx; exact ⟨_, rfl, hr⟩

theorem offset8_imm {n : Int32} {o : Offset8} (ho : offset8Of (.SOimm n) = some (up, o)) :
    ∃ v : BitVec 8, o = .imm v ∧ ∀ x w, Rep A x w → Rep A (Val.add x (.Vint n)) (shifted up w (v.setWidth 32)) := by
  have trivially : Core A (fun _ => .Vundef) ⟨fun _ => 0, 0, fun _ => 0, ⟨false, false, false, false⟩, ⟨false, false, false, false⟩, fun _ => 0⟩ :=
    ⟨fun _ => trivial, fun _ => trivial, fun _ => .undef _⟩
  obtain ⟨x, hx, hr⟩ := offset8_rep trivially ho
  have ho : (if n.toNat < 256 then some (true, Offset8.imm (n.setWidth 8))
      else if (-n).toNat < 256 then some (false, .imm ((-n).setWidth 8)) else none) = some (up, o) := ho
  split at ho
  · cases ho; cases hx; exact ⟨_, rfl, hr⟩
  · split at ho <;> cases ho
    cases hx; exact ⟨_, rfl, hr⟩

/-- The instruction `x` loads `n` bytes at a constant offset `k` from `b`. -/
def Loads (t : Target) (n : Nat) (x : Inst) (d b : Ireg) (a : BitVec 32 → BitVec 32) : Prop :=
  ∀ s : MState, loads x s = some (a (s.x (num b)), n) ∧ (aligned (a (s.x (num b))) n = true →
    exec t x s = some (s.setR (num d) (BitVec.ofNat 32 (readBytes s.mem (a (s.x (num b))) n))).next)

def Stores (t : Target) (n : Nat) (x : Inst) (d b : Ireg) (a : BitVec 32 → BitVec 32) : Prop :=
  ∀ s : MState, loads x s = none ∧ (aligned (a (s.x (num b))) n = true →
    exec t x s = some ({ s with mem := writeBytes s.mem (a (s.x (num b))) n ((s.x (num d)).setWidth 64) } : MState).next)

/-- An address computed by adding `n`. -/
def Adds (A : Place) (n : Int32) (a : BitVec 32 → BitVec 32) : Prop := ∀ x w, Rep A x w → Rep A (Val.add x (.Vint n)) (a w)

theorem access_load {byte : Bool} {n : Int32} (h : access true byte .off d b (.SOimm n) = some l) :
    ∃ x a, l = [always x] ∧ Adds A n a ∧ Loads t (if byte then 1 else 4) x d b a := by
  obtain ⟨⟨up, o⟩, ho, hl⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨v, rfl, hv⟩ := offset_imm (A := A) ho
  refine ⟨_, fun w => shifted up w (v.setWidth 32), (Option.some.inj hl).symm, hv, fun s => ⟨loads_mem rfl, fun al => ?_⟩⟩
  rw [exec_mem rfl, transfer_off al]
  rfl

theorem access_store {byte : Bool} {n : Int32} (h : access false byte .off d b (.SOimm n) = some l) :
    ∃ x a, l = [always x] ∧ Adds A n a ∧ Stores t (if byte then 1 else 4) x d b a := by
  obtain ⟨⟨up, o⟩, ho, hl⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨v, rfl, hv⟩ := offset_imm (A := A) ho
  refine ⟨_, fun w => shifted up w (v.setWidth 32), (Option.some.inj hl).symm, hv, fun s => ⟨rfl, fun al => ?_⟩⟩
  rw [exec_mem rfl, transfer_off al]
  rfl

theorem half_load {n : Int32} (h : accessHalf .ldrh .off d b (.SOimm n) = some l) :
    ∃ x a, l = [always x] ∧ Adds A n a ∧ Loads t 2 x d b a := by
  obtain ⟨⟨up, o⟩, ho, hl⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨v, rfl, hv⟩ := offset8_imm (A := A) ho
  refine ⟨_, fun w => shifted up w (v.setWidth 32), (Option.some.inj hl).symm, hv, fun s => ⟨loads_half rfl rfl, fun al => ?_⟩⟩
  rw [exec_half rfl, transfer_off (n := Half.bytes .ldrh) al]
  rfl

theorem half_store {n : Int32} (h : accessHalf .strh .off d b (.SOimm n) = some l) :
    ∃ x a, l = [always x] ∧ Adds A n a ∧ Stores t 2 x d b a := by
  obtain ⟨⟨up, o⟩, ho, hl⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨v, rfl, hv⟩ := offset8_imm (A := A) ho
  refine ⟨_, fun w => shifted up w (v.setWidth 32), (Option.some.inj hl).symm, hv, fun s => ⟨rfl, fun al => ?_⟩⟩
  rw [exec_half rfl, transfer_off (n := Half.bytes .strh) al]
  rfl

/-! ## A load and a store -/

/-- The first word prepares a register, the second writes memory. -/
theorem Fits.store2 {x y : Inst} {mem : Memory} (st : Start A Z r m s) (hl : l = [always x, always y]) (hw : words i = 2)
    (hx : exec t x s = some s₁.next) (hy : exec t y s₁.next = some s₂.next) (m₁ : s₁.mem = s.mem) (m₂ : s₂.mem = mem)
    (p₁ : s₁.pc = s.pc) (p₂ : s₂.pc = s.pc + 4) (hc : Core A rs s₂)
    (hm : MemRel A m' mem ∧ Layout A Z m' ∧ ∀ x, Z.fixed x → mem x = s.mem x)
    (hr : Reads Z x s) (hr' : Reads Z y s₁.next) :
    Fits A Z t i l s ⟨.of (nextinstr rs), m'⟩ := by
  subst hl m₂
  refine ⟨_, .two (perform_always hx) (perform_always hy) rfl rfl (by decide) (by decide) (by rw [next_pc, p₁])
    ⟨fun x _ => congrFun m₁ x, hr⟩ ⟨fun x hx => (hm.2.2 x hx).trans (congrFun m₁ x).symm, hr'⟩, ⟨hc.next.of, hm.1, hm.2.1⟩, ?_⟩
  rw [hw, next_pc, p₂, BitVec.add_assoc]; rfl

/-- A copy through R14. -/
theorem copy_word {x y : Inst} {sr dr : Ireg} {a a' : Int32} {f g : BitVec 32 → BitVec 32} (st : Start A Z r m s)
    (hl : l = [always x, always y]) (hw : words i = 2) (hn : n ≤ 4) (ne : dr ≠ .IR14)
    (hf : Adds A a f) (hg : Adds A a' g) (hx : Loads t n x .IR14 sr f) (hy : Stores t n y .IR14 dr g)
    (h : Expanded.copyBytes n (Val.add (r.rs (.IR dr)) (.Vint a')) (Val.add (r.rs (.IR sr)) (.Vint a)) m = some m') :
    Fits A Z t i l s ⟨.of (nextinstr (set r.rs (.IR .IR14) .Vundef)), m'⟩ := by
  obtain ⟨hmem, al₁, ⟨al₂, seen⟩, hm⟩ := copyBytes_memory (s := s) st.mem st.layout h (hg _ _ (st.regs.core.x dr)) (hf _ _ (st.regs.core.x sr))
  rw [Nat.min_eq_left hn] at al₁ al₂
  have hm := hm _ fun k hk => word_bytes hk hn
  have base : (s.setR (num .IR14) (BitVec.ofNat 32 (readBytes s.mem (f (s.x (num sr))) n))).next.x (num dr) = s.x (num dr) :=
    (setR_x ..).trans (if_neg ne)
  have val : (s.setR (num .IR14) (BitVec.ofNat 32 (readBytes s.mem (f (s.x (num sr))) n))).next.x (num .IR14) =
      BitVec.ofNat 32 (readBytes s.mem (f (s.x (num sr))) n) := (setR_x s .IR14 .IR14 _).trans (if_pos rfl)
  refine .store2 st hl hw ((hx s).2 al₂) ((hy _).2 (by rw [base]; exact al₁)) rfl ?_ rfl rfl ?_ hm (.of (hx s).1 seen) (.none (hy _).1)
  · simp only [base, val]; rfl
  · exact (st.regs.core.setR .IR14 (v := .Vundef) trivial).congr (fun _ _ => rfl) rfl rfl rfl

/-- A copy of eight bytes through D7. -/
theorem copy_double {sr dr : Ireg} {a a' : Int32} {u u' : Bool} {o o' : BitVec 8} (st : Start A Z r m s)
    (hl : l = [always (.fmem true true u o (num sr) 7), always (.fmem false true u' o' (num dr) 7)]) (hw : words i = 2)
    (hf : offsetFloat a = some (u, o)) (hg : offsetFloat a' = some (u', o'))
    (h : Expanded.copyBytes 8 (Val.add (r.rs (.IR dr)) (.Vint a')) (Val.add (r.rs (.IR sr)) (.Vint a)) m = some m') :
    Fits A Z t i l s ⟨.of (nextinstr (set r.rs (.FR .FR7) .Vundef)), m'⟩ := by
  obtain ⟨-, al₁, ⟨al₂, seen⟩, hm⟩ := copyBytes_memory (s := s) st.mem st.layout h (offsetFloat_rep hg (st.regs.core.x dr))
    (offsetFloat_rep hf (st.regs.core.x sr))
  have hm := hm _ fun k hk => byte_read hk (by decide)
  refine .store2 st hl hw ((exec_fmem (f := .FR7) al₂).trans rfl)
    ((exec_fmem (f := .FR7) (s := (s.setD 7 (BitVec.ofNat 64 (readBytes s.mem (shifted u (s.x (num sr)) (o.setWidth 32 <<< 2)) 8))).next) al₁).trans rfl)
    rfl ?_ rfl rfl ?_ hm (.of (loads_fmem (f := .FR7)) seen) (.none rfl)
  · simp only [Bool.false_eq_true, if_false, if_true, MState.next]
    rw [show fnum .FR7 = 7 from rfl, setD_at]
    rfl
  · exact (st.regs.core.setD .FR7 (v := .Vundef) trivial).congr (fun _ _ => rfl) rfl rfl rfl

/-! ## A step of a copying loop -/

/-- A load that moves its base by `k`. -/
def LoadsPost (t : Target) (n : Nat) (x : Inst) (d b : Ireg) (k : BitVec 32) : Prop :=
  ∀ s : MState, loads x s = some (s.x (num b), n) ∧ (aligned (s.x (num b)) n = true →
    exec t x s = some ((s.setR (num d) (BitVec.ofNat 32 (readBytes s.mem (s.x (num b)) n))).setR (num b) (s.x (num b) + k)).next)

def StoresPost (t : Target) (n : Nat) (x : Inst) (d b : Ireg) (k : BitVec 32) : Prop :=
  ∀ s : MState, loads x s = none ∧ (aligned (s.x (num b)) n = true →
    exec t x s = some (({ s with mem := writeBytes s.mem (s.x (num b)) n ((s.x (num d)).setWidth 64) } : MState).setR (num b)
      (s.x (num b) + k)).next)

theorem mem_loadsPost {byte : Bool} {v : BitVec 12} (ne : d ≠ b) :
    LoadsPost t (if byte then 1 else 4) (.mem true byte true .post (num b) (num d) (.imm v)) d b (v.setWidth 32) := by
  refine fun s => ⟨loads_mem rfl, fun al => ?_⟩
  rw [exec_mem rfl, transfer_post al ne]
  rfl

theorem mem_storesPost {byte : Bool} {v : BitVec 12} (ne : d ≠ b) :
    StoresPost t (if byte then 1 else 4) (.mem false byte true .post (num b) (num d) (.imm v)) d b (v.setWidth 32) := by
  refine fun s => ⟨rfl, fun al => ?_⟩
  rw [exec_mem rfl, transfer_post al ne]
  rfl

theorem half_loadsPost {v : BitVec 8} (ne : d ≠ b) :
    LoadsPost t 2 (.half .ldrh true .post (num b) (num d) (.imm v)) d b (v.setWidth 32) := by
  refine fun s => ⟨loads_half rfl rfl, fun al => ?_⟩
  rw [exec_half rfl, transfer_post (n := Half.bytes .ldrh) al ne]
  rfl

theorem half_storesPost {v : BitVec 8} (ne : d ≠ b) :
    StoresPost t 2 (.half .strh true .post (num b) (num d) (.imm v)) d b (v.setWidth 32) := by
  refine fun s => ⟨rfl, fun al => ?_⟩
  rw [exec_half rfl, transfer_post (n := Half.bytes .strh) al ne]
  rfl

theorem count_down (s : MState) : exec t (.alu .sub true 14 14 (.imm 0 1)) s =
    some ({ s.setR 14 (s.x 14 - 1) with flags := difference (s.x 14) 1 } : MState).next := by
  have e : operand s (.imm 0 1) = some 1#32 := by simp only [operand]; rfl
  have a : alu .sub (s.x 14) 1#32 s.flags.c = (s.x 14 - 1#32, some (difference (s.x 14) 1#32)) := by
    simp only [alu]
    rw [compare_flags]
  simp only [exec, e, Option.bind_eq_bind, Option.bind_some, show s.r 14 = s.x 14 from rfl, a]
  rfl

/-- The registers after the copy, but for the destination address. -/
def copied (rs : Regset) (sr : Ireg) (n : Nat) : Regset :=
  set (set (set (Expanded.subFlags rs (rs (.IR .IR14)) (.Vint 1)) (.IR .IR14) (Val.sub (rs (.IR .IR14)) (.Vint 1)))
    (.IR .IR12) .Vundef) (.IR sr) (Val.add (rs (.IR sr)) (.Vint (I32.repr n)))

theorem copied_core {sr : Ireg} (h : Core A rs s) (lay : Layout A Z m) (h₁ : sr ≠ .IR12) (h₂ : sr ≠ .IR14) (w : BitVec 32) :
    Core A (copied rs sr n) ({ ((s.setR 12 w).setR (num sr) (s.x (num sr) + I32.repr n)).setR 14 (s.x 14 - 1) with
      flags := difference (s.x 14) 1 } : MState) := by
  have c₁ := ((h.setR .IR12 (v := .Vundef) (w := w) trivial).setR sr ((h.x sr).add (.int (I32.repr n)))).setR .IR14
    ((h.x .IR14).sub (.int 1))
  refine c₁.reflag (fun q hq => ?_) fun c => ?_
  · simp only [copied, Asm.set]
    by_cases e₁ : q = .IR .IR14
    · subst e₁; simp [Ne.symm h₂]
    · by_cases e₂ : q = .IR sr
      · subst e₂; simp [h₂]
      · by_cases e₃ : q = .IR .IR12
        · subst e₃; simp [Ne.symm h₁]
        · simp only [e₁, e₂, e₃, if_false]
          exact compare_int_keeps q hq
  · have := (Rep.compare rs lay (vp := fun _ _ => false) (by simp) (h.x .IR14) (.int 1)) c
    have key : copied rs sr n (.CR c) = compare_int rs (rs (.IR .IR14)) (.Vint 1) (fun _ _ => false) (.CR c) := by
      simp [copied, Asm.set, Expanded.subFlags]
    rw [key]
    exact this

theorem copy_loop {x y : Inst} {sr dr : Ireg} {k : BitVec 32} (st : Start A Z r m s)
    (hl : l = [always x, always (.alu .sub true 14 14 (.imm 0 1)), always y]) (hw : words i = 3) (hn : n ≤ 4)
    (hx : LoadsPost t n x .IR12 sr k) (hy : StoresPost t n y .IR12 dr k) (hk : k = I32.repr n)
    (h : Expanded.copyPost n sr dr r.rs m = some ⟨rs, m'⟩) : Fits A Z t i l s ⟨.of rs, m'⟩ := by
  subst hl hk
  unfold Expanded.copyPost at h
  split at h <;> try contradiction
  rename_i ne
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ne
  obtain ⟨sd, ⟨s12, s14⟩, d12, d14⟩ := ne
  obtain ⟨m₁, h, e⟩ := Option.map_eq_some_iff.mp h
  cases e
  obtain ⟨hmem, al₁, ⟨al₂, seen⟩, hm⟩ := copyBytes_memory (s := s) st.mem st.layout h (st.regs.core.x dr) (st.regs.core.x sr)
  rw [Nat.min_eq_left hn] at al₁ al₂
  have hm := hm _ fun k hk => word_bytes hk hn
  generalize hv : BitVec.ofNat 32 (readBytes s.mem (s.x (num sr)) n) = w at hm hx
  have e₁ := (hx s).2 al₂
  rw [hv] at e₁
  have x14 : ((s.setR (num .IR12) w).setR (num sr) (s.x (num sr) + I32.repr n)).next.x 14 = s.x 14 := by
    change ((s.setR (num .IR12) w).setR (num sr) (s.x (num sr) + I32.repr n)).x (num .IR14) = s.x (num .IR14)
    rw [setR_x, if_neg (Ne.symm s14), setR_x, if_neg (by decide)]
  have e₂ := count_down (t := t) ((s.setR (num .IR12) w).setR (num sr) (s.x (num sr) + I32.repr n)).next
  rw [x14] at e₂
  generalize hs : ({ ((s.setR (num .IR12) w).setR (num sr) (s.x (num sr) + I32.repr n)).next.setR 14 (s.x 14 - 1) with
    flags := difference (s.x 14) 1 } : MState).next = s₂ at e₂
  have core : Core A (copied r.rs sr n) s₂ := by
    subst hs
    exact (copied_core st.regs.core st.layout s12 s14 w).congr (fun _ _ => rfl) rfl rfl rfl
  have xd : s₂.x (num dr) = s.x (num dr) := by
    subst hs
    change (((s.setR (num .IR12) w).setR (num sr) (s.x (num sr) + I32.repr n)).setR (num .IR14) (s.x 14 - 1)).x (num dr) = _
    rw [setR_x, if_neg d14, setR_x, if_neg (Ne.symm sd), setR_x, if_neg d12]
  have xv : s₂.x (num .IR12) = w := by
    subst hs
    change (((s.setR (num .IR12) w).setR (num sr) (s.x (num sr) + I32.repr n)).setR (num .IR14) (s.x 14 - 1)).x (num .IR12) = _
    rw [setR_x, if_neg (by decide), setR_x, if_neg (Ne.symm s12), setR_x, if_pos rfl]
  have mem₂ : s₂.mem = s.mem := by subst hs; rfl
  have pc₂ : s₂.pc = s.pc + 4 + 4 := by subst hs; rfl
  have e₃ := (hy s₂).2 (by rw [xd]; exact al₁)
  rw [xd, xv, mem₂] at e₃
  have last : Core A (set (copied r.rs sr n) (.IR dr) (Val.add (r.rs (.IR dr)) (.Vint (I32.repr n))))
      (({ s₂ with mem := writeBytes s.mem (s.x (num dr)) n (w.setWidth 64) } : MState).setR (num dr) (s.x (num dr) + I32.repr n)) :=
    (core.memory _).setR dr ((st.regs.core.x dr).add (.int (I32.repr n)))
  refine ⟨_, .step 0 (by simp) rfl (by decide) (perform_always e₁) ⟨fun _ _ => rfl, .of (hx s).1 seen⟩
    (.step 1 rfl rfl (by decide) (perform_always e₂) ⟨fun x _ => congrFun mem₂ x, .none rfl⟩
      (.step 2 ?_ rfl (by decide) (perform_always e₃) ⟨fun x hx => (hm.2.2 x hx).trans (congrFun mem₂ x).symm, .none (hy s₂).1⟩ (.done _))),
    ⟨last.next.of, hm.1, hm.2.1⟩, ?_⟩
  · rw [pc₂, BitVec.add_assoc]; rfl
  · change s₂.pc + 4 = _
    rw [pc₂, hw, BitVec.add_assoc, BitVec.add_assoc]; rfl

/-! ## Both instructions -/

def blocks : Instruction → Bool
  | .Pcopy .. | .Pcopy_p .. => true
  | _ => false

theorem block_step (st : Start A Z r m s) (hi : blocks i = true) (hl : lower e s.pc i = some l)
    (h : Expanded.exec cfg ge fn i ⟨r,m⟩ = some st') : Fits A Z cfg.target i l s st' := by
  cases i <;> first | contradiction | skip
  case Pcopy n sr a dr b =>
    obtain ⟨_, h', rfl⟩ := orElse_none (x := Expanded.copyFixed n sr a dr b r.rs m) h
    unfold Expanded.copyFixed at h'
    split at h' <;> try contradiction
    rename_i ne
    obtain ⟨m₁, bytes, e⟩ := Option.map_eq_some_iff.mp h'
    clear h'
    have h' := bytes
    cases e
    have sizes := (copyBytes_memory (s := s) st.mem st.layout h' ((st.regs.core.x dr).add (.int b)) ((st.regs.core.x sr).add (.int a))).1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at sizes
    rcases sizes with rfl | rfl | rfl | rfl
    · obtain ⟨l₁, h₁, hl⟩ := Option.bind_eq_some_iff.mp (show ((access true true .off .IR14 sr (.SOimm a)).bind fun l₁ =>
        (access false true .off .IR14 dr (.SOimm b)).bind fun l₂ => some (l₁ ++ l₂)) = some l from hl)
      obtain ⟨l₂, h₂, hl⟩ := Option.bind_eq_some_iff.mp hl
      obtain ⟨x, f, rfl, hf, hx⟩ := access_load (A := A) (t := cfg.target) h₁
      obtain ⟨y, g, rfl, hg, hy⟩ := access_store (A := A) (t := cfg.target) h₂
      exact copy_word st (Option.some.inj hl).symm rfl (by decide) ne hf hg hx hy h'
    · obtain ⟨l₁, h₁, hl⟩ := Option.bind_eq_some_iff.mp (show ((accessHalf .ldrh .off .IR14 sr (.SOimm a)).bind fun l₁ =>
        (accessHalf .strh .off .IR14 dr (.SOimm b)).bind fun l₂ => some (l₁ ++ l₂)) = some l from hl)
      obtain ⟨l₂, h₂, hl⟩ := Option.bind_eq_some_iff.mp hl
      obtain ⟨x, f, rfl, hf, hx⟩ := half_load (A := A) (t := cfg.target) h₁
      obtain ⟨y, g, rfl, hg, hy⟩ := half_store (A := A) (t := cfg.target) h₂
      exact copy_word st (Option.some.inj hl).symm rfl (by decide) ne hf hg hx hy h'
    · obtain ⟨l₁, h₁, hl⟩ := Option.bind_eq_some_iff.mp (show ((access true false .off .IR14 sr (.SOimm a)).bind fun l₁ =>
        (access false false .off .IR14 dr (.SOimm b)).bind fun l₂ => some (l₁ ++ l₂)) = some l from hl)
      obtain ⟨l₂, h₂, hl⟩ := Option.bind_eq_some_iff.mp hl
      obtain ⟨x, f, rfl, hf, hx⟩ := access_load (A := A) (t := cfg.target) h₁
      obtain ⟨y, g, rfl, hg, hy⟩ := access_store (A := A) (t := cfg.target) h₂
      exact copy_word st (Option.some.inj hl).symm rfl (by decide) ne hf hg hx hy h'
    · obtain ⟨l₁, h₁, hl⟩ := Option.bind_eq_some_iff.mp (show ((accessFloat true true .FR7 sr a).bind fun l₁ =>
        (accessFloat false true .FR7 dr b).bind fun l₂ => some (l₁ ++ l₂)) = some l from hl)
      obtain ⟨l₂, h₂, hl⟩ := Option.bind_eq_some_iff.mp hl
      obtain ⟨⟨u, o⟩, ho, h₁⟩ := Option.bind_eq_some_iff.mp h₁
      obtain ⟨⟨u', o'⟩, ho', h₂⟩ := Option.bind_eq_some_iff.mp h₂
      cases h₁; cases h₂; cases hl
      exact copy_double st rfl rfl ho ho' h'
  case Pcopy_p n sr dr =>
    obtain ⟨_, h', rfl⟩ := orElse_none (x := Expanded.copyPost n sr dr r.rs m) h
    have ⟨ne, sizes, n8⟩ : (¬ (sr = dr ∨ sr ∈ [.IR12,.IR14] ∨ dr ∈ [.IR12,.IR14])) ∧ n ∈ [1,2,4,8] ∧ n ≠ 8 := by
      have h' := h'
      unfold Expanded.copyPost at h'
      split at h' <;> try contradiction
      obtain ⟨m₁, h', -⟩ := Option.map_eq_some_iff.mp h'
      refine ⟨by assumption, (copyBytes_memory (s := s) st.mem st.layout h' (st.regs.core.x dr) (st.regs.core.x sr)).1, ?_⟩
      rintro rfl
      cases hl
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ne
    obtain ⟨sd, ⟨s12, s14⟩, d12, d14⟩ := ne
    simp only [List.mem_cons, List.not_mem_nil, or_false, n8] at sizes
    rcases sizes with rfl | rfl | rfl
    · cases hl
      exact copy_loop st rfl rfl (by decide) (mem_loadsPost (byte := true) (Ne.symm s12)) (mem_storesPost (byte := true) (Ne.symm d12)) rfl h'
    · cases hl
      exact copy_loop st rfl rfl (by decide) (half_loadsPost (Ne.symm s12)) (half_storesPost (Ne.symm d12)) rfl h'
    · cases hl
      exact copy_loop st rfl rfl (by decide) (mem_loadsPost (byte := false) (Ne.symm s12)) (mem_storesPost (byte := false) (Ne.symm d12)) rfl h'

end LCC.ARM.A32
