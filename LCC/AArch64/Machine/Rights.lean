/-
  Access rights.

  `exec` says what an instruction does when all its accesses succeed.
  `touches` lists the bytes that it reads or writes, and `Allowed` says that
  they, and the instruction itself, are at addresses with the necessary
  rights. An access without them is a fault of the process, for which the
  machine has no step.

  That `touches` is complete is proved: nothing else is changed
  (`exec_writes`), and nothing else has an influence (`exec_reads`).
-/
import LCC.AArch64.Machine.Exec

namespace LCC.AArch64.Machine

/-- What a process may do with an address. -/
structure Zones where
  readable : Address → Prop
  writable : Address → Prop
  executable : Address → Prop

namespace Zones

/-- The contents never change. -/
def fixed (z : Zones) (x : Address) : Prop := ¬ z.writable x

structure Le (z z' : Zones) : Prop where
  readable : ∀ x, z.readable x → z'.readable x
  writable : ∀ x, z.writable x → z'.writable x
  executable : ∀ x, z.executable x → z'.executable x

end Zones

/-- Bytes that an instruction reads or writes. -/
structure Touch where
  write : Bool
  address : Address
  size : Nat

def Touch.within (z : Zones) (t : Touch) : Prop :=
  ∀ k < t.size, if t.write then z.writable (t.address + BitVec.ofNat 64 k) else z.readable (t.address + BitVec.ofNat 64 k)

def Access.touch (a : Access) (x : Address) : Touch := ⟨!a.isLoad, x, a.bytes⟩

def touches (i : Inst) (s : MState) : List Touch :=
  match i with
  | .pair idx load imm _ n _ =>
    let a := (indexed idx (s.rsp n) (imm.signExtend 64 <<< 3)).1
    [⟨!load, a, 8⟩, ⟨!load, a + 8, 8⟩]
  | .memImm a imm n _ => [a.touch (s.rsp n + imm.setWidth 64 <<< a.scale)]
  | .memIdx a idx imm n _ => [a.touch (indexed idx (s.rsp n) (imm.signExtend 64)).1]
  | .memReg a m ext scaled n _ => [a.touch (s.rsp n + extendReg ext (if scaled then a.scale else 0) (s.r m))]
  | _ => []

/-- The accesses of `i` are within the rights. -/
def Safe (z : Zones) (i : Inst) (s : MState) : Prop := ∀ t ∈ touches i s, t.within z

variable {z z' : Zones} {i : Inst} {s s' : MState} {a : Address} {n : Nat}

theorem Safe.quiet (h : touches i s = []) : Safe z i s := by
  intro t ht; rw [h] at ht; cases ht

theorem Touch.within.mono {t : Touch} (h : t.within z) (le : z.Le z') : t.within z' := by
  intro k hk
  have := h k hk
  cases hw : t.write <;> simp only [hw, Bool.false_eq_true, if_false, if_true] at this ⊢
  · exact le.readable _ this
  · exact le.writable _ this

theorem Safe.mono (h : Safe z i s) (le : z.Le z') : Safe z' i s := fun t ht => (h t ht).mono le

/-- The instruction at the program counter may run. -/
structure Allowed (z : Zones) (s : MState) : Prop where
  code : ∀ k < 4, z.executable (s.pc + BitVec.ofNat 64 k)
  safe : ∀ i, decode (fetch s) = some i → Safe z i s

theorem Allowed.mono (h : Allowed z s) (le : z.Le z') : Allowed z' s :=
  ⟨fun k hk => le.executable _ (h.code k hk), fun i hi => (h.safe i hi).mono le⟩

/-! ## Reading and writing bytes -/

theorem add_succ (a : Address) (k : Nat) : a + BitVec.ofNat 64 (k + 1) = a + 1 + BitVec.ofNat 64 k := by
  rw [show k + 1 = 1 + k by omega, BitVec.ofNat_add, BitVec.add_assoc]; rfl

theorem writeBytes_other (mem : Memory) (a : Address) (n : Nat) (w : BitVec 64) (x : Address)
    (h : ∀ k < n, x ≠ a + BitVec.ofNat 64 k) : writeBytes mem a n w x = mem x := by
  induction n generalizing mem a w with
  | zero => rfl
  | succ n ih =>
    rw [writeBytes, ih]
    · have := h 0 (by omega)
      simp only [BitVec.add_zero] at this
      exact if_neg this
    · intro k hk
      have := h (k + 1) (by omega)
      rwa [add_succ] at this

theorem readBytes_congr {mem mem' : Memory} {a : Address} {n : Nat}
    (h : ∀ k, k < n → mem' (a + BitVec.ofNat 64 k) = mem (a + BitVec.ofNat 64 k)) : readBytes mem' a n = readBytes mem a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have h₀ := h 0 (by omega)
    simp only [BitVec.add_zero] at h₀
    rw [readBytes, readBytes, h₀, ih fun k hk => by rw [← add_succ]; exact h (k + 1) (by omega)]

/-! ## `touches` is complete -/

theorem mem_setR (s : MState) (r : Reg) (v : BitVec 64) : (s.setR r v).mem = s.mem := by
  unfold MState.setR; split <;> rfl
theorem mem_setRsp (s : MState) (r : Reg) (v : BitVec 64) : (s.setRsp r v).mem = s.mem := by
  unfold MState.setRsp; split <;> rfl
theorem mem_setD (s : MState) (r : Reg) (v : BitVec 64) : (s.setD r v).mem = s.mem := rfl
theorem mem_next (s : MState) : s.next.mem = s.mem := rfl

/-- `x` is written by one of `l`. -/
def Written (l : List Touch) (x : Address) : Prop := ∃ t ∈ l, t.write = true ∧ ∃ k < t.size, x = t.address + BitVec.ofNat 64 k

theorem access_writes (a : Access) (addr : Address) (t : Reg) (s : MState) (x : Address)
    (h : ¬ Written [a.touch addr] x) : (access a addr t s).mem x = s.mem x := by
  unfold access
  cases hl : a.isLoad with
  | true =>
    simp only [if_true]
    split
    · rfl
    · rw [mem_setR]
  | false =>
    simp only [Bool.false_eq_true, if_false]
    refine writeBytes_other _ _ _ _ _ fun k hk e => h ⟨_, .head _, ?_, k, hk, e⟩
    simp [Access.touch, hl]

/-- An instruction changes no other memory. -/
theorem exec_writes (h : exec i s = some s') (x : Address) (hx : ¬ Written (touches i s) x) : s'.mem x = s.mem x := by
  cases i
  case pair idx load imm t2 n t =>
    simp only [exec] at h
    split at h
    · cases h
      have out : ∀ s₁ : MState, (if idx = .off then s₁ else s₁.setRsp n (indexed idx (s.rsp n) (imm.signExtend 64 <<< 3)).2).next.mem = s₁.mem := by
        intro s₁; split <;> simp only [mem_next, mem_setRsp]
      rw [out]
      cases load with
      | true => simp only [if_true, mem_setR]
      | false =>
        simp only [Bool.false_eq_true, if_false]
        rw [writeBytes_other, writeBytes_other]
        · exact fun k hk e => hx ⟨_, .head _, rfl, k, hk, e⟩
        · exact fun k hk e => hx ⟨_, .tail _ (.head _), rfl, k, hk, e⟩
    · contradiction
  case memImm a imm n t =>
    simp only [exec] at h
    split at h
    · cases h; exact access_writes _ _ _ _ _ hx
    · contradiction
  case memIdx a idx imm n t =>
    simp only [exec] at h
    split at h
    · cases h
      have out : ∀ s₁ : MState, (if idx = .off then s₁ else s₁.setRsp n (indexed idx (s.rsp n) (imm.signExtend 64)).2).next.mem = s₁.mem := by
        intro s₁; split <;> simp only [mem_next, mem_setRsp]
      rw [out]
      exact access_writes _ _ _ _ _ hx
    · contradiction
  case memReg a m ext scaled n t =>
    simp only [exec] at h
    split at h
    · cases h; exact access_writes _ _ _ _ _ hx
    · contradiction
  case logicImm =>
    simp only [exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, h⟩ := h
    cases h
    split <;> simp only [mem_next, mem_setR, mem_setRsp]
  case bitfield =>
    simp only [exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, h⟩ := h
    cases h
    simp only [mem_next, mem_setR]
  case logicReg =>
    simp only [exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, h⟩ := h
    cases h
    split <;> simp only [mem_next, mem_setR]
  case addReg =>
    simp only [exec, Option.bind_eq_bind] at h
    split at h
    · contradiction
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    split <;> simp only [mem_next, mem_setR]
  all_goals
    simp only [exec] at h
    repeat' split at h
    all_goals first
      | contradiction
      | (cases h
         first
           | done
           | (repeat' split) <;> simp only [mem_next, mem_setR, mem_setRsp, mem_setD]
           | rfl)

/-- `x` is read by one of `l`. -/
def IsRead (l : List Touch) (x : Address) : Prop := ∃ t ∈ l, t.write = false ∧ ∃ k < t.size, x = t.address + BitVec.ofNat 64 k

/-- The state with other memory contents. -/
def MState.withMem (s : MState) (m : Memory) : MState := { s with mem := m }

theorem withMem_setR (s : MState) (m : Memory) (r : Reg) (v : BitVec 64) :
    (s.withMem m).setR r v = (s.setR r v).withMem m := by
  unfold MState.setR; split <;> rfl
theorem withMem_setRsp (s : MState) (m : Memory) (r : Reg) (v : BitVec 64) :
    (s.withMem m).setRsp r v = (s.setRsp r v).withMem m := by
  unfold MState.setRsp; split <;> rfl
theorem withMem_setD (s : MState) (m : Memory) (r : Reg) (v : BitVec 64) :
    (s.withMem m).setD r v = (s.setD r v).withMem m := rfl
theorem withMem_next (s : MState) (m : Memory) : (s.withMem m).next = s.next.withMem m := rfl
theorem withMem_r (s : MState) (m : Memory) (r : Reg) : (s.withMem m).r r = s.r r := rfl
theorem withMem_rsp (s : MState) (m : Memory) (r : Reg) : (s.withMem m).rsp r = s.rsp r := rfl
theorem withMem_twice (s : MState) (m m' : Memory) : (s.withMem m).withMem m' = s.withMem m' := rfl

theorem access_reads (a : Access) (addr : Address) (t : Reg) (s : MState) (mem : Memory)
    (same : ∀ x, IsRead [a.touch addr] x → mem x = s.mem x) :
    ∃ mem', access a addr t (s.withMem mem) = (access a addr t s).withMem mem' := by
  unfold access
  cases hl : a.isLoad with
  | true =>
    refine ⟨mem, ?_⟩
    simp only [if_true]
    have : readBytes (s.withMem mem).mem addr a.bytes = readBytes s.mem addr a.bytes :=
      readBytes_congr fun k hk => same _ ⟨_, .head _, by simp [Access.touch, hl], k, hk, rfl⟩
    rw [this]
    split
    · rfl
    · exact withMem_setR ..
  | false => exact ⟨_, rfl⟩

/-- No other memory has an influence: with the same bytes at the addresses that
    an instruction reads, the registers after it are the same. -/
theorem exec_reads (h : exec i s = some s') {mem : Memory} (same : ∀ x, IsRead (touches i s) x → mem x = s.mem x) :
    ∃ mem', exec i (s.withMem mem) = some (s'.withMem mem') := by
  have quiet : exec i (s.withMem mem) = (exec i s).map (·.withMem mem) →
      ∃ mem', exec i (s.withMem mem) = some (s'.withMem mem') := fun e => ⟨mem, by rw [e, h]; rfl⟩
  cases i
  case pair idx load imm t2 n t =>
    simp only [exec] at h
    split at h
    · rename_i ok
      cases h
      have ok : (baseOk (s.withMem mem) n && writebackOk idx false n t && writebackOk idx false n t2 && !(load && t == t2)) = true := ok
      simp only [exec, ok, if_true, withMem_rsp]
      generalize ha : indexed idx (s.rsp n) (imm.signExtend 64 <<< 3) = p at same
      have out : ∀ (s₁ : MState) (m : Memory), (if idx = .off then s₁.withMem m else (s₁.withMem m).setRsp n p.2).next =
          (if idx = .off then s₁ else s₁.setRsp n p.2).next.withMem m := by
        intro s₁ m; split <;> simp only [withMem_setRsp, withMem_next]
      cases load with
      | true =>
        have a₁ : readBytes mem p.1 8 = readBytes s.mem p.1 8 :=
          readBytes_congr fun k hk => same _ ⟨_, .head _, rfl, k, hk, by dsimp only; rw [ha]⟩
        have a₂ : readBytes mem (p.1 + 8) 8 = readBytes s.mem (p.1 + 8) 8 :=
          readBytes_congr fun k hk => same _ ⟨_, .tail _ (.head _), rfl, k, hk, by dsimp only; rw [ha]⟩
        refine ⟨mem, ?_⟩
        simp only [if_true, show (s.withMem mem).mem = mem from rfl, a₁, a₂, withMem_setR, out]
      | false =>
        simp only [Bool.false_eq_true, if_false]
        exact ⟨_, congrArg some (out { s with mem := writeBytes (writeBytes s.mem p.1 8 (s.r t)) (p.1 + 8) 8 (s.r t2) } _)⟩
    · contradiction
  case memImm a imm n t =>
    simp only [exec] at h
    split at h
    · rename_i ok
      cases h
      obtain ⟨mem', e⟩ := access_reads a _ t s mem same
      refine ⟨mem', ?_⟩
      simp only [exec, show baseOk (s.withMem mem) n = true from ok, if_true, withMem_rsp, e, withMem_next]
    · contradiction
  case memIdx a idx imm n t =>
    simp only [exec] at h
    split at h
    · rename_i ok
      cases h
      obtain ⟨mem', e⟩ := access_reads a _ t s mem same
      refine ⟨mem', ?_⟩
      simp only [exec, show (baseOk (s.withMem mem) n && writebackOk idx a.vector n t) = true from ok, if_true, withMem_rsp, e]
      split <;> simp only [withMem_setRsp, withMem_next]
    · contradiction
  case memReg a m ext scaled n t =>
    simp only [exec] at h
    split at h
    · rename_i ok
      cases h
      obtain ⟨mem', e⟩ := access_reads a _ t s mem same
      refine ⟨mem', ?_⟩
      simp only [exec, show (baseOk (s.withMem mem) n && ext.getLsbD 1) = true from ok, if_true, withMem_rsp, withMem_r, e, withMem_next]
    · contradiction
  case branchCond cond imm =>
    refine quiet ?_
    change some (if holds cond s.flags then _ else s.next.withMem mem) = some (MState.withMem (if holds cond s.flags then _ else _) mem)
    split <;> rfl
  all_goals
    refine quiet ?_
    simp only [exec, withMem_r, withMem_rsp, withMem_setR, withMem_setRsp, withMem_setD, withMem_next]
    first
      | rfl
      | (simp only [Option.bind_eq_bind, Option.map_bind]; rfl)
      | (repeat' split
         all_goals first
           | rfl
           | (simp only [Option.bind_eq_bind, Option.map_bind]; rfl))

theorem Safe.fixed (safe : Safe z i s) (h : exec i s = some s') (x : Address) (hx : z.fixed x) : s'.mem x = s.mem x := by
  refine exec_writes h x ?_
  rintro ⟨t, ht, w, k, hk, rfl⟩
  have := safe t ht k hk
  rw [w, if_pos rfl] at this
  exact hx this

end LCC.AArch64.Machine
