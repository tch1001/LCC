/- Runs of the copying sequences in the code of a loaded program. -/
import LCC.AArch64.Machine.Copy
import LCC.AArch64.Machine.Program

namespace LCC.AArch64.Machine
open Asm Smallstep

variable {zones : Zones} {img : Image} {lib : Library} {mem₀ : Memory} {f : Function} {base : Address}
  {pos : Nat} {c c' : Code} {i i' : Instruction} {s s' s₀ : MState} {src dst : Address} {n k j : Nat} {T : List Reg}

/-- The code `c` starts at position `pos`. -/
def Segment (f : Function) (pos : Nat) (c : Code) : Prop := c <+: f.fn_code.drop pos

theorem Segment.head (h : Segment f pos (i :: c)) : f.fn_code[pos]? = some i := by
  obtain ⟨rest, e⟩ := h
  have := congrArg (·[0]?) e
  simpa using this.symm

theorem Segment.right (h : Segment f pos (c ++ c')) : Segment f (pos + c.length) c' := by
  obtain ⟨rest, e⟩ := h
  refine ⟨rest, ?_⟩
  rw [← List.drop_drop, ← e, List.append_assoc, List.drop_left]

theorem Segment.left (h : Segment f pos (c ++ c')) : Segment f pos c := by
  obtain ⟨rest, e⟩ := h
  exact ⟨c' ++ rest, by rw [← List.append_assoc, e]⟩

theorem Segment.tail (h : Segment f pos (i :: c)) : Segment f (pos + 1) c := Segment.right (c := [i]) h

/-- Control is at position `pos` of `f`; code and constants are as in `mem₀`. -/
structure At (zones : Zones) (mem₀ : Memory) (f : Function) (base : Address) (pos : Nat) (s : MState) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 (Expand.bytes (f.fn_code.take pos))
  same : ∀ x, zones.fixed x → s.mem x = mem₀ x

theorem bytes_take (h : c[pos]? = some i) : Expand.bytes (c.take (pos + 1)) = Expand.bytes (c.take pos) + Expand.byteSize i := by
  rw [List.take_add_one, h, Expanded.bytes_append]
  simp [Expand.bytes]

theorem At.next (h : At zones mem₀ f base pos s) (hi : f.fn_code[pos]? = some i)
    (hpc : s'.pc = s.pc + BitVec.ofNat 64 (Expand.byteSize i)) (hm : ∀ x, zones.fixed x → s'.mem x = s.mem x) :
    At zones mem₀ f base (pos + 1) s' :=
  ⟨by rw [hpc, h.pc, bytes_take hi, BitVec.ofNat_add, BitVec.add_assoc], fun x hx => (hm x hx).trans (h.same x hx)⟩

/-- The instruction at the program counter. -/
theorem At.fetch (placed : Placed zones img lib.entry mem₀ f base) (h : At zones mem₀ f base pos s)
    (hi : f.fn_code[pos]? = some i) : ∃ l, lower (img.env f base) s.pc i = some l ∧ 4 * l.length = Expand.byteSize i ∧
      ∀ x s', l = [x] → exec x s = some s' → Safe zones x s → Step zones lib s E0 s' := by
  have placed := placed.congr h.same
  have lt := (List.getElem?_eq_some_iff.mp hi).1
  have e : f.fn_code = f.fn_code.take pos ++ i :: f.fn_code.drop (pos + 1) := by
    rw [← (List.getElem?_eq_some_iff.mp hi).2, List.getElem_cons_drop, List.take_append_drop]
  obtain ⟨out, hl, hh⟩ := placed.code
  rw [e] at hl
  obtain ⟨l, h₁, h₂, h₃⟩ := lowerCode_split hl hh
  rw [← h.pc] at h₁ h₃
  refine ⟨l, h₁, h₂, fun x s' hx he safe => ?_⟩
  subst hx
  have small : Expand.bytes (f.fn_code.take pos) < Expand.bytes f.fn_code := by
    conv => rhs; rw [e]
    rw [Expanded.bytes_append, Expand.bytes, ← h₂]
    simp only [List.length_singleton]
    omega
  obtain ⟨nz, entry⟩ := placed.inside _ small
  rw [← h.pc] at nz entry
  have word : Machine.fetch s = x.encode := by have := h₃ 0 x rfl; simpa [Machine.fetch] using this
  refine .instruction nz entry ⟨fun j hj => ?_, fun y hy => ?_⟩ ?_
  · rw [h.pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    refine placed.runs _ ?_
    conv => rhs; rw [e]
    rw [Expanded.bytes_append, Expand.bytes, ← h₂]
    simp only [List.length_singleton]
    omega
  · rw [word, decode_encode] at hy
    cases hy
    exact safe
  rw [h₃.fetch (k := 0) rfl (by simp) rfl ?_, he]
  rw [h.pc]
  have := placed.aligned
  have := bytes_mod (f.fn_code.take pos)
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- An instruction with one word that is not a jump. -/
theorem At.one (placed : Placed zones img lib.entry mem₀ f base) (h : At zones mem₀ f base pos s)
    (hi : f.fn_code[pos]? = some i) (size : Expand.byteSize i = 4) :
    ∃ x, lower (img.env f base) s.pc i = some [x] ∧ ∀ s', exec x s = some s' → s'.pc = s.pc + 4 →
      Safe zones x s → Step zones lib s E0 s' ∧ At zones mem₀ f base (pos + 1) s' := by
  obtain ⟨l, h₁, h₂, h₃⟩ := h.fetch placed hi
  rw [size] at h₂
  match l, h₂ with
  | [x], _ =>
    exact ⟨x, h₁, fun s' he hpc safe => ⟨h₃ x s' rfl he safe, h.next hi (by rw [hpc, size]; rfl) (safe.fixed he)⟩⟩

/-! ## Chunks -/

/-- The ranges of a copy. -/
structure Ranges (zones : Zones) (src dst : Address) (n : Nat) : Prop where
  apart : Apart src dst n
  small : n < 2 ^ 64
  source : ∀ i < n, zones.readable (src + BitVec.ofNat 64 i)
  target : ∀ i < n, zones.writable (dst + BitVec.ofNat 64 i)

theorem Ranges.reads (r : Ranges zones src dst n) {i : Nat} (h : k + i < n) :
    zones.readable (src + BitVec.ofNat 64 k + BitVec.ofNat 64 i) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact r.source _ h

theorem Ranges.writes (r : Ranges zones src dst n) {i : Nat} (h : k + i < n) :
    zones.writable (dst + BitVec.ofNat 64 k + BitVec.ofNat 64 i) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact r.target _ h

/-- The second word of a pair. -/
theorem Ranges.second (a : Address) (i : Nat) :
    a + BitVec.ofNat 64 k + 8 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 k + BitVec.ofNat 64 (8 + i) := by
  rw [BitVec.add_assoc _ 8, BitVec.ofNat_add 8]; rfl

theorem Ranges.keeps (r : Ranges zones src dst n) (hk : k ≤ n) (mem : Memory) :
    ∀ x, zones.fixed x → copied mem src dst k x = mem x :=
  fun x hx => copied_other fun i hi e => hx (e ▸ r.target i (by omega))

theorem Ranges.transfer (r : Ranges zones src dst n) {m m' mem : Memory} {k' : Nat} (hm : m = copied mem src dst k)
    (hm' : m' = copied mem src dst k') (le : k' ≤ k) (hj : j ≤ 8) (hk : k + j ≤ n) :
    writeBytes m (dst + BitVec.ofNat 64 k) j (BitVec.ofNat 64 (readBytes m' (src + BitVec.ofNat 64 k) j)) =
      copied mem src dst (k + j) := by
  subst hm hm'
  refine write_copied r.small hj hk fun i hi => ?_
  rw [read_copied r.apart r.small le hk, byte_read _ _ hj hi, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- Sixteen bytes, both words read before the first is written. -/
theorem Ranges.transfer_pair (r : Ranges zones src dst n) {m mem : Memory} (hm : m = copied mem src dst k) (hk : k + 16 ≤ n) :
    writeBytes (writeBytes m (dst + BitVec.ofNat 64 k) 8 (BitVec.ofNat 64 (readBytes m (src + BitVec.ofNat 64 k) 8)))
      (dst + BitVec.ofNat 64 k + 8) 8 (BitVec.ofNat 64 (readBytes m (src + BitVec.ofNat 64 k + 8) 8)) =
      copied mem src dst (k + 16) := by
  have next : ∀ a : Address, a + BitVec.ofNat 64 k + 8 = a + BitVec.ofNat 64 (k + 8) := by
    intro a; rw [BitVec.ofNat_add, ← BitVec.add_assoc]; rfl
  rw [next, next, r.transfer hm hm (Nat.le_refl _) (by decide) (by omega), r.transfer rfl hm (by omega) (by decide) (by omega)]

theorem Ranges.loads (r : Ranges zones src dst n) {x : Inst}
    (ht : touches x s = [⟨!true, src + BitVec.ofNat 64 k, 8⟩, ⟨!true, src + BitVec.ofNat 64 k + 8, 8⟩]) (hk : k + 16 ≤ n) :
    Safe zones x s :=
  .pair ht (fun i hi => r.reads (by omega)) fun i hi => by rw [Ranges.second]; exact r.reads (by omega)

theorem Ranges.stores (r : Ranges zones src dst n) {x : Inst}
    (ht : touches x s = [⟨!false, dst + BitVec.ofNat 64 k, 8⟩, ⟨!false, dst + BitVec.ofNat 64 k + 8, 8⟩]) (hk : k + 16 ≤ n) :
    Safe zones x s :=
  .pair ht (fun i hi => r.writes (by omega)) fun i hi => by rw [Ranges.second]; exact r.writes (by omega)

/-- Loads and stores that transfer `j` bytes of a general register. -/
structure Transfers (j : Nat) (load store : Access) : Prop where
  small : j ≤ 8
  kind : load.isLoad = true ∧ store.isLoad = false
  bytes : load.bytes = j ∧ store.bytes = j
  load : ∀ a t s, access load a t s = s.setR t (BitVec.ofNat 64 (readBytes s.mem a j))
  store : ∀ a t s, access store a t s = { s with mem := writeBytes s.mem a j (s.r t) }

theorem transfers_x : Transfers 8 .ldrx .strx := ⟨by decide, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
theorem transfers_w : Transfers 4 .ldrw .strw := ⟨by decide, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
theorem transfers_h : Transfers 2 .ldrh .strh := ⟨by decide, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
theorem transfers_b : Transfers 1 .ldrb .strb := ⟨by decide, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem Copying.setR (h : Copying T s₀ s src dst k) (r : Ireg) (hr : xr r ∈ T) (v : BitVec 64) :
    Copying T s₀ (s.setR (xr r) v) src dst k := by
  rw [setR_xr]
  refine ⟨h.mem, fun r' hr' => ?_, h.sp, h.d, h.flags⟩
  change (if r' = xr r then v else s.x r') = _
  rw [if_neg fun e => hr' (by rw [e]; exact hr), h.x r' hr']

theorem Copying.next (h : Copying T s₀ s src dst k) : Copying T s₀ s.next src dst k := ⟨h.mem, h.x, h.sp, h.d, h.flags⟩

theorem Copying.stored (h : Copying T s₀ s src dst k) {m : Memory} (hm : m = copied s₀.mem src dst j) :
    Copying T s₀ { s with mem := m } src dst j := ⟨hm, h.x, h.sp, h.d, h.flags⟩

@[simp] theorem setR_mem (s : MState) (r : Ireg) (v : BitVec 64) : (s.setR (xr r) v).mem = s.mem := by rw [setR_xr]
@[simp] theorem setR_pc (s : MState) (r : Ireg) (v : BitVec 64) : (s.setR (xr r) v).pc = s.pc := by rw [setR_xr]
@[simp] theorem next_mem (s : MState) : s.next.mem = s.mem := rfl
@[simp] theorem next_x (s : MState) : s.next.x = s.x := rfl
@[simp] theorem next_pc (s : MState) : s.next.pc = s.pc + 4 := rfl
theorem setR_same (s : MState) (r : Ireg) (v : BitVec 64) : (s.setR (xr r) v).x (xr r) = v := by
  rw [setR_xr]; exact if_pos rfl
theorem setR_other (s : MState) {r r' : Ireg} (h : r' ≠ r) (v : BitVec 64) : (s.setR (xr r) v).x (xr r') = s.x (xr r') := by
  rw [setR_xr]; exact if_neg fun e => h (xr_inj e)

/-! ## Copies of less than 64 bytes -/

/-- Registers that a small copy changes. -/
abbrev smallTemps : List Reg := [xr .X16, xr .X30]

/-- Base register and offset of a small copy point to `a`. -/
structure Points (s₀ : MState) (b : Iregsp) (o : Ptrofs) (a : Address) : Prop where
  eq : s₀.rsp (sr b) + o = a
  other : sr b ∉ smallTemps
  aligned : b = .XSP → s₀.sp.toNat % 16 = 0

theorem Points.now {b : Iregsp} {o : Ptrofs} {a : Address} (h : Points s₀ b o a) (st : Copying smallTemps s₀ s src dst k) :
    s.rsp (sr b) + o = a ∧ (b = .XSP → s.sp.toNat % 16 = 0) := by
  refine ⟨?_, fun hb => by rw [st.sp]; exact h.aligned hb⟩
  rw [← h.eq, MState.rsp, MState.rsp, st.sp]
  split
  · rfl
  · rw [st.x _ h.other]

theorem Points.advance {b : Iregsp} {o : Ptrofs} {a : Address} (h : Points s₀ b o (a + BitVec.ofNat 64 k)) (j : Nat) :
    Points s₀ b (POfs.add o (POfs.repr (j : Int))) (a + BitVec.ofNat 64 (k + j)) := by
  refine ⟨?_, h.other, h.aligned⟩
  have e : POfs.add o (POfs.repr (j : Int)) = o + BitVec.ofNat 64 j := congrArg (o + ·) (ofInt_natCast j)
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, ← h.eq, e, BitVec.add_assoc]

theorem small_chunk (placed : Placed zones img lib.entry mem₀ f base) {la sa : Access} (tr : Transfers j la sa)
    (r : Ranges zones src dst n) {rs rd : Iregsp} {os od : Ptrofs} {ld st : Instruction}
    (hl : ∀ e pc, lower e pc ld = one (lowerAccess e la (xr .X16) (.ADimm rs os)))
    (hs : ∀ e pc, lower e pc st = one (lowerAccess e sa (xr .X16) (.ADimm rd od)))
    (size : Expand.byteSize ld = 4 ∧ Expand.byteSize st = 4) (seg : Segment f pos ([ld, st] ++ c)) (at₀ : At zones mem₀ f base pos s)
    (ps : Points s₀ rs os (src + BitVec.ofNat 64 k)) (pd : Points s₀ rd od (dst + BitVec.ofNat 64 k))
    (cp : Copying smallTemps s₀ s src dst k) (hk : k + j ≤ n) :
    ∃ s', Star (Step zones) lib s E0 s' ∧ At zones mem₀ f base (pos + 2) s' ∧ Copying smallTemps s₀ s' src dst (k + j) := by
  obtain ⟨x, lx, step₁⟩ := at₀.one placed seg.head size.1
  obtain ⟨x', hx, e⟩ := one_some ((hl _ _).symm.trans lx)
  cases e
  obtain ⟨as, al⟩ := ps.now cp
  obtain ⟨ex, ht⟩ := offset_exec hx al
  rw [as, tr.load] at ex
  rw [as] at ht
  have cp₁ := (cp.setR .X16 (by simp) (BitVec.ofNat 64 (readBytes s.mem (src + BitVec.ofNat 64 k) j))).next
  obtain ⟨s₁, at₁⟩ := step₁ _ ex (by simp) (.load ht tr.kind.1 fun i hi => r.reads (by rw [tr.bytes.1] at hi; omega))
  obtain ⟨y, ly, step₂⟩ := at₁.one placed seg.tail.head size.2
  obtain ⟨y', hy, e⟩ := one_some ((hs _ _).symm.trans ly)
  cases e
  obtain ⟨ad, al⟩ := pd.now cp₁
  obtain ⟨ex, ht⟩ := offset_exec hy al
  rw [ad] at ht
  rw [ad, tr.store, r_xr, next_x, setR_same, next_mem, setR_mem, r.transfer cp.mem cp.mem (Nat.le_refl _) tr.small hk] at ex
  have cp₂ := (cp₁.stored (j := k + j) rfl).next
  obtain ⟨s₂, at₂⟩ := step₂ _ ex rfl (.store ht tr.kind.2 fun i hi => r.writes (by rw [tr.bytes.2] at hi; omega))
  exact ⟨_, .step s₁ (star_one (Step zones) s₂) rfl, at₂, cp₂⟩

theorem small_pair (placed : Placed zones img lib.entry mem₀ f base) (r : Ranges zones src dst n) {rs rd : Iregsp} {os od : Ptrofs}
    (seg : Segment f pos ([.Pldp .X16 .X30 (.ADimm rs os), .Pstp .X16 .X30 (.ADimm rd od)] ++ c)) (at₀ : At zones mem₀ f base pos s)
    (ps : Points s₀ rs os (src + BitVec.ofNat 64 k)) (pd : Points s₀ rd od (dst + BitVec.ofNat 64 k))
    (cp : Copying smallTemps s₀ s src dst k) (hk : k + 16 ≤ n) :
    ∃ s', Star (Step zones) lib s E0 s' ∧ At zones mem₀ f base (pos + 2) s' ∧ Copying smallTemps s₀ s' src dst (k + 16) := by
  obtain ⟨x, lx, step₁⟩ := at₀.one placed seg.head rfl
  obtain ⟨x', hx, e⟩ := one_some lx
  cases e
  obtain ⟨as, al⟩ := ps.now cp
  obtain ⟨ex, ht⟩ := pair_offset (by decide) hx al
  rw [as, if_pos rfl] at ex
  rw [as] at ht
  have cp₁ := ((cp.setR .X16 (by simp) (BitVec.ofNat 64 (readBytes s.mem (src + BitVec.ofNat 64 k) 8))).setR .X30 (by simp)
    (BitVec.ofNat 64 (readBytes s.mem (src + BitVec.ofNat 64 k + 8) 8))).next
  obtain ⟨s₁, at₁⟩ := step₁ _ ex (by simp) (r.loads ht hk)
  obtain ⟨y, ly, step₂⟩ := at₁.one placed seg.tail.head rfl
  obtain ⟨y', hy, e⟩ := one_some ly
  cases e
  obtain ⟨ad, al⟩ := pd.now cp₁
  obtain ⟨ex, ht⟩ := pair_offset (by decide) hy al
  rw [ad] at ht
  rw [ad, if_neg (by decide), r_xr, r_xr, next_x, setR_same, setR_other _ (by decide), setR_same, next_mem, setR_mem, setR_mem,
    r.transfer_pair cp.mem hk] at ex
  have cp₂ := (cp₁.stored (j := k + 16) rfl).next
  obtain ⟨s₂, at₂⟩ := step₂ _ ex rfl (r.stores ht hk)
  exact ⟨_, .step s₁ (star_one (Step zones) s₂) rfl, at₂, cp₂⟩

/-- Number of transfers in a copy. -/
def chunks (sz : Nat) : Nat := sz / 16 + sz / 8 % 2 + sz / 4 % 2 + sz / 2 % 2 + sz % 2

theorem chunks_small : ∀ sz < 16, (chunks sz = 0 → sz = 0) ∧ (8 ≤ sz → chunks (sz - 8) + 1 = chunks sz) ∧
    (sz < 8 → 4 ≤ sz → chunks (sz - 4) + 1 = chunks sz) ∧ (sz < 4 → 2 ≤ sz → chunks (sz - 2) + 1 = chunks sz) ∧
    (sz < 2 → 1 ≤ sz → chunks (sz - 1) + 1 = chunks sz) := by decide

theorem chunks_zero {sz : Nat} (h : chunks sz = 0) : sz = 0 :=
  (chunks_small sz (by unfold chunks at h; omega)).1 h

theorem chunks_large {sz : Nat} (h : 16 ≤ sz) : chunks (sz - 16) + 1 = chunks sz := by
  obtain ⟨t, rfl⟩ : ∃ t, sz = t + 16 := ⟨sz - 16, by omega⟩
  have h₁ : (t + 16) / 16 = t / 16 + 1 := by omega
  have h₂ : (t + 16) / 8 % 2 = t / 8 % 2 := by omega
  have h₃ : (t + 16) / 4 % 2 = t / 4 % 2 := by omega
  have h₄ : (t + 16) / 2 % 2 = t / 2 % 2 := by omega
  have h₅ : (t + 16) % 2 = t % 2 := by omega
  simp only [chunks, Nat.add_sub_cancel, h₁, h₂, h₃, h₄, h₅]
  omega

theorem chunks_bound : ∀ sz < 64, chunks sz ≤ 8 := by decide

theorem copySmall_runs (placed : Placed zones img lib.entry mem₀ f base) (r : Ranges zones src dst n) {rs rd : Iregsp} (fuel : Nat) :
    ∀ {os od : Ptrofs} {sz k pos : Nat} {s : MState}, chunks sz ≤ fuel → k + sz ≤ n →
      Segment f pos (Expand.copySmall fuel rs os rd od sz) → At zones mem₀ f base pos s →
      Points s₀ rs os (src + BitVec.ofNat 64 k) → Points s₀ rd od (dst + BitVec.ofNat 64 k) →
      Copying smallTemps s₀ s src dst k → ∃ s', Star (Step zones) lib s E0 s' ∧
        At zones mem₀ f base (pos + (Expand.copySmall fuel rs os rd od sz).length) s' ∧ Copying smallTemps s₀ s' src dst (k + sz) := by
  induction fuel with
  | zero =>
    intro os od sz k pos s hf _ _ at₀ _ _ cp
    obtain rfl := chunks_zero (Nat.le_zero.mp hf)
    exact ⟨s, .refl _, at₀, cp⟩
  | succ fuel ih =>
    intro os od sz k pos s hf hk seg at₀ ps pd cp
    have rest : ∀ (j : Nat) (c : Code), c.length = 2 → j ≤ sz →
        chunks (sz - j) + 1 = chunks sz →
        Segment f pos (c ++ Expand.copySmall fuel rs (POfs.add os (POfs.repr (j : Int))) rd (POfs.add od (POfs.repr (j : Int)))
          ((sz : Int) - (j : Int))) →
        (∃ s', Star (Step zones) lib s E0 s' ∧ At zones mem₀ f base (pos + 2) s' ∧ Copying smallTemps s₀ s' src dst (k + j)) →
        ∃ s', Star (Step zones) lib s E0 s' ∧ At zones mem₀ f base (pos + (c ++ Expand.copySmall fuel rs (POfs.add os (POfs.repr (j : Int))) rd
          (POfs.add od (POfs.repr (j : Int))) ((sz : Int) - (j : Int))).length) s' ∧ Copying smallTemps s₀ s' src dst (k + sz) := by
      intro j c hc hj count seg ⟨s₁, run₁, at₁, cp₁⟩
      rw [show (sz : Int) - (j : Int) = ((sz - j : Nat) : Int) by omega] at seg ⊢
      have seg' := seg.right
      rw [hc] at seg'
      obtain ⟨s₂, run₂, at₂, cp₂⟩ := ih (by omega) (by omega) seg' at₁ (ps.advance j) (pd.advance j) cp₁
      refine ⟨s₂, star_trans (Step zones) run₁ run₂ rfl, ?_, ?_⟩
      · rw [List.length_append, hc, ← Nat.add_assoc]; exact at₂
      · rwa [show k + sz = k + j + (sz - j) by omega]
    simp only [Expand.copySmall] at seg ⊢
    by_cases h₁ : (16 : Int) ≤ sz
    · rw [if_pos h₁] at seg ⊢
      exact rest 16 _ rfl (by omega) (chunks_large (by omega)) seg (small_pair placed r seg at₀ ps pd cp (by omega))
    rw [if_neg h₁] at seg ⊢
    by_cases h₂ : (8 : Int) ≤ sz
    · rw [if_pos h₂] at seg ⊢
      exact rest 8 _ rfl (by omega) ((chunks_small sz (by omega)).2.1 (by omega)) seg
        (small_chunk placed transfers_x r (fun _ _ => rfl) (fun _ _ => rfl) ⟨rfl, rfl⟩ seg at₀ ps pd cp (by omega))
    rw [if_neg h₂] at seg ⊢
    by_cases h₃ : (4 : Int) ≤ sz
    · rw [if_pos h₃] at seg ⊢
      exact rest 4 _ rfl (by omega) ((chunks_small sz (by omega)).2.2.1 (by omega) (by omega)) seg
        (small_chunk placed transfers_w r (fun _ _ => rfl) (fun _ _ => rfl) ⟨rfl, rfl⟩ seg at₀ ps pd cp (by omega))
    rw [if_neg h₃] at seg ⊢
    by_cases h₄ : (2 : Int) ≤ sz
    · rw [if_pos h₄] at seg ⊢
      exact rest 2 _ rfl (by omega) ((chunks_small sz (by omega)).2.2.2.1 (by omega) (by omega)) seg
        (small_chunk placed transfers_h r (fun _ _ => rfl) (fun _ _ => rfl) ⟨rfl, rfl⟩ seg at₀ ps pd cp (by omega))
    rw [if_neg h₄] at seg ⊢
    by_cases h₅ : (1 : Int) ≤ sz
    · rw [if_pos h₅] at seg ⊢
      exact rest 1 _ rfl (by omega) ((chunks_small sz (by omega)).2.2.2.2 (by omega) (by omega)) seg
        (small_chunk placed transfers_b r (fun _ _ => rfl) (fun _ _ => rfl) ⟨rfl, rfl⟩ seg at₀ ps pd cp (by omega))
    rw [if_neg h₅] at seg ⊢
    obtain rfl : sz = 0 := by omega
    exact ⟨s, .refl _, at₀, cp⟩

/-! ## Larger copies -/

abbrev bigTemps : List Reg := [xr .X14, xr .X15, xr .X16, xr .X17, xr .X30]

/-- The pointers of a large copy have moved with it. -/
structure Moving (s₀ s : MState) (src dst : Address) (k : Nat) : Prop where
  copy : Copying bigTemps s₀ s src dst k
  source : s.x (xr .X30) = src + BitVec.ofNat 64 k
  target : s.x (xr .X14) = dst + BitVec.ofNat 64 k

theorem ofNat_step (a : Address) (k j : Nat) : a + BitVec.ofNat 64 k + I64.repr (j : Int) = a + BitVec.ofNat 64 (k + j) := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, I64.repr, ofInt_natCast]

theorem big_chunk (placed : Placed zones img lib.entry mem₀ f base) {la sa : Access} (tr : Transfers j la sa)
    (r : Ranges zones src dst n) {ld st : Instruction}
    (hl : ∀ e pc, lower e pc ld = one (lowerAccess e la (xr .X16) (.ADpostincr (.RR1 .X30) (I64.repr (j : Int)))))
    (hs : ∀ e pc, lower e pc st = one (lowerAccess e sa (xr .X16) (.ADpostincr (.RR1 .X14) (I64.repr (j : Int)))))
    (size : Expand.byteSize ld = 4 ∧ Expand.byteSize st = 4) (seg : Segment f pos [ld, st]) (at₀ : At zones mem₀ f base pos s)
    (mv : Moving s₀ s src dst k) (hk : k + j ≤ n) :
    ∃ s', Star (Step zones) lib s E0 s' ∧ At zones mem₀ f base (pos + 2) s' ∧ Moving s₀ s' src dst (k + j) := by
  obtain ⟨cp, as, ad⟩ := mv
  obtain ⟨x, lx, step₁⟩ := at₀.one placed seg.head size.1
  obtain ⟨x', hx, e⟩ := one_some ((hl _ _).symm.trans lx)
  cases e
  obtain ⟨ex, ht⟩ := post_exec (s := s) (by decide) hx
  rw [as] at ht
  rw [as, tr.load, ofNat_step] at ex
  have cp₁ := ((cp.setR .X16 (by simp) (BitVec.ofNat 64 (readBytes s.mem (src + BitVec.ofNat 64 k) j))).setR .X30 (by simp)
    (src + BitVec.ofNat 64 (k + j))).next
  obtain ⟨s₁, at₁⟩ := step₁ _ ex (by simp) (.load ht tr.kind.1 fun i hi => r.reads (by rw [tr.bytes.1] at hi; omega))
  obtain ⟨y, ly, step₂⟩ := at₁.one placed seg.tail.head size.2
  obtain ⟨y', hy, e⟩ := one_some ((hs _ _).symm.trans ly)
  cases e
  obtain ⟨ex, ht⟩ := (fun {t} (_ : At zones mem₀ f base (pos + 1) t) => post_exec (s := t) (by decide) hy) at₁
  rw [next_x, setR_other _ (by decide), setR_other _ (by decide), ad] at ht
  rw [next_x, setR_other _ (by decide), setR_other _ (by decide), ad, tr.store, r_xr, next_x, setR_other _ (by decide), setR_same,
    next_mem, setR_mem, setR_mem, r.transfer cp.mem cp.mem (Nat.le_refl _) tr.small hk, ofNat_step] at ex
  have cp₂ := ((cp₁.stored (j := k + j) rfl).setR .X14 (by simp) (dst + BitVec.ofNat 64 (k + j))).next
  obtain ⟨s₂, at₂⟩ := step₂ _ ex (by simp) (.store ht tr.kind.2 fun i hi => r.writes (by rw [tr.bytes.2] at hi; omega))
  refine ⟨_, .step s₁ (star_one (Step zones) s₂) rfl, at₂, cp₂, ?_, ?_⟩
  · rw [next_x, setR_other _ (by decide)]
    dsimp only [next_x]
    exact setR_same _ _ _
  · rw [next_x, setR_same]

/-- The body of the loop, before the count. -/
theorem big_pair (placed : Placed zones img lib.entry mem₀ f base) (r : Ranges zones src dst n)
    (seg : Segment f pos ([.Pldp .X16 .X17 (.ADpostincr (.RR1 .X30) (I64.repr 16)),
      .Pstp .X16 .X17 (.ADpostincr (.RR1 .X14) (I64.repr 16))] ++ c)) (at₀ : At zones mem₀ f base pos s)
    (mv : Moving s₀ s src dst k) (hk : k + 16 ≤ n) :
    ∃ s', Star (Step zones) lib s E0 s' ∧ At zones mem₀ f base (pos + 2) s' ∧ Moving s₀ s' src dst (k + 16) ∧ s'.x (xr .X15) = s.x (xr .X15) := by
  obtain ⟨cp, as, ad⟩ := mv
  have step : ∀ a : Address, a + BitVec.ofNat 64 k + I64.repr 16 = a + BitVec.ofNat 64 (k + 16) := fun a => ofNat_step a k 16
  obtain ⟨x, lx, step₁⟩ := at₀.one placed seg.head rfl
  obtain ⟨x', hx, e⟩ := one_some lx
  cases e
  obtain ⟨ex, ht⟩ := pair_post (s := s) (by decide) (by decide) (by decide) hx
  rw [as] at ht
  rw [as, if_pos rfl, step] at ex
  have cp₁ := (((cp.setR .X16 (by simp) (BitVec.ofNat 64 (readBytes s.mem (src + BitVec.ofNat 64 k) 8))).setR .X17 (by simp)
    (BitVec.ofNat 64 (readBytes s.mem (src + BitVec.ofNat 64 k + 8) 8))).setR .X30 (by simp) (src + BitVec.ofNat 64 (k + 16))).next
  obtain ⟨s₁, at₁⟩ := step₁ _ ex (by simp) (r.loads ht hk)
  obtain ⟨y, ly, step₂⟩ := at₁.one placed seg.tail.head rfl
  obtain ⟨y', hy, e⟩ := one_some ly
  cases e
  obtain ⟨ex, ht⟩ := (fun {t} (_ : At zones mem₀ f base (pos + 1) t) => pair_post (s := t) (by decide) (by decide) (by decide) hy) at₁
  rw [next_x, setR_other (r' := .X14) _ (by decide), setR_other (r' := .X14) _ (by decide), setR_other (r' := .X14) _ (by decide),
    ad] at ht
  rw [if_neg (by decide), r_xr, r_xr, next_x, setR_other (r' := .X14) _ (by decide), setR_other (r' := .X14) _ (by decide),
    setR_other (r' := .X14) _ (by decide), ad, setR_other (r' := .X16) _ (by decide), setR_other (r' := .X16) _ (by decide), setR_same,
    setR_other (r' := .X17) _ (by decide), setR_same, next_mem, setR_mem, setR_mem, setR_mem, r.transfer_pair cp.mem hk, step] at ex
  have cp₂ := ((cp₁.stored (j := k + 16) rfl).setR .X14 (by simp) (dst + BitVec.ofNat 64 (k + 16))).next
  obtain ⟨s₂, at₂⟩ := step₂ _ ex (by simp) (r.stores ht hk)
  refine ⟨_, .step s₁ (star_one (Step zones) s₂) rfl, at₂, ⟨cp₂, ?_, ?_⟩, ?_⟩
  · rw [next_x, setR_other _ (by decide)]
    dsimp only [next_x]
    exact setR_same _ _ _
  · rw [next_x, setR_same]
  · rw [next_x, setR_other _ (by decide)]
    dsimp only [next_x]
    rw [setR_other _ (by decide), setR_other _ (by decide), setR_other _ (by decide)]

theorem copyLoop_runs (placed : Placed zones img lib.entry mem₀ f base) (r : Ranges zones src dst n) {lbl : Label}
    (label : labelOffset lbl f.fn_code = some (Expand.bytes (f.fn_code.take pos))) (seg : Segment f pos (Expand.copyLoop lbl))
    (count : Nat) (lt : count + 1 < 2 ^ 32) : ∀ {k : Nat} {s : MState}, k + 16 * (count + 1) ≤ n → At zones mem₀ f base pos s →
      Moving s₀ s src dst k → (s.x (xr .X15)).setWidth 32 = BitVec.ofNat 32 (count + 1) →
      ∃ s', Star (Step zones) lib s E0 s' ∧ At zones mem₀ f base (pos + 5) s' ∧ Moving s₀ s' src dst (k + 16 * (count + 1)) := by
  induction count with
  | zero =>
    intro k s hk at₀ mv hc
    have at₁ := at₀.next (s' := s) seg.head (by simp [Expand.byteSize]) fun _ _ => rfl
    obtain ⟨s₂, run₂, at₂, mv₂, hx⟩ := big_pair (c := [_, _]) placed r seg.tail at₁ mv (by omega)
    obtain ⟨x, lx, step₃⟩ := at₂.one placed seg.tail.tail.tail.head rfl
    obtain ⟨x', hx', e⟩ := one_some lx
    cases e
    obtain ⟨shift, imm, rfl, hi⟩ := addImmediate_some hx'
    have ex : exec (.addImm false true false shift imm (sr (.RR1 .X15)) (sr (.RR1 .X15))) s₂ =
        some (s₂.setR (xr .X15) (((s₂.x (xr .X15)).setWidth 32 - 1#32).setWidth 64)).next := by
      simp only [exec, hi, addSub_value, sized, sr, rsp_xr, setRsp_xr, Bool.false_eq_true, if_false, if_true]
      rfl
    obtain ⟨s₃, at₃⟩ := step₃ _ ex (by simp) (.quiet rfl)
    have mv₃ : Moving s₀ (s₂.setR (xr .X15) (((s₂.x (xr .X15)).setWidth 32 - 1#32).setWidth 64)).next src dst (k + 16) :=
      ⟨(mv₂.copy.setR .X15 (by simp) _).next, by rw [next_x, setR_other _ (by decide)]; exact mv₂.source,
        by rw [next_x, setR_other _ (by decide)]; exact mv₂.target⟩
    obtain ⟨l, hl, -, step₄⟩ := at₃.fetch placed seg.tail.tail.tail.tail.head
    obtain ⟨y, hy, rfl⟩ := one_some hl
    obtain ⟨imm, a, rfl, ha, ht⟩ := branchTo_some hy
    have ha : a = base + BitVec.ofNat 64 (Expand.bytes (f.fn_code.take pos)) := by
      rw [Env.label] at ha
      change (labelOffset lbl f.fn_code).map _ = _ at ha
      rw [label] at ha
      cases ha
      rfl
    have low : ((s₂.setR (xr .X15) (((s₂.x (xr .X15)).setWidth 32 - 1#32).setWidth 64)).next.x (xr .X15)).setWidth 32 =
        BitVec.ofNat 32 (0 + 1) - 1#32 := by
      rw [next_x, setR_same, hx, hc, BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]
    have ex := fun s => show exec (.compareBranch false true imm (xr .X15)) s =
      some (if ((s.x (xr .X15)).setWidth 32 == 0#32) != true then { s with pc := target s.pc imm } else s.next) by
        simp [exec]
    have run := star_trans (Step zones) run₂ (star_one (Step zones) s₃) rfl
    have ex := ex (s₂.setR (xr .X15) (((s₂.x (xr .X15)).setWidth 32 - 1#32).setWidth 64)).next
    rw [low, if_neg (by simp)] at ex
    refine ⟨_, star_trans (Step zones) run (star_one (Step zones) (step₄ _ _ rfl ex (.quiet rfl))) rfl, at₃.next seg.tail.tail.tail.tail.head rfl fun _ _ => rfl,
      ⟨mv₃.copy.next, mv₃.source, mv₃.target⟩⟩
  | succ count ih =>
    intro k s hk at₀ mv hc
    have at₁ := at₀.next (s' := s) seg.head (by simp [Expand.byteSize]) fun _ _ => rfl
    obtain ⟨s₂, run₂, at₂, mv₂, hx⟩ := big_pair (c := [_, _]) placed r seg.tail at₁ mv (by omega)
    obtain ⟨x, lx, step₃⟩ := at₂.one placed seg.tail.tail.tail.head rfl
    obtain ⟨x', hx', e⟩ := one_some lx
    cases e
    obtain ⟨shift, imm, rfl, hi⟩ := addImmediate_some hx'
    have ex : exec (.addImm false true false shift imm (sr (.RR1 .X15)) (sr (.RR1 .X15))) s₂ =
        some (s₂.setR (xr .X15) (((s₂.x (xr .X15)).setWidth 32 - 1#32).setWidth 64)).next := by
      simp only [exec, hi, addSub_value, sized, sr, rsp_xr, setRsp_xr, Bool.false_eq_true, if_false, if_true]
      rfl
    obtain ⟨s₃, at₃⟩ := step₃ _ ex (by simp) (.quiet rfl)
    have mv₃ : Moving s₀ (s₂.setR (xr .X15) (((s₂.x (xr .X15)).setWidth 32 - 1#32).setWidth 64)).next src dst (k + 16) :=
      ⟨(mv₂.copy.setR .X15 (by simp) _).next, by rw [next_x, setR_other _ (by decide)]; exact mv₂.source,
        by rw [next_x, setR_other _ (by decide)]; exact mv₂.target⟩
    obtain ⟨l, hl, -, step₄⟩ := at₃.fetch placed seg.tail.tail.tail.tail.head
    obtain ⟨y, hy, rfl⟩ := one_some hl
    obtain ⟨imm, a, rfl, ha, ht⟩ := branchTo_some hy
    have ha : a = base + BitVec.ofNat 64 (Expand.bytes (f.fn_code.take pos)) := by
      rw [Env.label] at ha
      change (labelOffset lbl f.fn_code).map _ = _ at ha
      rw [label] at ha
      cases ha
      rfl
    have low : ((s₂.setR (xr .X15) (((s₂.x (xr .X15)).setWidth 32 - 1#32).setWidth 64)).next.x (xr .X15)).setWidth 32 =
        BitVec.ofNat 32 (count + 1 + 1) - 1#32 := by
      rw [next_x, setR_same, hx, hc, BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]
    have ex := fun s => show exec (.compareBranch false true imm (xr .X15)) s =
      some (if ((s.x (xr .X15)).setWidth 32 == 0#32) != true then { s with pc := target s.pc imm } else s.next) by
        simp [exec]
    have run := star_trans (Step zones) run₂ (star_one (Step zones) s₃) rfl
    have ex := ex (s₂.setR (xr .X15) (((s₂.x (xr .X15)).setWidth 32 - 1#32).setWidth 64)).next
    have less : BitVec.ofNat 32 (count + 1 + 1) - 1#32 = BitVec.ofNat 32 (count + 1) := by
      rw [BitVec.ofNat_add (count + 1) 1]; bv_omega
    have nz : BitVec.ofNat 32 (count + 1) ≠ 0#32 := by
      intro h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this
      omega
    rw [low, less, if_pos (by simp [nz]), ht, ha] at ex
    obtain ⟨s₅, run₅, at₅, mv₅⟩ := ih (by omega) (k := k + 16) (s := { (s₂.setR (xr .X15) (((s₂.x (xr .X15)).setWidth 32 - 1#32).setWidth 64)).next with
      pc := base + BitVec.ofNat 64 (Expand.bytes (f.fn_code.take pos)) }) (by omega) ⟨rfl, at₃.same⟩
      ⟨⟨mv₃.copy.mem, mv₃.copy.x, mv₃.copy.sp, mv₃.copy.d, mv₃.copy.flags⟩, mv₃.source, mv₃.target⟩ (by rw [low, less])
    refine ⟨s₅, star_trans (Step zones) run (.step (step₄ _ _ rfl ex (.quiet rfl)) run₅ rfl) rfl, at₅, ?_⟩
    rwa [show k + 16 * (count + 1 + 1) = k + 16 + 16 * (count + 1) by omega]

theorem tail_piece (placed : Placed zones img lib.entry mem₀ f base) (r : Ranges zones src dst n) {la sa : Access} (tr : Transfers j la sa)
    {ld st : Instruction} {p : Prop} [Decidable p]
    (hl : ∀ e pc, lower e pc ld = one (lowerAccess e la (xr .X16) (.ADpostincr (.RR1 .X30) (I64.repr (j : Int)))))
    (hs : ∀ e pc, lower e pc st = one (lowerAccess e sa (xr .X16) (.ADpostincr (.RR1 .X14) (I64.repr (j : Int)))))
    (size : Expand.byteSize ld = 4 ∧ Expand.byteSize st = 4) (seg : Segment f pos (if p then [ld, st] else []))
    (at₀ : At zones mem₀ f base pos s) (mv : Moving s₀ s src dst k) (hk : k + (if p then j else 0) ≤ n) :
    ∃ s', Star (Step zones) lib s E0 s' ∧ At zones mem₀ f base (pos + (if p then [ld, st] else []).length) s' ∧
      Moving s₀ s' src dst (k + (if p then j else 0)) := by
  by_cases h : p
  · simp only [if_pos h] at seg hk ⊢
    exact big_chunk placed tr r hl hs size seg at₀ mv hk
  · simp only [if_neg h]
    exact ⟨s, .refl _, at₀, mv⟩

theorem copyTail_runs (placed : Placed zones img lib.entry mem₀ f base) (r : Ranges zones src dst n) {sz : Nat}
    (seg : Segment f pos (Expand.copyTail sz)) (at₀ : At zones mem₀ f base pos s) (mv : Moving s₀ s src dst k) (hk : k + sz % 16 ≤ n) :
    ∃ s', Star (Step zones) lib s E0 s' ∧ At zones mem₀ f base (pos + (Expand.copyTail sz).length) s' ∧
      Moving s₀ s' src dst (k + sz % 16) := by
  have sum : sz % 16 = (if 8 ≤ (sz : Int) % 16 then 8 else 0) + (if 4 ≤ (sz : Int) % 8 then 4 else 0) +
      (if 2 ≤ (sz : Int) % 4 then 2 else 0) + (if 1 ≤ (sz : Int) % 2 then 1 else 0) := by
    split <;> split <;> split <;> split <;> omega
  rw [sum] at hk ⊢
  simp only [← Nat.add_assoc] at hk ⊢
  unfold Expand.copyTail at seg ⊢
  simp only [List.length_append, ← Nat.add_assoc]
  obtain ⟨s₁, run₁, at₁, mv₁⟩ := tail_piece placed r transfers_x (fun _ _ => rfl) (fun _ _ => rfl) ⟨rfl, rfl⟩ seg.left.left.left at₀ mv
    (by omega)
  obtain ⟨s₂, run₂, at₂, mv₂⟩ := tail_piece placed r transfers_w (fun _ _ => rfl) (fun _ _ => rfl) ⟨rfl, rfl⟩ seg.left.left.right at₁ mv₁
    (by omega)
  have seg₃ := seg.left.right
  rw [List.length_append, ← Nat.add_assoc] at seg₃
  obtain ⟨s₃, run₃, at₃, mv₃⟩ := tail_piece placed r transfers_h (fun _ _ => rfl) (fun _ _ => rfl) ⟨rfl, rfl⟩ seg₃ at₂ mv₂ (by omega)
  have seg₄ := seg.right
  rw [List.length_append, List.length_append, ← Nat.add_assoc, ← Nat.add_assoc] at seg₄
  obtain ⟨s₄, run₄, at₄, mv₄⟩ := tail_piece placed r transfers_b (fun _ _ => rfl) (fun _ _ => rfl) ⟨rfl, rfl⟩ seg₄ at₃ mv₃ (by omega)
  exact ⟨s₄, star_trans (Step zones) run₁ (star_trans (Step zones) run₂ (star_trans (Step zones) run₃ run₄ rfl) rfl) rfl, at₄, mv₄⟩

end LCC.AArch64.Machine
