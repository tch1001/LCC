/- Callers exist. The entry contract is satisfied for every accepted program,
   every load bias in the lower half of the address space, every return
   address and all contents of the other registers, flags and memory. -/
import LCC.X86.Binary.Calls.Check

namespace LCC.Binary.Calls

open Asm AsmexpandProof Elf

/-- Link-time addresses and bytes of all functions and variables. -/
def pieces (T : List Fn) (V : List Var) : List (Nat × Bytes) :=
  T.map (fun f => (f.addr,f.body)) ++ V.map fun v => (v.addr,v.bytes)

def covers (bias a : Nat) (x : Nat × Bytes) : Bool :=
  decide (bias + x.1 ≤ a ∧ a < bias + x.1 + x.2.length)

/-- The loaded pieces over any other memory. -/
def image (P : List (Nat × Bytes)) (bias : Nat) (old : Machine.Mem) : Machine.Mem := fun a =>
  match P.find? (covers bias a) with
  | some x => (x.2[a - (bias + x.1)]?).getD 0
  | none => old a

/-- A caller with the given return slot, return address and state. -/
def callerState (P : List (Nat × Bytes)) (main bias sp ra : Nat) (s : State) : State :=
  { s with
    rip := BitVec.ofNat 64 (bias + main)
    regs := set s.regs rsp (BitVec.ofNat 64 sp)
    mem := write (image P bias s.mem) sp (digits 8 ra) }

theorem callerState_rsp {P main bias sp ra s} :
    (callerState P main bias sp ra s).regs rsp = BitVec.ofNat 64 sp :=
  show set s.regs rsp (BitVec.ofNat 64 sp) rsp = _ from if_pos rfl

/-- Two pieces with a common address are equal. -/
theorem Linked.disjoint {p T V} (h : Linked p T V) {x y : Nat × Bytes} (hx : x ∈ pieces T V)
    (hy : y ∈ pieces T V) {bias a : Nat} (cx : covers bias a x = true) (cy : covers bias a y = true) :
    x = y := by
  have cx := of_decide_eq_true cx
  have cy := of_decide_eq_true cy
  rcases List.mem_append.mp hx with hx | hx <;> rcases List.mem_append.mp hy with hy | hy <;>
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hx <;> obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hy <;>
    dsimp only at cx cy
  · rcases h.packed f hf g hg with e | e
    · rw [nodup_map h.distinct f hf g hg e]
    · omega
  · have := h.constant f hf g hg
    omega
  · have := h.constant g hg f hf
    omega
  · rcases h.single f hf g hg with e | e
    · rw [nodup_map h.names f hf g hg e]
    · omega

theorem Linked.piece {p T V} (h : Linked p T V) {x : Nat × Bytes} (hx : x ∈ pieces T V)
    {main bias sp ra : Nat} {s : State} (hs : bias + x.1 + x.2.length ≤ sp) :
    Machine.Holds (callerState (pieces T V) main bias sp ra s).mem (bias + x.1) x.2 := by
  refine List.ext_getElem (Machine.fetch_length ..) fun i h1 h2 => ?_
  have hi : i < x.2.length := h2
  have hget := fetch_get (m := (callerState (pieces T V) main bias sp ra s).mem) (p := bias + x.1) hi
  rw [List.getElem?_eq_getElem h1] at hget
  rw [Option.some.inj hget]
  change write _ _ _ _ = _
  rw [write_other (.inl (by omega))]
  have cx : covers bias (bias + x.1 + i) x = true := decide_eq_true (by omega)
  unfold image
  split
  · next y hy =>
    have cy : covers bias (bias + x.1 + i) y = true := List.find?_some (p := covers bias (bias + x.1 + i)) hy
    obtain rfl := h.disjoint (List.mem_of_find?_eq_some hy) hx cy cx
    rw [Nat.add_sub_cancel_left, List.getElem?_eq_getElem hi]
    rfl
  · next hn => exact absurd cx (List.find?_eq_none.mp hn x hx)

theorem Linked.high {p T V} (h : Linked p T V) {x : Nat × Bytes} (hx : x ∈ pieces T V) :
    x.1 + x.2.length ≤ 2^45 := by
  rcases List.mem_append.mp hx with hx | hx <;> obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hx
  · exact h.bounded f hf
  · exact h.extent f hf

theorem mem_function {T V} {f : Fn} (h : f ∈ T) : (f.addr,f.body) ∈ pieces T V :=
  List.mem_append_left _ (List.mem_map.mpr ⟨f,h,rfl⟩)

theorem mem_variable {T V} {v : Var} (h : v ∈ V) : (v.addr,v.bytes) ∈ pieces T V :=
  List.mem_append_right _ (List.mem_map.mpr ⟨v,h,rfl⟩)

/-- The contract holds with the stack anywhere above the loaded program. -/
theorem Linked.caller {p T V} (h : Linked p T V) {bias depth sp ra : Nat} {s : State} {f : Fn}
    (hf : f ∈ T) (hid : f.id = p.prog_main) (low : bias ≤ 2^45) (room : 2^46 + depth ≤ sp)
    (high : sp + 8 < 2^64) : Entry p T V bias depth (callerState (pieces T V) f.addr bias sp ra s) := by
  have hsp : ((callerState (pieces T V) f.addr bias sp ra s).regs rsp).toNat = sp := by
    rw [callerState_rsp, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  constructor
  · intro g hg hid'
    obtain ⟨_,h1,_⟩ := h.function f hf
    obtain ⟨_,h2,_⟩ := h.function g hg
    rw [hid, ← hid', h2] at h1
    rw [nodup_map h.distinct g hg f hf (Option.some.inj h1)]
    rfl
  · intro g hg
    have := h.bounded g hg
    exact h.piece (mem_function hg) (by dsimp only; omega)
  · intro v hv
    have := h.extent v hv
    exact h.piece (mem_variable hv) (by dsimp only; omega)
  · intro g hg
    have := h.bounded g hg
    omega
  · intro v hv
    have := h.extent v hv
    omega
  · rw [hsp]; omega
  · rw [hsp]; exact high
  · intro g hg
    have := h.bounded g hg
    rw [hsp]
    omega
  · intro v hv
    have := h.extent v hv
    rw [hsp]
    omega

theorem callerState_return {P main bias sp ra s} (high : sp < 2^64) (hra : ra < 2^64) :
    BitVec.ofNat 64 (read (callerState P main bias sp ra s).mem
      ((callerState P main bias sp ra s).regs rsp).toNat 8) = BitVec.ofNat 64 ra := by
  have hsp : ((callerState P main bias sp ra s).regs rsp).toNat = sp := by
    rw [callerState_rsp, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt high
  rw [hsp]
  have := read_write (mm := image P bias s.mem) (p := sp) (BitVec.ofNat 64 ra)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hra] at this
  exact this

/-- An entry state with this frame around it. -/
structure Framed (sp ra : Nat) (s s' : State) : Prop where
  flags : s'.flags = s.flags
  regs : ∀ r, r ≠ rsp → s'.regs r = s.regs r
  sp : s'.regs rsp = BitVec.ofNat 64 sp
  ret : BitVec.ofNat 64 (read s'.mem (s'.regs rsp).toNat 8) = BitVec.ofNat 64 ra

theorem Linked.inhabited {p T V} (h : Linked p T V) {bias depth sp ra : Nat}
    (low : bias ≤ 2^45) (room : 2^46 + depth ≤ sp) (high : sp + 8 < 2^64) (hra : ra < 2^64) (s : State) :
    ∃ s', Entry p T V bias depth s' ∧ Framed sp ra s s' := by
  obtain ⟨f,hf,hid,_⟩ := h.main
  exact ⟨callerState (pieces T V) f.addr bias sp ra s,h.caller hf hid low room high,rfl,
    fun r hr => if_neg hr,callerState_rsp,callerState_return (by omega) hra⟩

/-! ## Files -/

theorem loaded_of {exe : ByteArray} {l : Symbol} {bias : Nat} {m : Machine.Mem}
    (h : Machine.Holds m (bias + l.addr) (l.bytes exe)) : Machine.Loaded exe l bias m := by
  intro i hi
  have hget := fetch_get (m := m) (p := bias + l.addr) (n := (l.bytes exe).length) (k := i)
    (by rw [Symbol.bytes, slice_length]; exact hi)
  unfold Machine.Holds at h
  rw [h, Symbol.bytes, slice, List.getElem?_map, List.getElem?_range hi] at hget
  exact (Option.some.inj hget).symm

theorem Table.caller {u T V} (h : Table u T V) {bias depth s} (entry : Entry u.program T V bias depth s) :
    Caller u bias depth s := by
  have code : ∀ id l, Located u id l → ∃ f ∈ T, f.id = id ∧ f.addr = l.exe.addr ∧ f.body = l.exe.bytes u.exe := by
    intro id l hl
    have hm : id ∈ T.map Fn.id := by rw [h.complete]; exact hl.1
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hm
    obtain ⟨l',fn,d⟩ := h.described f hf
    obtain rfl := d.located.unique hl
    exact ⟨f,hf,rfl,d.addr,d.bytes⟩
  have data : ∀ id l, DataAt u id l → ∃ v ∈ V, v.addr = l.exe.addr ∧ v.bytes = l.exe.bytes u.exe := by
    intro id l hl
    have hm : id ∈ V.map Var.id := by rw [h.whole]; exact hl.1
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
    obtain ⟨l',d⟩ := h.named v hv
    obtain rfl := d.located.unique hl
    exact ⟨v,hv,d.addr,d.bytes⟩
  constructor
  · intro l hl
    obtain ⟨f,hf,hid,ha,_⟩ := code _ l hl
    rw [entry.rip f hf hid, ha]
  · intro id l hl
    obtain ⟨f,hf,_,ha,hb⟩ := code id l hl
    have := entry.code f hf
    rw [ha, hb] at this
    exact loaded_of this
  · intro id l hl
    obtain ⟨f,hf,_,ha,hb⟩ := code id l hl
    have := entry.range f hf
    rwa [ha, hb, Symbol.bytes, slice_length] at this
  · intro id l hl
    obtain ⟨v,hv,ha,hb⟩ := data id l hl
    have := entry.data v hv
    rw [ha, hb] at this
    exact loaded_of this
  · intro id l hl
    obtain ⟨v,hv,ha,hb⟩ := data id l hl
    have := entry.extent v hv
    rwa [ha, hb, Symbol.bytes, slice_length] at this
  · exact entry.room
  · exact entry.high
  · intro id l hl
    obtain ⟨f,hf,_,ha,hb⟩ := code id l hl
    have := entry.apart f hf
    rwa [ha, hb, Symbol.bytes, slice_length] at this
  · intro id l hl
    obtain ⟨v,hv,ha,hb⟩ := data id l hl
    have := entry.clear v hv
    rwa [ha, hb, Symbol.bytes, slice_length] at this

/-- Acceptance alone supplies a caller for every return address, any
    remaining registers, flags and memory, and any stack depth. -/
theorem check_inhabited {name p obj exe} (hc : check name p obj exe = true) {bias depth sp ra : Nat}
    (low : bias ≤ 2^45) (room : 2^46 + depth ≤ sp) (high : sp + 8 < 2^64) (hra : ra < 2^64) (s : State) :
    ∃ s', Caller ⟨name,p,obj,exe⟩ bias depth s' ∧ s'.flags = s.flags ∧
      (∀ r, r ≠ rsp → s'.regs r = s.regs r) ∧ s'.regs rsp = BitVec.ofNat 64 sp ∧
      BitVec.ofNat 64 (read s'.mem (s'.regs rsp).toNat 8) = BitVec.ofNat 64 ra := by
  obtain ⟨_,T,V,_,h⟩ := check_sound hc
  obtain ⟨s',he,hf⟩ := h.toLinked.inhabited low room high hra s
  exact ⟨s',h.caller he,hf.flags,hf.regs,hf.sp,hf.ret⟩

end LCC.Binary.Calls
