/- Callers exist. The entry contract is satisfied for every accepted pair,
   every load bias in the lower half of the address space, every return
   address and all contents of the other registers, flags and memory. -/
import LCC.X86.Binary.Calls.Check
import LCC.X86.Binary.PairImage

namespace LCC.Binary.Calls

open Asm AsmexpandProof Elf

def Fn.covers (f : Fn) (bias a : Nat) : Bool :=
  decide (bias + f.addr ≤ a ∧ a < bias + f.addr + f.body.length)

/-- The loaded functions over any other memory. -/
def image (T : List Fn) (bias : Nat) (old : Machine.Mem) : Machine.Mem := fun a =>
  match T.find? fun f => f.covers bias a with
  | some f => (f.body[a - (bias + f.addr)]?).getD 0
  | none => old a

/-- A caller with the given return slot, return address and state. -/
def callerState (T : List Fn) (main bias sp ra : Nat) (s : State) : State :=
  { s with
    rip := BitVec.ofNat 64 (bias + main)
    regs := set s.regs rsp (BitVec.ofNat 64 sp)
    mem := write (image T bias s.mem) sp (digits 8 ra) }

theorem callerState_rsp {T main bias sp ra s} :
    (callerState T main bias sp ra s).regs rsp = BitVec.ofNat 64 sp :=
  show set s.regs rsp (BitVec.ofNat 64 sp) rsp = _ from if_pos rfl

/-- Any two table entries with a common address are equal. -/
theorem Table.disjoint {name p obj exe T} (h : Table ⟨name,p,obj,exe⟩ T) (hv : Valid name p obj exe)
    {f g : Fn} (hf : f ∈ T) (hg : g ∈ T) {bias a : Nat} (cf : f.covers bias a = true)
    (cg : g.covers bias a = true) : f = g := by
  obtain ⟨s,fn,df⟩ := h.described f hf
  obtain ⟨t,gn,dg⟩ := h.described g hg
  by_cases e : f.id = g.id
  · refine nodup_block h.distinct f hf g hg ?_
    have := df.symbol
    rw [e, dg.symbol] at this
    exact (Option.some.inj this).symm
  · exfalso
    have hs := (hv.separated df.located dg.located e).2.2
    have cf := of_decide_eq_true cf
    have cg := of_decide_eq_true cg
    rw [df.addr, df.bytes, Symbol.bytes, slice_length] at cf
    rw [dg.addr, dg.bytes, Symbol.bytes, slice_length] at cg
    unfold Apart at hs
    omega

theorem image_get {name p obj exe T} (h : Table ⟨name,p,obj,exe⟩ T) (hv : Valid name p obj exe)
    {f : Fn} (hf : f ∈ T) {bias i : Nat} {old} (hi : i < f.body.length) :
    image T bias old (bias + f.addr + i) = f.body[i] := by
  have cf : f.covers bias (bias + f.addr + i) = true := decide_eq_true (by omega)
  unfold image
  split
  · next g hg =>
    have cg : g.covers bias (bias + f.addr + i) = true :=
      List.find?_some (p := fun g : Fn => g.covers bias (bias + f.addr + i)) hg
    have := h.disjoint hv (List.mem_of_find?_eq_some hg) hf cg cf
    subst this
    rw [Nat.add_sub_cancel_left, List.getElem?_eq_getElem hi]
    rfl
  · next hn => exact absurd cf (List.find?_eq_none.mp hn f hf)

/-- The contract holds with the stack anywhere above the loaded code. -/
theorem Table.caller {name p obj exe T} (h : Table ⟨name,p,obj,exe⟩ T) (hv : Valid name p obj exe)
    {bias depth sp ra : Nat} {s : State} {f : Fn} (hf : f ∈ T) (hid : f.id = p.prog_main)
    (low : bias ≤ 2^45) (room : 2^46 + depth ≤ sp) (high : sp + 8 < 2^64) :
    Caller ⟨name,p,obj,exe⟩ bias depth (callerState T f.addr bias sp ra s) := by
  have hsp : ((callerState T f.addr bias sp ra s).regs rsp).toNat = sp := by
    rw [callerState_rsp, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have place : ∀ id l, Located ⟨name,p,obj,exe⟩ id l → ∃ g ∈ T, g.addr = l.exe.addr ∧
      g.body = l.exe.bytes exe ∧ l.exe.addr + l.exe.size ≤ 2^45 := by
    intro id l hl
    have hm : id ∈ T.map Fn.id := by rw [h.complete]; exact hl.1
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hm
    obtain ⟨l',fn,d⟩ := h.described g hg
    have e := d.located.unique hl
    subst e
    have := h.bounded g hg
    rw [d.addr, d.bytes, Symbol.bytes, slice_length] at this
    exact ⟨g,hg,d.addr,d.bytes,this⟩
  constructor
  · intro l hl
    obtain ⟨l',fn,d⟩ := h.described f hf
    have hl' := d.located
    rw [hid] at hl'
    have e := hl'.unique hl
    subst e
    change BitVec.ofNat 64 (bias + f.addr) = _
    rw [d.addr]
  · intro id l hl
    obtain ⟨g,hg,ha,hb,hbound⟩ := place id l hl
    intro i hi
    change write _ _ _ _ = _
    have len : g.body.length = l.exe.size := by rw [hb, Symbol.bytes, slice_length]
    rw [write_other (.inl (by omega)), ← ha, image_get h hv hg (by omega)]
    simp only [hb, Symbol.bytes, slice, List.getElem_map, List.getElem_range]
  · intro id l hl
    obtain ⟨g,hg,ha,hb,hbound⟩ := place id l hl
    omega
  · rw [hsp]; omega
  · rw [hsp]; exact high
  · intro id l hl
    obtain ⟨g,hg,ha,hb,hbound⟩ := place id l hl
    rw [hsp]
    right
    omega

theorem callerState_return {T main bias sp ra s} (high : sp < 2^64) (hra : ra < 2^64) :
    BitVec.ofNat 64 (read (callerState T main bias sp ra s).mem
      ((callerState T main bias sp ra s).regs rsp).toNat 8) = BitVec.ofNat 64 ra := by
  have hsp : ((callerState T main bias sp ra s).regs rsp).toNat = sp := by
    rw [callerState_rsp, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt high
  rw [hsp]
  have := read_write (mm := image T bias s.mem) (p := sp) (BitVec.ofNat 64 ra)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hra] at this
  exact this

/-- Acceptance alone supplies a caller for every return address, any
    remaining registers, flags and memory, and any stack depth. -/
theorem check_inhabited {name p obj exe} (hc : check name p obj exe = true) {bias depth sp ra : Nat}
    (low : bias ≤ 2^45) (room : 2^46 + depth ≤ sp) (high : sp + 8 < 2^64) (hra : ra < 2^64) (s : State) :
    ∃ s', Caller ⟨name,p,obj,exe⟩ bias depth s' ∧ s'.flags = s.flags ∧
      (∀ r, r ≠ rsp → s'.regs r = s.regs r) ∧ s'.regs rsp = BitVec.ofNat 64 sp ∧
      BitVec.ofNat 64 (read s'.mem (s'.regs rsp).toNat 8) = BitVec.ofNat 64 ra := by
  obtain ⟨hv,T,_,h⟩ := check_sound hc
  obtain ⟨f,hf,hid,_⟩ := h.main
  exact ⟨callerState T f.addr bias sp ra s,h.caller hv hf hid low room high,rfl,
    fun r hr => if_neg hr,callerState_rsp,callerState_return (by omega) hra⟩

end LCC.Binary.Calls
