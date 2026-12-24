/- Callers exist. The entry contract is satisfied for every accepted program,
   every load bias in the lower half of the address space, every return
   address and all contents of the other registers, flags and memory. -/
import LCC.X86.Binary.Calls.Check

namespace LCC.Binary.Calls

open Asm AsmexpandProof Elf

/-- Link-time addresses and loaded bytes of all functions, constants and
    variables. -/
def pieces (T : List Fn) (V : List Var) (bias : Nat) : List (Nat × Bytes) :=
  T.flatMap Fn.texts ++ V.map fun v => (v.addr,v.load bias)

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

theorem Linked.text_disjoint {p T V} (h : Linked p T V) {f g : Fn} (hf : f ∈ T) (hg : g ∈ T) {x y : Nat × Bytes}
    (hx : x ∈ f.texts) (hy : y ∈ g.texts) : x = y ∨ Separate x.1 x.2.length y.1 y.2.length := by
  rcases List.mem_cons.mp hx with rfl | hx <;> rcases List.mem_cons.mp hy with rfl | hy
  · rcases h.packed f hf g hg with e | e
    · exact .inl (by rw [nodup_map h.distinct f hf g hg e])
    · exact .inr e
  · exact .inr ((h.pooled g hg y hy).1 f hf).symm
  · exact .inr ((h.pooled f hf x hx).1 g hg)
  · exact (h.pooled f hf x hx).2 g hg y hy

/-- Two pieces with a common address have the same byte there. -/
theorem Linked.disjoint {p T V} (h : Linked p T V) {x y : Nat × Bytes} {bias : Nat} (hx : x ∈ pieces T V bias)
    (hy : y ∈ pieces T V bias) {a : Nat} (cx : covers bias a x = true) (cy : covers bias a y = true) :
    x.2[a - (bias + x.1)]? = y.2[a - (bias + y.1)]? := by
  have cx := of_decide_eq_true cx
  have cy := of_decide_eq_true cy
  rcases List.mem_append.mp hx with hx | hx <;> rcases List.mem_append.mp hy with hy | hy
  · obtain ⟨f,hf,hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨g,hg,hy⟩ := List.mem_flatMap.mp hy
    rcases h.text_disjoint hf hg hx hy with e | e
    · rw [e]
    · omega
  · obtain ⟨f,hf,hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hy
    dsimp only at cy
    rw [Var.load_length] at cy
    have := h.constant f hf x hx g hg
    omega
  · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hx
    obtain ⟨g,hg,hy⟩ := List.mem_flatMap.mp hy
    dsimp only at cx
    rw [Var.load_length] at cx
    have := h.constant g hg y hy f hf
    omega
  · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hx
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hy
    dsimp only at cx cy
    rw [Var.load_length] at cx cy
    rcases h.single f hf g hg with e | e | ⟨_,_,e⟩
    · rw [nodup_map h.names f hf g hg e]
    · omega
    · have := Var.meets_get e bias (a := a - bias) (by omega) (by omega) (by omega) (by omega)
      dsimp only
      rwa [Nat.sub_sub, Nat.sub_sub] at this

theorem Linked.piece {p T V} (h : Linked p T V) {x : Nat × Bytes} {bias : Nat}
    (hx : x ∈ pieces T V bias) {main sp ra : Nat} {s : State} (hs : bias + x.1 + x.2.length ≤ sp) :
    Machine.Holds (callerState (pieces T V bias) main bias sp ra s).mem (bias + x.1) x.2 := by
  refine List.ext_getElem (Machine.fetch_length ..) fun i h1 h2 => ?_
  have hi : i < x.2.length := h2
  have hget := fetch_get (m := (callerState (pieces T V bias) main bias sp ra s).mem) (p := bias + x.1) hi
  rw [List.getElem?_eq_getElem h1] at hget
  rw [Option.some.inj hget]
  change write _ _ _ _ = _
  rw [write_other (.inl (by omega))]
  have cx : covers bias (bias + x.1 + i) x = true := decide_eq_true (by omega)
  unfold image
  split
  · next y hy =>
    have cy : covers bias (bias + x.1 + i) y = true := List.find?_some (p := covers bias (bias + x.1 + i)) hy
    rw [h.disjoint (List.mem_of_find?_eq_some hy) hx cy cx, Nat.add_sub_cancel_left, List.getElem?_eq_getElem hi]
    rfl
  · next hn => exact absurd cx (List.find?_eq_none.mp hn x hx)

theorem Linked.high {p T V} (h : Linked p T V) {x : Nat × Bytes} {bias : Nat} (hx : x ∈ pieces T V bias) :
    x.1 + x.2.length ≤ 2^45 := by
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨f,hf,hx⟩ := List.mem_flatMap.mp hx
    exact h.bounded f hf x hx
  · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hx
    dsimp only
    rw [Var.load_length]
    exact h.extent f hf

theorem mem_function {T V bias} {f : Fn} (h : f ∈ T) {x} (hx : x ∈ f.texts) : x ∈ pieces T V bias :=
  List.mem_append_left _ (List.mem_flatMap.mpr ⟨f,h,hx⟩)

theorem mem_variable {T V bias} {v : Var} (h : v ∈ V) : (v.addr,v.load bias) ∈ pieces T V bias :=
  List.mem_append_right _ (List.mem_map.mpr ⟨v,h,rfl⟩)

/-- The contract holds with the stack anywhere above the loaded program. -/
theorem Linked.caller {p T V} (h : Linked p T V) {bias depth sp ra : Nat} {s : State} {f : Fn}
    (hf : f ∈ T) (hid : f.id = p.prog_main) (still : ∀ f ∈ T, f.fixed = true → bias = 0) (low : bias ≤ 2^45) (room : 2^46 + depth ≤ sp)
    (high : sp + 8 < 2^64) : Entry p T V bias depth (callerState (pieces T V bias) f.addr bias sp ra s) := by
  have hsp : ((callerState (pieces T V bias) f.addr bias sp ra s).regs rsp).toNat = sp := by
    rw [callerState_rsp, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  constructor
  · intro g hg hid'
    obtain ⟨_,h1,_⟩ := h.function f hf
    obtain ⟨_,h2,_⟩ := h.function g hg
    rw [hid, ← hid', h2] at h1
    rw [nodup_map h.distinct g hg f hf (Option.some.inj h1)]
    rfl
  · intro g hg x hx
    have := h.bounded g hg x hx
    exact h.piece (mem_function hg hx) (by omega)
  · intro v hv
    have := h.extent v hv
    exact h.piece (mem_variable hv) (by dsimp only; rw [Var.load_length]; omega)
  · exact still
  · intro g hg x hx
    have := h.bounded g hg x hx
    omega
  · intro v hv
    have := h.extent v hv
    omega
  · rw [hsp]; omega
  · rw [hsp]; exact high
  · intro g hg x hx
    have := h.bounded g hg x hx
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
    (still : ∀ f ∈ T, f.fixed = true → bias = 0)
    (low : bias ≤ 2^45) (room : 2^46 + depth ≤ sp) (high : sp + 8 < 2^64) (hra : ra < 2^64) (s : State) :
    ∃ s', Entry p T V bias depth s' ∧ Framed sp ra s s' := by
  obtain ⟨f,hf,hid,_⟩ := h.main
  exact ⟨callerState (pieces T V bias) f.addr bias sp ra s,h.caller hf hid still low room high,rfl,
    fun r hr => if_neg hr,callerState_rsp,callerState_return (by omega) hra⟩

/-- Acceptance alone supplies a caller for every return address, any
    remaining registers, flags and memory, and any stack depth. -/
theorem Parts.Lists.inhabited {L : Parts} {p T V} (hL : L.Lists p T V) (h : Linked p T V)
    {bias depth sp ra : Nat} (still : L.fixed → bias = 0) (low : bias ≤ 2^45) (room : 2^46 + depth ≤ sp)
    (high : sp + 8 < 2^64) (hra : ra < 2^64) (s : State) : ∃ s', Caller L bias depth s' ∧ Framed sp ra s s' := by
  obtain ⟨s',he,hf⟩ := h.inhabited (fun f hf hx => still (hL.fixed f hf hx)) low room high hra s
  exact ⟨s',hL.caller.mpr ⟨still,he⟩,hf⟩

theorem check_inhabited {name p obj exe} (hc : check name p obj exe = true) {bias depth sp ra : Nat}
    (low : bias ≤ 2^45) (room : 2^46 + depth ≤ sp) (high : sp + 8 < 2^64) (hra : ra < 2^64) (s : State) :
    ∃ s', Caller (Input.parts ⟨name,p,obj,exe⟩) bias depth s' ∧ Framed sp ra s s' := by
  obtain ⟨_,T,V,_,h,_⟩ := check_sound hc
  exact h.lists.inhabited h.toLinked nofun low room high hra s

theorem checkRun_inhabited {name p obj exe fuel k} (hc : checkRun name p obj exe fuel = some k)
    {bias depth sp ra : Nat} (low : bias ≤ 2^45) (room : 2^46 + depth ≤ sp) (high : sp + 8 < 2^64)
    (hra : ra < 2^64) (s : State) :
    ∃ s', Caller (Input.parts ⟨name,p,obj,exe⟩) bias depth s' ∧ Framed sp ra s s' := by
  obtain ⟨_,T,V,_,h,_⟩ := checkRun_sound hc
  exact h.lists.inhabited h.toLinked nofun low room high hra s

end LCC.Binary.Calls
