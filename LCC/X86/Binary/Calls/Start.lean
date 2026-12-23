/- The entry contract of a machine caller, and the correspondence of its
   entry state with the startup state of the expanded Asm semantics. -/
import LCC.X86.Binary.Calls.Walk
import LCC.X86.Binary.Calls.Table
import LCC.X86.Binary.Validate
import LCC.X86.Binary.Call

namespace LCC.Binary.Calls

open Asm AsmexpandProof Elf

/-- What the machine provides at the first instruction of main. All other
    registers, all flags and all other memory are arbitrary. `depth` bytes
    below the return slot are ordinary writable stack. -/
structure Caller (u : Input) (bias depth : Nat) (s : State) : Prop where
  /-- RIP is the loaded address of main. -/
  rip : ∀ l, Located u u.program.prog_main l → s.rip = BitVec.ofNat 64 (bias + l.exe.addr)
  /-- Every function has the bytes of the linked image. -/
  code : ∀ id l, Located u id l → Machine.Loaded u.exe l.exe bias s.mem
  range : ∀ id l, Located u id l → bias + l.exe.addr + l.exe.size ≤ 2^64
  /-- The stack region neither wraps nor meets the code. -/
  room : depth ≤ (s.regs rsp).toNat
  high : (s.regs rsp).toNat + 8 < 2^64
  apart : ∀ id l, Located u id l →
    Apart ((s.regs rsp).toNat - depth) depth (bias + l.exe.addr) l.exe.size

/-- A table with a certificate for each internal function of a program. -/
structure Table (u : Input) (T : List Fn) : Prop where
  complete : T.map Fn.id = definedIds u.program
  described : ∀ f ∈ T, ∃ s fn, Describes u f s fn
  distinct : (T.map Fn.block).Nodup
  sound : ∀ f ∈ T, f.Sound T
  lengths : ∀ f ∈ T, f.lines.length < 2^64
  main : ∃ f ∈ T, f.id = u.program.prog_main ∧ f.args = 0
  /-- Link-time code addresses leave room for a stack above them. -/
  bounded : ∀ f ∈ T, f.addr + f.body.length ≤ 2^45

/-- The interpretation of Asm memory for one caller. -/
def world (b : LCC.Block) (top depth : Nat) : World := ⟨fun _ => none,fun _ _ => none,b,top,depth⟩

def env (T : List Fn) (b : LCC.Block) (bias depth : Nat) (s : State) : Env :=
  ⟨world b (s.regs rsp).toNat depth,T,bias,s⟩

theorem nodup_block {T : List Fn} (h : (T.map Fn.block).Nodup) :
    ∀ f ∈ T, ∀ g ∈ T, f.block = g.block → f = g := by
  induction T with
  | nil => exact fun _ hf => nomatch hf
  | cons x T ih =>
    rw [List.map_cons, List.nodup_cons] at h
    intro f hf g hg e
    rcases List.mem_cons.mp hf with hf' | hf' <;> rcases List.mem_cons.mp hg with hg' | hg'
    · rw [hf', hg']
    · refine (h.1 ?_).elim
      rw [← hf', e]
      exact List.mem_map_of_mem hg'
    · refine (h.1 ?_).elim
      rw [← hg', ← e]
      exact List.mem_map_of_mem hf'
    · exact ih h.2 f hf' g hg' e

theorem Table.good {u : Input} {T : List Fn} (h : Table u T) {bias depth s}
    (caller : Caller u bias depth s) (limit : (depth : Int) ≤ outer) {b : LCC.Block}
    (fresh : ∀ f ∈ T, f.block ≠ b) : (env T b bias depth s).Good (Genv.globalenv u.program) := by
  constructor
  · exact ⟨caller.room,limit,caller.high,nofun,nofun⟩
  · exact h.sound
  · intro f hf
    obtain ⟨s,fn,d⟩ := h.described f hf
    exact ⟨fn,d.symbol,d.code,d.lines⟩
  · exact nodup_block h.distinct
  · intro f hf
    unfold World.origin
    exact if_neg (fresh f hf)
  · intro f hf
    obtain ⟨l,fn,d⟩ := h.described f hf
    change Machine.Holds s.mem (bias + f.addr) f.body
    rw [d.addr, d.bytes]
    exact (caller.code _ l d.located).holds
  · intro f hf
    obtain ⟨l,fn,d⟩ := h.described f hf
    have := caller.range _ l d.located
    change bias + f.addr + f.body.length ≤ _
    rw [d.addr, d.bytes, Symbol.bytes, slice_length]
    exact this
  · intro f hf
    obtain ⟨l,fn,d⟩ := h.described f hf
    have := caller.apart _ l d.located
    have := caller.room
    change bias + f.addr + f.body.length ≤ (s.regs rsp).toNat - depth ∨ (s.regs rsp).toNat ≤ bias + f.addr
    rw [d.addr, d.bytes, Symbol.bytes, slice_length]
    unfold Apart at *
    omega

theorem outer_slot : POfs.repr (stackSize - 8) = ofs 0 := rfl

theorem start_inv {p : Asm.program} {st : Asm.State} (h : start p = some st) :
    ∃ m₀ m₁ b m, Genv.init_mem p = some m₀ ∧ Mem.alloc m₀ 0 stackSize = (m₁,b) ∧
      Mem.storev Mptr m₁ (.Vptr b (ofs 0)) Vnullptr = some m ∧
      st = .State (entryRegs p (.Vptr b (ofs 0)) .Vundef) m := by
  cases hm : Genv.init_mem p with
  | none => simp [start, hm] at h
  | some m₀ =>
    rcases ha : Mem.alloc m₀ 0 stackSize with ⟨m₁,b⟩
    simp only [start, hm, ha, Option.bind_eq_bind, Option.bind_some, outer_slot] at h
    cases hs : Mem.storev Mptr m₁ (.Vptr b (ofs 0)) Vnullptr with
    | none => simp [hs] at h
    | some m =>
      simp only [hs, Option.bind_some, pure, Option.some.injEq] at h
      exact ⟨m₀,m₁,b,m,rfl,ha,hs,h.symm⟩

theorem fresh_block {p : Asm.program} {m₀ m₁ b} {T : List Fn} (hm : Genv.init_mem p = some m₀)
    (ha : Mem.alloc m₀ 0 stackSize = (m₁,b))
    (h : ∀ f ∈ T, ∃ fn, Genv.find_funct_ptr (Genv.globalenv p) f.block = some fn) :
    ∀ f ∈ T, f.block ≠ b := by
  intro f hf e
  obtain ⟨fn,hfn⟩ := h f hf
  have hv := Genv.find_funct_ptr_not_fresh p hm hfn
  rw [e, Mem.alloc_result _ _ _ _ _ ha] at hv
  exact Pos.lt_irrefl _ hv

private theorem sentinel_load {m m' : LCC.Mem} {b : LCC.Block} {o : Ptrofs}
    (h : Mem.storev Mptr m (.Vptr b o) Vnullptr = some m') :
    Mem.loadv Mptr m' (.Vptr b o) = some Vnullptr := by
  have hs := Mem.storev_store _ _ _ _ _ _ h
  have hl := Mem.load_store_same _ _ _ _ _ _ hs
  have hr : Val.load_result Mptr Vnullptr = Vnullptr := rfl
  rw [hr] at hl
  simp only [Mem.storev] at h
  simp only [Mem.loadv]
  split at h
  · next hb =>
    have hb' : POfs.unsigned o + size_chunk Mptr ≤ I64.modulus := hb
    rw [if_pos hb']
    exact hl
  · exact nomatch h

/-- The startup states correspond, whatever registers, flags and stack
    contents the machine caller supplies. -/
theorem Table.begins {u : Input} {T : List Fn} (h : Table u T) {bias depth s}
    (caller : Caller u bias depth s) (limit : (depth : Int) ≤ outer) {st}
    (hs : start u.program = some st) :
    ∃ b, (env T b bias depth s).Good (Genv.globalenv u.program) ∧
      Match (env T b bias depth s) st s := by
  obtain ⟨m₀,m₁,b,m,hm,ha,hst,rfl⟩ := start_inv hs
  have fresh := fresh_block hm ha fun f hf => by
    obtain ⟨_,fn,d⟩ := h.described f hf
    exact ⟨_,d.code⟩
  have good := h.good caller limit fresh
  refine ⟨b,good,?_⟩
  obtain ⟨f,hf,hid,hargs⟩ := h.main
  obtain ⟨l,fn,d⟩ := h.described f hf
  refine Facts.arrive (f := f) (k := 0) (pc := 0) (A := .entry) (e := 0) (cs := s.regs) ?_ (h.sound f hf).entry
  have hsym := d.symbol
  rw [hid] at hsym
  obtain ⟨_,_,old,hacc⟩ := storev_inv hst
  have hz : POfs.unsigned (ofs 0) = outer - 0 := ofs_unsigned (by decide) (by decide)
  have blank : ∀ o, o < outer → cell m b o = .Undef := by
    intro o ho
    rw [old b o (.inr (.inl (by omega)))]
    unfold cell
    rw [Mem.alloc_contents _ _ _ _ _ ha, Mem.alloc_result _ _ _ _ _ ha, PMap.gss]
    rfl
  constructor
  · exact hf
  · change Genv.symbol_address _ _ _ = _
    unfold Genv.symbol_address
    rw [hsym]
    rfl
  · rfl
  · change s.rip = BitVec.ofInt 64 _
    rw [caller.rip l (hid ▸ d.located)]
    change _ = BitVec.ofInt 64 (((bias : Nat) : Int) + (f.addr : Nat) + 0)
    rw [d.addr, Int.add_zero, ← Int.natCast_add, BitVec.ofInt_natCast]
  · intro r
    by_cases hr : r = .RSP
    · subst hr
      refine Rel.stack.mpr ?_
      rw [slot_ofs, Int.sub_zero, BitVec.ofInt_natCast]
      exact (BitVec.ofNat_toNat .. |>.trans (BitVec.setWidth_eq _)).symm
    · have : entryRegs u.program (.Vptr b (ofs 0)) .Vundef (.IR r) = .Vundef := by
        simp [entryRegs, Pregmap.set, Pregmap.init, hr]
      rw [this]
      trivial
  · intro c n hc
    exact nomatch hc
  · constructor
    · intro b' o p hp
      unfold World.addr at hp
      split at hp
      · next hb =>
        split at hp
        · next ho =>
          change b' = b at hb
          rw [hb, blank o ho.2]
          trivial
        · exact nomatch hp
      · exact nomatch hp
    · intro o ho
      have : (0 : Int) ≤ (depth : Int) := Int.natCast_nonneg _
      exact blank o (Int.lt_of_lt_of_le ho (Int.sub_le_self _ this))
  · intro o k p hp
    unfold Mem.perm at hp
    rw [hacc] at hp
    exact Mem.perm_alloc_3 _ _ _ _ _ ha o k p hp
  · exact fun _ _ => rfl
  · rw [hargs]
    exact .base (sentinel_load hst)
  · exact Nat.zero_le _
  · exact ⟨nofun,nofun⟩
  · exact fun _ _ => rfl
  · exact nofun
  · exact nofun

end LCC.Binary.Calls
