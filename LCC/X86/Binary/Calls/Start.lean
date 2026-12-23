/- A loaded program and its entry state, whatever files it came from, and
   the correspondence with the startup state of the expanded Asm semantics. -/
import LCC.X86.Binary.Calls.Walk
import LCC.X86.Binary.Calls.Contents

namespace LCC.Binary.Calls

open Asm AsmexpandProof

abbrev Separate (a n b k : Nat) : Prop := a + n ≤ b ∨ b + k ≤ a

/-- A variable of the program, whose initial contents are these bytes. -/
structure Var.Holds (v : Var) (p : Asm.program) : Prop where
  symbol : Genv.find_symbol (Genv.globalenv p) v.id = some v.block
  info : ∃ g, Genv.find_var_info (Genv.globalenv p) v.block = some g ∧ g.gvar_volatile = false ∧
    contents g.gvar_init = some v.bytes

/-- Functions and variables of a program at their link-time addresses, with
    a certificate for each function. A program may have more variables, but
    then no certificate refers to them. -/
structure Linked (p : Asm.program) (T : List Fn) (V : List Var) : Prop where
  function : ∀ f ∈ T, ∃ fn, Genv.find_symbol (Genv.globalenv p) f.id = some f.block ∧
    Genv.find_funct_ptr (Genv.globalenv p) f.block = some (.Internal fn) ∧ fn.fn_code = f.code
  «variable» : ∀ v ∈ V, v.Holds p
  distinct : (T.map Fn.block).Nodup
  packed : ∀ f ∈ T, ∀ f' ∈ T, f.block = f'.block ∨ Separate f.addr f.body.length f'.addr f'.body.length
  single : ∀ v ∈ V, ∀ v' ∈ V, v.block = v'.block ∨ Separate v.addr v.bytes.length v'.addr v'.bytes.length
  names : (V.map Var.block).Nodup
  constant : ∀ f ∈ T, ∀ v ∈ V, Separate f.addr f.body.length v.addr v.bytes.length
  sound : ∀ f ∈ T, f.Sound T V
  lengths : ∀ f ∈ T, f.lines.length < 2^64
  /-- Registers hold no pointer at the start except RSP. -/
  main : ∃ f ∈ T, f.id = p.prog_main ∧ f.args = 0 ∧ rsp ∉ f.given
  /-- Link-time addresses leave room for a stack above them. -/
  bounded : ∀ f ∈ T, f.addr + f.body.length ≤ 2^45
  extent : ∀ v ∈ V, v.addr + v.bytes.length ≤ 2^45
  /-- No variable is at the null address. -/
  positive : ∀ v ∈ V, 0 < v.addr

/-- What the machine provides at the first instruction of main. All other
    registers, all flags and all other memory are arbitrary. `depth` bytes
    below the return slot are ordinary writable stack. -/
structure Entry (p : Asm.program) (T : List Fn) (V : List Var) (bias depth : Nat) (s : State) : Prop where
  rip : ∀ f ∈ T, f.id = p.prog_main → s.rip = BitVec.ofNat 64 (bias + f.addr)
  code : ∀ f ∈ T, Machine.Holds s.mem (bias + f.addr) f.body
  data : ∀ v ∈ V, Machine.Holds s.mem (bias + v.addr) v.bytes
  range : ∀ f ∈ T, bias + f.addr + f.body.length ≤ 2^64
  extent : ∀ v ∈ V, bias + v.addr + v.bytes.length < 2^64
  /-- The stack region neither wraps nor meets the code or the data. -/
  room : depth < (s.regs rsp).toNat
  high : (s.regs rsp).toNat + 8 < 2^64
  apart : ∀ f ∈ T, Separate ((s.regs rsp).toNat - depth) depth (bias + f.addr) f.body.length
  clear : ∀ v ∈ V, Separate ((s.regs rsp).toNat - depth) (depth + 8) (bias + v.addr) v.bytes.length

/-- The variables at their loaded addresses. -/
def placed (V : List Var) (bias : Nat) (b : LCC.Block) : Option (Nat × Nat) :=
  (V.find? fun v => decide (v.block = b)).map fun v => (bias + v.addr,v.bytes.length)

/-- The interpretation of Asm memory for one caller. -/
def world (V : List Var) (b : LCC.Block) (bias top depth : Nat) : World := ⟨placed V bias,b,top,depth⟩

def env (T : List Fn) (V : List Var) (b : LCC.Block) (bias depth : Nat) (s : State) : Env :=
  ⟨world V b bias (s.regs rsp).toNat depth,T,V,bias,s⟩

theorem placed_inv {V bias b a n} (h : placed V bias b = some (a,n)) :
    ∃ v ∈ V, v.block = b ∧ a = bias + v.addr ∧ n = v.bytes.length := by
  obtain ⟨v,hv,he⟩ := Option.map_eq_some_iff.mp h
  have hb : decide (v.block = b) = true := List.find?_some (p := fun v : Var => decide (v.block = b)) hv
  cases he
  exact ⟨v,List.mem_of_find?_eq_some hv,of_decide_eq_true hb,rfl,rfl⟩

theorem nodup_map {α β : Type} {g : α → β} {T : List α} (h : (T.map g).Nodup) :
    ∀ f ∈ T, ∀ f' ∈ T, g f = g f' → f = f' := by
  induction T with
  | nil => exact fun _ hf => nomatch hf
  | cons x T ih =>
    rw [List.map_cons, List.nodup_cons] at h
    intro f hf f' hf' e
    rcases List.mem_cons.mp hf with h1 | h1 <;> rcases List.mem_cons.mp hf' with h2 | h2
    · rw [h1, h2]
    · refine (h.1 ?_).elim
      rw [← h1, e]
      exact List.mem_map_of_mem h2
    · refine (h.1 ?_).elim
      rw [← h2, ← e]
      exact List.mem_map_of_mem h1
    · exact ih h.2 f h1 f' h2 e

theorem placed_eq {V : List Var} (h : (V.map Var.block).Nodup) {bias v} (hv : v ∈ V) :
    placed V bias v.block = some (bias + v.addr,v.bytes.length) := by
  unfold placed
  have hp : decide (v.block = v.block) = true := decide_eq_true rfl
  cases hg : V.find? fun g => decide (g.block = v.block) with
  | none => exact absurd hp (List.find?_eq_none.mp hg v hv)
  | some g =>
    have hb : decide (g.block = v.block) = true :=
      List.find?_some (p := fun g : Var => decide (g.block = v.block)) hg
    rw [nodup_map h g (List.mem_of_find?_eq_some hg) v hv (of_decide_eq_true hb)]
    rfl

theorem not_function {p : Asm.program} {b : LCC.Block} {f g}
    (hf : Genv.find_funct_ptr (Genv.globalenv p) b = some f)
    (hg : Genv.find_var_info (Genv.globalenv p) b = some g) : False := by
  have h1 := Genv.find_funct_ptr_iff.mp hf
  rw [Genv.find_var_info_iff.mp hg] at h1
  exact nomatch h1

theorem Linked.good {p : Asm.program} {T V} (h : Linked p T V) {bias depth s}
    (entry : Entry p T V bias depth s) (limit : (depth : Int) ≤ outer) {b : LCC.Block}
    (fresh : ∀ f ∈ T, f.block ≠ b) (new : ∀ v ∈ V, v.block ≠ b) :
    (env T V b bias depth s).Good (Genv.globalenv p) := by
  have none_of : ∀ {b'}, (∀ v ∈ V, v.block ≠ b') → placed V bias b' = none := by
    intro b' hb
    cases hp : placed V bias b' with
    | none => rfl
    | some x =>
      obtain ⟨v,hv,hb',_⟩ := placed_inv (a := x.1) (n := x.2) hp
      exact absurd hb' (hb v hv)
  constructor
  · refine ⟨entry.room,limit,entry.high,none_of new,?_,?_,?_⟩
    · intro b' a n hp
      obtain ⟨v,hv,_,rfl,rfl⟩ := placed_inv hp
      exact ⟨Nat.lt_of_lt_of_le (h.positive v hv) (Nat.le_add_left _ _),entry.extent v hv⟩
    · intro b' a n hp
      obtain ⟨v,hv,_,rfl,rfl⟩ := placed_inv hp
      have := entry.clear v hv
      have := entry.room
      change _ ≤ (s.regs rsp).toNat - depth ∨ (s.regs rsp).toNat + 8 ≤ _
      omega
    · intro b1 b2 a n a' n' hp hp' hb
      obtain ⟨v,hv,rfl,rfl,rfl⟩ := placed_inv hp
      obtain ⟨v',hv',rfl,rfl,rfl⟩ := placed_inv hp'
      rcases h.single v hv v' hv' with e | e
      · exact absurd e hb
      · omega
  · exact h.sound
  · exact h.function
  · exact nodup_map h.distinct
  · intro f hf
    unfold World.origin
    rw [if_neg (show ¬ f.block = (env T V b bias depth s).w.stk from fresh f hf)]
    obtain ⟨fn,_,hfn,_⟩ := h.function f hf
    rw [show (env T V b bias depth s).w.place f.block = none from none_of fun v hv e => ?_]
    · rfl
    · obtain ⟨g,hg,_⟩ := (h.variable v hv).info
      rw [e] at hg
      exact not_function hfn hg
  · exact fun v hv => ⟨(h.variable v hv).symbol,placed_eq h.names hv⟩
  · exact entry.code
  · exact entry.range
  · intro f hf
    have := entry.apart f hf
    have := entry.room
    change bias + f.addr + f.body.length ≤ (s.regs rsp).toNat - depth ∨ (s.regs rsp).toNat ≤ bias + f.addr
    omega
  · intro f hf b' a n hp
    obtain ⟨v,hv,rfl,rfl,rfl⟩ := placed_inv hp
    have := h.constant f hf v hv
    change bias + f.addr + f.body.length ≤ _ ∨ _ ≤ bias + f.addr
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

theorem fresh_block {p : Asm.program} {m₀ m₁ b b'} {d} (hm : Genv.init_mem p = some m₀)
    (ha : Mem.alloc m₀ 0 stackSize = (m₁,b)) (h : Genv.find_def (Genv.globalenv p) b' = some d) :
    b' ≠ b := by
  intro e
  have hv := Genv.find_def_not_fresh p hm h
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
theorem Linked.begins {p : Asm.program} {T V} (h : Linked p T V) {bias depth s}
    (entry : Entry p T V bias depth s) (limit : (depth : Int) ≤ outer) {st}
    (hs : start p = some st) :
    ∃ b, (env T V b bias depth s).Good (Genv.globalenv p) ∧ Match (env T V b bias depth s) st s := by
  obtain ⟨m₀,m₁,b,m,hm,ha,hst,rfl⟩ := start_inv hs
  have fresh : ∀ f ∈ T, f.block ≠ b := fun f hf => by
    obtain ⟨fn,_,hfn,_⟩ := h.function f hf
    exact fresh_block hm ha (Genv.find_funct_ptr_iff.mp hfn)
  have new : ∀ v ∈ V, v.block ≠ b := fun v hv => by
    obtain ⟨g,hg,_⟩ := (h.variable v hv).info
    exact fresh_block hm ha (Genv.find_var_info_iff.mp hg)
  have good := h.good entry limit fresh new
  refine ⟨b,good,?_⟩
  obtain ⟨f,hf,hid,hargs,hgiven⟩ := h.main
  obtain ⟨fn,hsym,_,_⟩ := h.function f hf
  rw [hid] at hsym
  obtain ⟨_,_,old,hacc⟩ := storev_inv hst
  have hz : POfs.unsigned (ofs 0) = outer - 0 := ofs_unsigned (by decide) (by decide)
  have blank : ∀ o, o < outer → cell m b o = .Undef := by
    intro o ho
    rw [old b o (.inr (.inl (by omega)))]
    unfold cell
    rw [Mem.alloc_contents _ _ _ _ _ ha, Mem.alloc_result _ _ _ _ _ ha, PMap.gss]
    rfl
  -- Blocks of variables are as `init_mem` left them.
  have same : ∀ b' o, b' ≠ b → cell m b' o = cell m₀ b' o := by
    intro b' o hb
    rw [old b' o (.inl hb)]
    unfold cell
    rw [Mem.alloc_contents _ _ _ _ _ ha, PMap.gso _ _ _ _ (by rwa [← Mem.alloc_result _ _ _ _ _ ha])]
  have filled : ∀ b' a n, placed V bias b' = some (a,n) → b' ≠ b ∧
      (∀ o k q, Mem.perm m b' o k q → 0 ≤ o ∧ o < n) ∧
      ∀ i < n, ∃ x, s.mem (a + i) = x ∧ x < 256 ∧ cell m b' i = .Byte (BitVec.ofNat 8 x) := by
    intro b' a n hp
    obtain ⟨v,hv,rfl,rfl,rfl⟩ := placed_inv hp
    obtain ⟨g,hg,hvol,hc⟩ := (h.variable v hv).info
    obtain ⟨h1,h2⟩ := contents_memory hg hm hvol hc
    have hb := new v hv
    refine ⟨hb,fun o k q hq => h1 o k q ?_,fun i hi => ?_⟩
    · unfold Mem.perm at hq
      rw [hacc] at hq
      exact Mem.perm_alloc_4 _ _ _ _ _ ha v.block o k q hq hb
    · obtain ⟨x,hx,hs,hcell⟩ := h2 i hi
      refine ⟨x,?_,hs,(same _ _ hb).trans hcell⟩
      have := entry.data v hv
      unfold Machine.Holds at this
      have hget := fetch_get (m := s.mem) (p := bias + v.addr) hi
      rw [this, hx] at hget
      exact (Option.some.inj hget).symm
  refine Facts.arrive (f := f) (k := 0) (pc := 0) (A := .entry f.given) (e := 0)
    (cs := bank (entryRegs p (.Vptr b (ofs 0)) .Vundef) s) ?_ (h.sound f hf).entry
  have undef : ∀ r, r ≠ .RSP → entryRegs p (.Vptr b (ofs 0)) .Vundef (.IR r) = .Vundef := by
    intro r hr
    simp [entryRegs, Pregmap.set, Pregmap.init, hr]
  constructor
  · exact hf
  · change Genv.symbol_address _ _ _ = _
    unfold Genv.symbol_address
    rw [hsym]
    rfl
  · rfl
  · change s.rip = BitVec.ofInt 64 _
    rw [entry.rip f hf hid]
    change _ = BitVec.ofInt 64 (((bias : Nat) : Int) + (f.addr : Nat) + 0)
    rw [Int.add_zero, ← Int.natCast_add, BitVec.ofInt_natCast]
  · intro r
    by_cases hr : r = .RSP
    · subst hr
      refine Rel.stack.mpr ?_
      rw [slot_ofs, Int.sub_zero, BitVec.ofInt_natCast]
      exact (BitVec.ofNat_toNat .. |>.trans (BitVec.setWidth_eq _)).symm
    · rw [undef r hr]
      trivial
  · intro c n hc
    exact nomatch hc
  · constructor
    · intro b' o q hq
      unfold World.addr at hq
      split at hq
      · next hb =>
        split at hq
        · next ho =>
          change b' = b at hb
          rw [hb, blank o ho.2]
          trivial
        · exact nomatch hq
      · obtain ⟨a,n,hp,lo,hi,rfl⟩ := World.data_some hq
        obtain ⟨x,hx,hs,hcell⟩ := (filled b' a n hp).2.2 o.toNat (by omega)
        rw [show (o.toNat : Int) = o by omega] at hcell
        rw [hcell, hx]
        change x = (BitVec.ofNat 8 x).toNat
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs]
    · intro o ho
      have : (0 : Int) ≤ (depth : Int) := Int.natCast_nonneg _
      exact blank o (Int.lt_of_lt_of_le ho (Int.sub_le_self _ this))
  · intro o k q hq
    unfold Mem.perm at hq
    rw [hacc] at hq
    exact Mem.perm_alloc_3 _ _ _ _ _ ha o k q hq
  · constructor
    · exact fun b' a n hp => (filled b' a n hp).2.1
    · intro b' a n hp o lo hi
      obtain ⟨x,_,_,hcell⟩ := (filled b' a n hp).2.2 o.toNat (by omega)
      rw [show (o.toNat : Int) = o by omega] at hcell
      rw [hcell]
      trivial
  · exact fun _ _ _ => rfl
  · rw [hargs]
    exact .base (sentinel_load hst)
  · exact Nat.zero_le _
  · exact ⟨nofun,nofun,nofun,nofun⟩
  · exact ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  · exact nofun
  · exact nofun
  · intro r hr
    rw [undef r fun e => hgiven (by rw [e] at hr; exact hr)]
    trivial

end LCC.Binary.Calls
