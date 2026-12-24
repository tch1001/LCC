/- `malloc` and `free` which obey the contract exist: an arena, of which
   `malloc` gives the next part and `free` takes nothing back. With them and
   the console functions an accepted image does run. -/
import LCC.X86.Binary.Calls.Functions

namespace LCC.Binary.Calls

open Asm AsmexpandProof
open AsmexpandProof.Open (Meaning Place places outcome)
open LCC.Cparser.CSemantics.Objects

/-- The arena has N bytes at A. Its first word is the start of the free part,
    and all blocks lie before that. -/
def arena (A N : Nat) : Domain where
  owns x := A ≤ x ∧ x < A + N
  ready H mm := A + 16 ≤ read mm A 8 ∧ read mm A 8 ≤ A + N ∧ ∀ x ∈ H, A + 16 ≤ x.1 ∧ x.1 + x.2 < read mm A 8
  only H mm mm' h hr := by
    have : read mm' A 8 = read mm A 8 := read_congr fun i hi => by
      refine h _ ⟨by omega,by omega⟩ fun ⟨x,hx,h1,_⟩ => ?_
      have := hr.2.2 x hx
      omega
    rw [this]
    exact hr

/-- The bytes for a block of n bytes: more than n, so that each block has an
    address of its own. -/
def blockSize (n : Nat) : Nat := (n + 16) / 16 * 16

theorem lt_blockSize (n : Nat) : n < blockSize n := by unfold blockSize; omega

/-- Give the next part of the arena, or return null if it is too small. -/
def provide (A N : Nat) (s : State) : State :=
  let p := read s.mem A 8
  let q := p + blockSize (s.regs 7).toNat
  if q ≤ A + N then { answered (.Vlong (BitVec.ofNat 64 p)) s with mem := write s.mem A (digits 8 q) }
  else answered (.Vlong 0) s

theorem read_digits {mm : Machine.Mem} {p x : Nat} (h : x < 2^64) : read (write mm p (digits 8 x)) p 8 = x := by
  have := congrArg BitVec.toNat (read_write (mm := mm) (p := p) (BitVec.ofNat 64 x))
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] at this
  rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_eq read_lt (by decide))] at this
  exact this

/-- Another memory in the arena, outside the blocks in use. -/
theorem Back.arena {A N depth : Nat} {s₀ s t : State} {H mm} (h : Back (arena A N) depth s₀ H s t)
    (hm : ∀ a, ¬ (A ≤ a ∧ a < A + N) ∨ Held H a → mm a = t.mem a) : Back (arena A N) depth s₀ H s { t with mem := mm } :=
  ⟨h.rip,h.sp,h.kept,fun a h1 h2 => (hm a h2).trans (h.memory a h1 h2)⟩

theorem provide_provided {A N depth : Nat} {s₀ s : State} {H} (hb : A + N < 2^64) (hp : 0 < A) (h : (arena A N).ready H s.mem) :
    Provided (arena A N) depth s₀ H s (provide A N s) := by
  have plain (v : Val) : Back (arena A N) depth s₀ H s (answered v s) :=
    (answered_answers (D := arena A N) ⟨[],.Xint,cc_default⟩ v h).back
  have zero (v : Val) : (answered v s).regs 0 = shown v := by
    have : (answered v s).regs 0 = if (0 : Reg) = rsp then s.regs rsp + 8 else if (0 : Reg) = 0 then shown v else s.regs 0 := rfl
    rw [this, if_neg (by decide), if_pos rfl]
  have hsize := lt_blockSize (s.regs 7).toNat
  have hr := h
  obtain ⟨h1,h2,h3⟩ := h
  unfold provide
  dsimp only
  generalize hq : read s.mem A 8 + blockSize (s.regs 7).toNat = q
  generalize hf : read s.mem A 8 = f at h1 h2 h3 hq
  generalize hn : (s.regs 7).toNat = n at hsize hq ⊢
  split
  · next hle =>
    have hr : read (write s.mem A (digits 8 q)) A 8 = q := read_digits (by omega)
    have back := (plain (.Vlong (BitVec.ofNat 64 f))).arena (mm := write s.mem A (digits 8 q)) fun a ha => by
      rw [answered_mem]
      refine write_other ?_
      rw [digits_length]
      rcases ha with ha | ⟨x,hx,h4,h5⟩
      · by_cases hl : a < A
        · exact .inl hl
        · refine .inr (Nat.le_of_not_lt fun hc => ha ⟨by omega,by omega⟩)
      · have := h3 x hx
        omega
    have rax : ((answered (.Vlong (BitVec.ofNat 64 f)) s).regs 0).toNat = f := by
      rw [zero]
      change (BitVec.ofNat 64 f).toNat = f
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine ⟨back,.inr ?_⟩
    dsimp only
    rw [rax, hn]
    refine ⟨⟨by omega,by omega,⟨by omega,by omega⟩,fun x hx hx' => ⟨⟨by omega,by omega⟩,fun ⟨y,hy,h4,h5⟩ => ?_⟩,
      fun y hy e => ?_⟩,?_⟩
    · have := h3 y hy
      omega
    · have := h3 y hy
      omega
    · refine ⟨?_,?_,fun x hx => ?_⟩ <;> rw [hr]
      · omega
      · omega
      · rcases List.mem_cons.mp hx with rfl | hx
        · dsimp only
          omega
        · have := h3 x hx
          omega
  · refine ⟨plain _,.inl ⟨zero _,?_⟩⟩
    rw [answered_mem]
    exact hr

/-- The arena is apart from the program and its caller, and it is new. -/
structure Arena (L : Parts) (bias depth A N : Nat) (s : State) : Prop where
  positive : 0 < A
  room : 16 ≤ N
  high : A + N < 2^64
  start : read s.mem A 8 = A + 16
  stack : A + N ≤ (s.regs rsp).toNat - depth ∨ (s.regs rsp).toNat + 8 ≤ A
  code : ∀ x a xs, A ≤ x → x < A + N → L.code a xs → x < bias + a ∨ bias + a + xs.length ≤ x
  data : ∀ x, A ≤ x → x < A + N → ¬ L.Owned bias x

theorem Arena.fits {L bias depth A N s} (h : Arena L bias depth A N s) (aligned : (s.regs rsp).toNat % 16 = 8) :
    (arena A N).Fits L bias depth s := by
  refine ⟨⟨Nat.le_of_eq h.start.symm,Nat.le_trans (Nat.le_of_eq h.start) (Nat.add_le_add_left h.room A),nofun⟩,
    fun x hx => ?_,fun x a xs hx => h.code x a xs hx.1 hx.2,fun x hx => h.data x hx.1 hx.2,aligned⟩
  · have := h.stack
    have := hx.1
    have := hx.2
    omega

/-- Without `malloc` and `free`. -/
def Parts.plain (L : Parts) : Parts := { L with gate := fun a name sg => L.gate a name sg ∧ managing name = false }

/-- With `malloc` and `free` of the arena among functions that obey the
    contract. -/
theorem Obeys.manages {F : Service} {L A N bias depth s₀ other} (ho : Obeys F L.plain (arena A N) bias depth s₀ other)
    (gates : ∀ a name sg, L.gate a name sg → a < 2^64) (one : ∀ a name sg name' sg', L.gate a name sg → L.gate a name' sg' → name = name')
    (hb : A + N < 2^64) (hp : 0 < A) : ∃ call, Obeys F L (arena A N) bias depth s₀ call := by
  classical
  let arrived (name : String) (s : State) : Prop := ∃ a sg, L.gate a name sg ∧ s.rip = BitVec.ofNat 64 (bias + a)
  have same {s : State} {a name sg name'} (hg : L.gate a name sg) (hr : s.rip = BitVec.ofNat 64 (bias + a))
      (h : arrived name' s) : name = name' := by
    obtain ⟨a',sg',hg',hr'⟩ := h
    have e := congrArg BitVec.toNat (hr.symm.trans hr')
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at e
    have h1 := gates _ _ _ hg
    have h2 := gates _ _ _ hg'
    obtain rfl : a = a' := by omega
    exact one _ _ _ _ _ hg hg'
  refine ⟨fun s => if arrived "malloc" s then (provide A N s,E0) else if arrived "free" s then (answered .Vundef s,E0) else other s,
    ?_,?_,?_,?_⟩
  · intro f e a name sg ps hg plain hps H s granted
    have h1 : ¬ arrived "malloc" s := fun h => by cases same hg granted.rip h; exact nomatch plain
    have h2 : ¬ arrived "free" s := fun h => by cases same hg granted.rip h; exact nomatch plain
    rw [if_neg h1, if_neg h2]
    exact ho.answers f e a name sg ps ⟨hg,plain⟩ plain hps H s granted
  · intro W e a name sg ps hg plain hps H s granted
    have h1 : ¬ arrived "malloc" s := fun h => by cases same hg granted.rip h; exact nomatch plain
    have h2 : ¬ arrived "free" s := fun h => by cases same hg granted.rip h; exact nomatch plain
    rw [if_neg h1, if_neg h2]
    exact ho.changes W e a name sg ps ⟨hg,plain⟩ plain hps H s granted
  · intro a sg hg H s granted
    rw [if_pos ⟨a,sg,hg,granted.rip⟩]
    exact ⟨provide_provided hb hp granted.ready,rfl⟩
  · intro a sg hg H s granted
    have h1 : ¬ arrived "malloc" s := fun h => nomatch same hg granted.rip h
    have kept (H') (hs : ∀ x ∈ H', x ∈ H) : Released (arena A N) depth s₀ H' s (answered .Vundef s) := by
      have hr : (arena A N).ready H' s.mem := ⟨granted.ready.1,granted.ready.2.1,fun x hx => granted.ready.2.2 x (hs x hx)⟩
      have := answered_answers (s₀ := s₀) (depth := depth) sg .Vundef hr
      exact ⟨this.back,this.ready⟩
    rw [if_neg h1, if_pos ⟨a,sg,hg,granted.rip⟩]
    exact ⟨fun _ => ⟨kept H fun _ h => h,rfl⟩,fun x _ _ => ⟨kept _ fun y hy => (List.mem_filter.mp hy).1,rfl⟩⟩

theorem Coherent.manages {F L A N bias depth s₀} (h : Coherent F L (arena A N) bias depth s₀)
    (gates : ∀ a name sg, L.gate a name sg → a < 2^64) (one : ∀ a name sg name' sg', L.gate a name sg → L.gate a name' sg' → name = name')
    (hb : A + N < 2^64) (hp : 0 < A) : ∃ call, Obeys F L (arena A N) bias depth s₀ call := by
  have plain : Coherent F L.plain (arena A N) bias depth s₀ := fun s name sg v tr name' sg' v' tr' h1 h2 => by
    obtain ⟨H,a,ps,vs,m,hg,h1⟩ := h1
    obtain ⟨H',a',ps',vs',m',hg',h2⟩ := h2
    exact h _ _ _ _ _ _ _ _ _ ⟨H,a,ps,vs,m,hg.1,h1⟩ ⟨H',a',ps',vs',m',hg'.1,h2⟩
  obtain ⟨_,ho⟩ := plain.obeys fun _ _ _ hg => hg.2
  exact ho.manages gates one hb hp

/-- Imports share an entry only if they are the same function. `malloc` and
    `free` may be among them. -/
def shareable (xs : List Calls.Import) : Bool := xs.all fun x =>
  decide (x.addr < 2^64) && (proj_sig_args x.sig).all classed && xs.all fun y => !decide (x.addr = y.addr) ||
    decide (x.name = y.name ∧ x.sig.sig_res = y.sig.sig_res ∧ (x.name = "printf" ∨ x.sig = y.sig))

theorem shareable_sound {u : Image} (h : shareable u.imports = true) :
    (∀ a name sg, u.parts.gate a name sg → a < 2^64) ∧ Consistent u.parts := by
  have one {x} (hx : u.Import x) := List.all_eq_true.mp h x (Image.mem_imports.mpr hx)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at one
  refine ⟨?_,?_⟩
  · rintro _ _ _ ⟨x,hx,_,rfl,rfl,rfl⟩
    exact (one hx).1.1
  · rintro _ _ _ _ _ ⟨x,hx,_,rfl,rfl,rfl⟩ ⟨y,hy,_,ha,rfl,rfl⟩
    have := List.all_eq_true.mp (one hx).2 y (Image.mem_imports.mpr hy)
    simp only [ha, decide_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at this
    exact ⟨this.1,this.2.1,this.2.2,(one hx).1.2⟩

/-- **An accepted image with `malloc` and `free` does run**, for every caller
    with an aligned stack and every arena: functions exist that obey the
    contract, and with them the bytes return, unless the arena was too small. -/
theorem Answers.allocator {u : Image} {depth pcs tr n} (h : Answers (Open.meaning Console.library) u.parts depth pcs tr n)
    (hi : shareable u.imports = true) {bias s} (caller : Caller u.parts bias depth s)
    (aligned : (s.regs rsp).toNat % 16 = 8) {A N : Nat} (new : Arena u.parts bias depth A N s) (flags : Nat → Flags) :
    ∃ call, Obeys (Open.meaning Console.library) u.parts (arena A N) bias depth s call ∧ ((∃ t,
      Exec (u.parts.Gate bias) (Popped s) (fun i => ⟨flags i,call⟩) s (loaded bias pcs) tr t ∧
        Returned (fun a => u.parts.Owned bias a ∨ A ≤ a ∧ a < A + N) n depth s t) ∨
      Starved u.parts bias (Popped s) (fun i => ⟨flags i,call⟩) s (loaded bias pcs) tr) := by
  obtain ⟨gates,hc⟩ := shareable_sound hi
  obtain ⟨call,hcall⟩ := (console_coherent gates hc (arena A N) bias depth s).manages gates
    (fun _ _ _ _ _ h h' => (hc _ _ _ _ _ h h').1) new.high new.positive
  exact ⟨call,hcall,h bias s caller (arena A N) (new.fits aligned) (fun i => ⟨flags i,call⟩) fun _ => hcall⟩

end LCC.Binary.Calls
