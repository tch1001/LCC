/- The premise about the memory at the first instruction of main, stated on
   the executable file and the names of the program: what a loader leaves
   when it maps the PT_LOAD segments and applies the relocations of the
   dynamic section. For an image which a checker accepts, this gives the
   premise `Caller` of the theorems, which speaks of the functions,
   constants and variables that the checker found. So no table of a checker
   is part of what is assumed. That real loaders leave such states is not
   proved; `tests/binary-loaded.sh` compares the definition with processes. -/
import LCC.X86.Binary.Calls.Perform

namespace LCC.Binary.Calls

open Asm AsmexpandProof LCC.Cparser.CSemantics.Objects

/-- Addresses for which the file says what memory holds at the start: all
    of a segment that is not writable, and in a writable one the object
    symbols which carry the name of an identifier of the program. The rest
    of a writable segment is left open, because the dynamic loader keeps
    data of its own there: glibc rewrites entries of the dynamic section in
    place (it adds the bias to the addresses in them and fills DT_DEBUG) and,
    for lazy binding, the second and third word of the table at DT_PLTGOT. -/
def Image.Settled (u : Image) (g : Segment) (a : Nat) : Prop :=
  g.flags / 2 % 2 = 0 ∨ ∃ id sym, u.At 1 id sym g ∧ sym.addr ≤ a ∧ a < sym.addr + sym.size

/-- Memory as a loader leaves it for this file at this bias. Every settled
    byte of a PT_LOAD segment is that of the file, or zero behind the part
    which the file has, unless a relocation of the dynamic section applies
    to it. A relocation of type R_X86_64_RELATIVE leaves the sum of the bias
    and its addend in its eight bytes. Nothing is said about the places of
    other relocations, which get addresses from other files, and nothing
    about memory outside of the segments. If two relocations had a byte in
    common, the first in the table would count here; a checked image has no
    such relocations (`Loadable`). -/
def Loaded (u : Image) (bias : Nat) (mm : Machine.Mem) : Prop :=
  ∀ g ∈ segments u.exe, ∀ a, g.addr ≤ a → a < g.addr + g.size → u.Settled g a →
    match (relocations u.exe).find? (Relocation.covers a) with
    | none => mm (bias + a) = g.byte u.exe a
    | some r => r.kind = 8 → mm (bias + a) = byteOf (bias + r.addend) (a - r.addr)

theorem relocated_get_none {rs bias a xs} {i : Nat} (h : rs.find? (Relocation.covers (a+i)) = none) :
    (relocated rs bias a xs)[i]? = xs[i]? := by
  induction xs generalizing a i with
  | nil => rfl
  | cons x xs ih =>
    rw [relocated]
    cases i with
    | zero =>
      rw [Nat.add_zero] at h
      rw [h]
      rfl
    | succ i =>
      rw [List.getElem?_cons_succ, List.getElem?_cons_succ]
      exact ih (by rwa [show a + 1 + i = a + (i + 1) by omega])

private theorem find_kept {α : Type} {p q : α → Bool} : ∀ {l : List α} {r : α}, l.find? q = some r → p r = true →
    (l.filter p).find? q = some r
  | [], _, h, _ => nomatch h
  | x :: l, r, h, hp => by
    cases hq : q x with
    | true =>
      simp only [List.find?_cons, hq] at h
      cases h
      simp only [List.filter_cons, hp, if_true, List.find?_cons, hq]
    | false =>
      simp only [List.find?_cons, hq] at h
      cases hpx : p x with
      | true =>
        simp only [List.filter_cons, hpx, if_true, List.find?_cons, hq]
        exact find_kept h hp
      | false =>
        simp only [List.filter_cons, hpx, Bool.false_eq_true, if_false]
        exact find_kept h hp

private theorem find_dropped {α : Type} {p q : α → Bool} {l : List α} (h : l.find? q = none) :
    (l.filter p).find? q = none :=
  List.find?_eq_none.mpr fun x hx => List.find?_eq_none.mp h x (List.mem_filter.mp hx).1

private theorem fetched_byte {mm : Machine.Mem} {p n i : Nat} (h : i < n) :
    (Machine.fetch mm p n)[i]? = some (mm (p + i)) := by
  unfold Machine.fetch
  rw [List.getElem?_map, List.getElem?_range h]
  rfl

private theorem bytes_get {g : Segment} {exe : ByteArray} {a n i : Nat} (h : i < n) :
    (g.bytes exe a n)[i]? = some (g.byte exe (a + i)) := by
  unfold Segment.bytes
  rw [List.getElem?_map, List.getElem?_range h]
  rfl

private theorem bytes_length (g : Segment) (exe : ByteArray) (a n : Nat) : (g.bytes exe a n).length = n := by
  unfold Segment.bytes
  rw [List.length_map, List.length_range]

private theorem covers_inside {r : Relocation} {a n i : Nat} (hi : i < n) (h : r.covers (a + i) = true) :
    ¬ Separate a n r.addr 8 := by
  unfold Relocation.covers at h
  have := of_decide_eq_true h
  intro s
  rcases s with s | s <;> omega

/-- Bytes to which no relocation applies are those of the file. -/
theorem Loaded.plain {u : Image} {bias mm} (h : Loaded u bias mm) {g : Segment} (hg : g ∈ segments u.exe)
    {a n : Nat} (inside : g.Contains a n) (settled : ∀ i < n, u.Settled g (a + i))
    (free : ∀ r ∈ relocations u.exe, Separate a n r.addr 8) :
    Machine.Holds mm (bias + a) (g.bytes u.exe a n) := by
  unfold Machine.Holds
  rw [bytes_length]
  apply List.ext_getElem?
  intro i
  by_cases hi : i < n
  · have here := h g hg (a + i) (by have := inside.1; omega) (by have := inside.2; omega) (settled i hi)
    have none : (relocations u.exe).find? (Relocation.covers (a+i)) = none :=
      List.find?_eq_none.mpr fun r hr hc => covers_inside hi hc (free r hr)
    rw [none] at here
    rw [fetched_byte hi, bytes_get hi, Nat.add_assoc]
    exact congrArg some here
  · rw [List.getElem?_eq_none (by rw [Machine.fetch_length]; omega),
      List.getElem?_eq_none (by rw [bytes_length]; omega)]

/-- Bytes to which only relocations of type R_X86_64_RELATIVE apply are
    those of the file after these relocations. -/
theorem Loaded.data {u : Image} {bias mm} (h : Loaded u bias mm) {g : Segment} (hg : g ∈ segments u.exe)
    {a n : Nat} (inside : g.Contains a n) (settled : ∀ i < n, u.Settled g (a + i))
    (free : ∀ r ∈ relocations u.exe, r.kind ≠ 8 → Separate a n r.addr 8) :
    Machine.Holds mm (bias + a) (relocated (relative u.exe) bias a (g.bytes u.exe a n)) := by
  unfold Machine.Holds relative
  rw [relocated_length, bytes_length]
  apply List.ext_getElem?
  intro i
  by_cases hi : i < n
  · have here := h g hg (a + i) (by have := inside.1; omega) (by have := inside.2; omega) (settled i hi)
    rw [fetched_byte hi, Nat.add_assoc]
    cases hf : (relocations u.exe).find? (Relocation.covers (a+i)) with
    | none =>
      rw [hf] at here
      rw [relocated_get_none (find_dropped hf), bytes_get hi]
      exact congrArg some here
    | some r =>
      rw [hf] at here
      have hr := List.mem_of_find?_eq_some hf
      have hc : r.covers (a + i) = true := List.find?_some hf
      have k8 : r.kind = 8 := Decidable.byContradiction fun hk => covers_inside hi hc (free r hr hk)
      rw [relocated_get (by rw [bytes_length]; exact hi) (find_kept (p := fun r => decide (r.kind = 8)) hf
        (decide_eq_true k8))]
      exact congrArg some (here k8)
  · rw [List.getElem?_eq_none (by rw [Machine.fetch_length]; omega),
      List.getElem?_eq_none (by rw [relocated_length, bytes_length]; omega)]

/-- What `Loaded` says of the byte at a link-time address of a segment,
    when the address is settled; `none` under a relocation of another type.
    `tests/binary-loaded.sh` compares it with the memory of real processes. -/
def Loaded.expected (exe : ByteArray) (bias : Nat) (g : Segment) (a : Nat) : Option Nat :=
  match (relocations exe).find? (Relocation.covers a) with
  | none => some (g.byte exe a)
  | some r => if r.kind = 8 then some (byteOf (bias + r.addend) (a - r.addr)) else none

theorem Loaded.expects {u : Image} {bias mm} (h : Loaded u bias mm) {g : Segment} (hg : g ∈ segments u.exe)
    {a : Nat} (lo : g.addr ≤ a) (hi : a < g.addr + g.size) (settled : u.Settled g a) {x : Nat}
    (hx : Loaded.expected u.exe bias g a = some x) : mm (bias + a) = x := by
  have here := h g hg a lo hi settled
  unfold Loaded.expected at hx
  cases hf : (relocations u.exe).find? (Relocation.covers a) with
  | none =>
    rw [hf] at here hx
    exact here.trans (Option.some.inj hx)
  | some r =>
    rw [hf] at here hx
    dsimp only at hx
    split at hx
    · next k8 => exact (here k8).trans (Option.some.inj hx)
    · exact nomatch hx

/-- And `Loaded` says no more than that. -/
theorem Loaded.of_expected {u : Image} {bias mm}
    (h : ∀ g ∈ segments u.exe, ∀ a, g.addr ≤ a → a < g.addr + g.size → u.Settled g a →
      ∀ x, Loaded.expected u.exe bias g a = some x → mm (bias + a) = x) : Loaded u bias mm := by
  intro g hg a lo hi settled
  have here := h g hg a lo hi settled
  unfold Loaded.expected at here
  cases hf : (relocations u.exe).find? (Relocation.covers a) with
  | none =>
    rw [hf] at here
    exact here _ rfl
  | some r =>
    rw [hf] at here
    dsimp only at here ⊢
    intro k8
    rw [if_pos k8] at here
    exact here _ rfl

/-- A constant of the code is in a segment that is not writable, and no
    relocation applies to it. -/
theorem Image.pool_loaded {u : Image} {x : Nat × Bytes} (h : x ∈ u.pool) :
    ∃ g ∈ segments u.exe, ∃ n, g.Contains x.1 n ∧ x.2 = g.bytes u.exe x.1 n ∧ g.flags / 2 % 2 = 0 ∧
      ∀ r ∈ relocations u.exe, Separate x.1 n r.addr 8 := by
  unfold Image.pool at h
  dsimp only at h
  obtain ⟨y,_,hy⟩ := List.mem_filterMap.mp h
  split at hy
  · next hc =>
    obtain ⟨g,hg,rfl⟩ := Option.map_eq_some_iff.mp hy
    have hin := List.find?_some hg
    have hin := of_decide_eq_true hin
    exact ⟨g,List.mem_of_find?_eq_some hg,y.2,hin.1,rfl,hin.2.1,fun r hr =>
      of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hc).2 r hr)⟩
  · exact nomatch hy

/-- What the loader and the start-up code provide at the first instruction
    of main, in terms of the executable file: its segments are in memory as
    `Loaded` says, at addresses that do not wrap; a file of type ET_EXEC is
    at its link-time addresses; RIP is at the symbol `main`; and below RSP
    there are `depth` bytes which, with the return slot, meet no segment.
    All registers but RIP and RSP, all flags and all other memory are
    arbitrary. -/
structure Booted (u : Image) (bias depth : Nat) (s : State) : Prop where
  rip : ∀ sym g, u.At 2 u.program.prog_main sym g → s.rip = BitVec.ofNat 64 (bias + sym.addr)
  loaded : Loaded u bias s.mem
  still : word u.exe 16 2 = 2 → bias = 0
  mapped : ∀ g ∈ segments u.exe, bias + g.addr + g.size < 2^64
  room : depth < (s.regs rsp).toNat
  high : (s.regs rsp).toNat + 8 < 2^64
  apart : ∀ g ∈ segments u.exe, Separate ((s.regs rsp).toNat - depth) (depth + 8) (bias + g.addr) g.size

/-- For a checked image the state after loading is a caller in the sense of
    the theorems: every function and constant has the bytes which the
    checker decoded, and every variable its initial value. -/
theorem Image.Table.boots {u : Image} {H : Raw.Marks} {T V} (h : u.Table T V H) {bias depth s}
    (b : Booted u bias depth s) : Caller u.parts bias depth s := by
  have rigid : u.rigid = true → bias = 0 := fun hf => by
    unfold Image.rigid at hf
    exact b.still (of_decide_eq_true (Bool.and_eq_true_iff.mp hf).1)
  refine h.lists.caller.mpr ⟨rigid,?_⟩
  have seg : ∀ {type id sym g}, u.At type id sym g → g ∈ segments u.exe ∧ g.Contains sym.addr sym.size := by
    intro type id sym g hat
    have hin := List.find?_some hat.found
    exact ⟨List.mem_of_find?_eq_some hat.found,of_decide_eq_true hin⟩
  have text : ∀ f ∈ T, ∀ x ∈ f.texts, ∃ g ∈ segments u.exe, g.Contains x.1 x.2.length ∧
      Machine.Holds s.mem (bias + x.1) x.2 := by
    intro f hf x hx
    obtain ⟨sym,g,d⟩ := h.described f hf
    rcases List.mem_cons.mp hx with rfl | hx
    · obtain ⟨hg,hin⟩ := seg d.at_
      refine ⟨g,hg,?_,?_⟩
      · dsimp only
        rw [d.bytes, bytes_length, d.addr]
        exact hin
      · dsimp only
        rw [d.bytes, d.addr]
        exact b.loaded.plain hg hin (fun _ _ => .inl (by rw [d.executable.1])) d.untouched
    · rw [d.pool] at hx
      obtain ⟨g,hg,n,hin,hb,fixed,free⟩ := Image.pool_loaded hx
      refine ⟨g,hg,?_,?_⟩
      · rw [hb, bytes_length]
        exact hin
      · rw [hb]
        exact b.loaded.plain hg hin (fun _ _ => .inl fixed) free
  have data : ∀ v ∈ V, ∃ g ∈ segments u.exe, g.Contains v.addr v.size ∧
      Machine.Holds s.mem (bias + v.addr) (v.load bias) := by
    intro v hv
    obtain ⟨sym,g,d⟩ := h.named v hv
    obtain ⟨hg,hin⟩ := seg d.at_
    have hb := d.bytes bias rigid
    have len : v.size = sym.size := by
      have := congrArg List.length hb
      rwa [v.load_length, relocated_length, bytes_length] at this
    refine ⟨g,hg,?_,?_⟩
    · rw [d.addr, len]
      exact hin
    · rw [hb, d.addr]
      exact b.loaded.data hg hin
        (fun i hi => .inr ⟨v.id,sym,d.at_,Nat.le_add_right _ _,Nat.add_lt_add_left hi _⟩) d.internal
  refine ⟨fun f hf hid => ?_,fun f hf x hx => (text f hf x hx).choose_spec.2.2,
    fun v hv => (data v hv).choose_spec.2.2,fun f hf hx => ?_,fun f hf x hx => ?_,fun v hv => ?_,b.room,b.high,
    fun f hf x hx => ?_,fun v hv => ?_⟩
  · obtain ⟨sym,g,d⟩ := h.described f hf
    rw [d.addr]
    exact b.rip sym g (hid ▸ d.at_)
  · obtain ⟨_,_,d⟩ := h.described f hf
    exact rigid (d.fixed.symm.trans hx)
  · obtain ⟨g,hg,hin,_⟩ := text f hf x hx
    have := b.mapped g hg
    have := hin.2
    omega
  · obtain ⟨g,hg,hin,_⟩ := data v hv
    have := b.mapped g hg
    have := hin.2
    omega
  · obtain ⟨g,hg,hin,_⟩ := text f hf x hx
    have := hin.1
    have := hin.2
    rcases b.apart g hg with s | s
    · exact .inl (by omega)
    · exact .inr (by omega)
  · obtain ⟨g,hg,hin,_⟩ := data v hv
    have := hin.1
    have := hin.2
    rcases b.apart g hg with s | s
    · exact .inl (by omega)
    · exact .inr (by omega)

/-! ## Such states exist -/

private theorem pairwise_mem {α : Type} {R : α → α → Prop} (symm : ∀ x y, R x y → R y x) :
    ∀ {l : List α}, l.Pairwise R → ∀ {a b}, a ∈ l → b ∈ l → a ≠ b → R a b
  | [], _, _, _, h, _, _ => nomatch h
  | x :: l, h, a, b, ha, hb, ne => by
    obtain ⟨h1,h2⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp ha with ea | ia
    · rcases List.mem_cons.mp hb with eb | ib
      · exact absurd (ea.trans eb.symm) ne
      · exact ea ▸ h1 b ib
    · rcases List.mem_cons.mp hb with eb | ib
      · exact eb ▸ symm _ _ (h1 a ia)
      · exact pairwise_mem symm h2 ia ib ne

/-- The loader's memory exists for every bias, when the segments are apart
    as `Loadable` says. -/
theorem Loaded.exists {u : Image} (ok : Loadable u.exe) (bias : Nat) : ∃ mm, Loaded u bias mm := by
  generalize hexe : u.exe = exe at ok
  refine ⟨fun x =>
    match (segments exe).find? fun g => decide (g.addr ≤ x - bias ∧ x - bias < g.addr + g.size) with
    | some g =>
      (match (relocations exe).find? (Relocation.covers (x - bias)) with
      | none => g.byte exe (x - bias)
      | some r => byteOf (bias + r.addend) (x - bias - r.addr))
    | none => 0,fun g hg a lo hi _ => ?_⟩
  rw [hexe] at hg ⊢
  have apart := ok.1.2
  dsimp only
  rw [Nat.add_sub_cancel_left]
  cases hf : (segments exe).find? fun g => decide (g.addr ≤ a ∧ a < g.addr + g.size) with
  | none => exact absurd (decide_eq_true ⟨lo,hi⟩) (List.find?_eq_none.mp hf g hg)
  | some g' =>
    have hin := List.find?_some hf
    have hin := of_decide_eq_true hin
    have same : g' = g := Decidable.byContradiction fun ne => by
      have := pairwise_mem (fun x y h => Or.symm h) apart (List.mem_of_find?_eq_some hf) hg ne
      omega
    subst same
    dsimp only
    split
    · rfl
    · exact fun _ => rfl

/-- A state after loading exists for every bias and every stack above the
    segments, so the theorems about `Booted` states are not empty. -/
theorem Booted.exists {u : Image} (ok : Loadable u.exe) {bias depth sp : Nat} (still : word u.exe 16 2 = 2 → bias = 0)
    (below : ∀ g ∈ segments u.exe, bias + g.addr + g.size ≤ sp - depth) (room : depth < sp) (high : sp + 8 < 2^64)
    (s : State) : ∃ s', Booted u bias depth s' := by
  obtain ⟨mm,hm⟩ := Loaded.exists ok bias
  have hsp : (set s.regs rsp (BitVec.ofNat 64 sp) rsp).toNat = sp := by
    rw [set_same, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  classical
  refine ⟨{ s with
    rip := if h : ∃ sym g, u.At 2 u.program.prog_main sym g then BitVec.ofNat 64 (bias + h.choose.addr) else 0
    regs := set s.regs rsp (BitVec.ofNat 64 sp)
    mem := mm },fun sym g hat => ?_,hm,still,fun g hg => ?_,?_,?_,fun g hg => ?_⟩
  · have ex : ∃ sym g, u.At 2 u.program.prog_main sym g := ⟨sym,g,hat⟩
    dsimp only
    rw [dif_pos ex]
    obtain ⟨g',hat'⟩ := ex.choose_spec
    rw [(hat'.unique hat).1]
  · have := below g hg
    omega
  · rw [hsp]; exact room
  · rw [hsp]; exact high
  · rw [hsp]
    have := below g hg
    exact .inr (by omega)

/-! ## The checkers -/

theorem checkImage_boots {name p exe} (hc : checkImage name p exe = true) {bias depth s}
    (b : Booted ⟨name,p,exe⟩ bias depth s) : Caller (Image.parts ⟨name,p,exe⟩) bias depth s := by
  obtain ⟨_,_,_,T,V,_,h,_⟩ := checkImage_sound hc
  exact h.boots b

theorem checkImageRun_boots {name p exe fuel k} (hc : checkImageRun name p exe fuel = some k) {bias depth s}
    (b : Booted ⟨name,p,exe⟩ bias depth s) : Caller (Image.parts ⟨name,p,exe⟩) bias depth s := by
  obtain ⟨_,_,_,T,V,_,h,_⟩ := checkImageRun_sound hc
  exact h.boots b

theorem checkImageRaw_boots {H name p exe} (hc : checkImageRaw H name p exe = true) {bias depth s}
    (b : Booted ⟨name,p,exe⟩ bias depth s) : Caller (Image.parts ⟨name,p,exe⟩) bias depth s := by
  obtain ⟨_,_,_,T,V,h,_⟩ := checkImageRaw_sound hc
  exact h.boots b

/-- Also for `checkImageWith`, `checkImageRawWith` and `checkImageWrites`,
    which are instances of this checker. -/
theorem checkImageServed_boots {F H name p exe fuel k} (hc : checkImageServed F H name p exe fuel = some k)
    {bias depth s} (b : Booted ⟨name,p,exe⟩ bias depth s) : Caller (Image.parts ⟨name,p,exe⟩) bias depth s := by
  obtain ⟨_,_,_,T,V,h,_⟩ := checkImageServed_sound hc
  exact h.boots b

/-- **A statically accepted image, loaded and started.** If the expanded Asm
    of the program terminates with a trace and a result, then from every
    state which a loader leaves (`Booted`), with every domain of external
    functions that is apart from the program (`Domain.Fits`), every choice
    of undefined flags and all external functions that obey the contract
    (`Obeys`), the machine runs through the same link-time addresses with
    the same events to the return address of main's caller with that
    result, unless `malloc` returned null before. -/
theorem checkImageRaw_runs {F H name p exe} {tr : Trace} {n : Int32} {depth : Nat}
    (hc : checkImageRaw H name p exe = true)
    (hb : ProgramBehaves (Raw.semantics F H p) (.Terminates tr n)) (hd : External.Enough F p depth H) :
    ∃ pcs, ∀ bias s, Booted ⟨name,p,exe⟩ bias depth s → ∀ D : Domain,
      D.Fits (Image.parts ⟨name,p,exe⟩) bias depth s → ∀ choices : Nat → Choice,
      (∀ i, Obeys F (Image.parts ⟨name,p,exe⟩) D bias depth s (choices i).call) → (∃ t,
        Exec ((Image.parts ⟨name,p,exe⟩).Gate bias) (Popped s) choices s (loaded bias pcs) tr t ∧
          Returned (fun a => (Image.parts ⟨name,p,exe⟩).Owned bias a ∨ D.owns a) n depth s t) ∨
        Starved (Image.parts ⟨name,p,exe⟩) bias (Popped s) choices s (loaded bias pcs) tr := by
  obtain ⟨pcs,h⟩ := checkImageRaw_answers hc hb hd
  exact ⟨pcs,fun bias s b => h bias s (checkImageRaw_boots hc b)⟩

/-- The same for an image with guarded lines or with external functions
    that write, after one run of the Asm by the checker. -/
theorem checkImageServed_runs {F H name p exe fuel} {tr : Trace} {n : Int32} {depth : Nat}
    (hc : checkImageServed F H name p exe fuel = some depth)
    (hb : ProgramBehaves (F.semantics H p) (.Terminates tr n)) :
    ∃ pcs, ∀ bias s, Booted ⟨name,p,exe⟩ bias depth s → ∀ D : Domain,
      D.Fits (Image.parts ⟨name,p,exe⟩) bias depth s → ∀ choices : Nat → Choice,
      (∀ i, Obeys F (Image.parts ⟨name,p,exe⟩) D bias depth s (choices i).call) → (∃ t,
        Exec ((Image.parts ⟨name,p,exe⟩).Gate bias) (Popped s) choices s (loaded bias pcs) tr t ∧
          Returned (fun a => (Image.parts ⟨name,p,exe⟩).Owned bias a ∨ D.owns a) n depth s t) ∨
        Starved (Image.parts ⟨name,p,exe⟩) bias (Popped s) choices s (loaded bias pcs) tr := by
  obtain ⟨pcs,h⟩ := checkImageServed_terminates hc hb
  exact ⟨pcs,fun bias s b => h bias s (checkImageServed_boots hc b)⟩

/-! ## With a library that exists

`Performs` of `Perform.lean` has no premise about the C library, but its
start is still a `Caller`. Here both steps are taken together, so that what
is assumed is a statement about the file, the stack pointer and a free
arena. -/

/-- For every state that a loader leaves, with an aligned stack, and every
    arena of free memory there are external functions with this meaning
    which let the bytes run to the return address of main's caller, or up
    to a call of `malloc` for which the arena is too small. -/
def Starts (F : Service) (u : Image) (depth : Nat) (pcs : List Nat) (tr : Trace) (n : Int32) : Prop :=
  ∀ bias s, Booted u bias depth s → (s.regs rsp).toNat % 16 = 8 → ∀ A N, Arena u.parts bias depth A N s →
    ∀ flags : Nat → Flags, ∃ call, Obeys F u.parts (arena A N) bias depth s call ∧ ((∃ t,
      Exec (u.parts.Gate bias) (Popped s) (fun i => ⟨flags i,call⟩) s (loaded bias pcs) tr t ∧
        Returned (fun a => u.parts.Owned bias a ∨ A ≤ a ∧ a < A + N) n depth s t) ∨
      Starved u.parts bias (Popped s) (fun i => ⟨flags i,call⟩) s (loaded bias pcs) tr)

/-- Programs with `printf`, `malloc` and `free`, accepted without a run. -/
theorem checkImageRaw_starts {H name p exe} {tr : Trace} {n : Int32} {depth : Nat}
    (hc : checkImageRaw H name p exe = true) (hi : shareable (Image.imports ⟨name,p,exe⟩) = true)
    (hb : ProgramBehaves (Raw.semantics (Open.meaning Console.library) H p) (.Terminates tr n))
    (hd : External.Enough (Open.meaning Console.library) p depth H) :
    ∃ pcs, Starts (Open.meaning Console.library) ⟨name,p,exe⟩ depth pcs tr n := by
  obtain ⟨pcs,_,h⟩ := checkImageRaw_performs hc hi hb hd
  exact ⟨pcs,fun bias s b => h bias s (checkImageRaw_boots hc b)⟩

/-- The same with guarded lines, after one run of the Asm by the checker. -/
theorem checkImageRawWith_starts {H name p exe fuel} {tr : Trace} {n : Int32} {depth : Nat}
    (hc : checkImageRawWith (Open.meaning Console.library) H name p exe fuel = some depth)
    (hi : shareable (Image.imports ⟨name,p,exe⟩) = true)
    (hb : ProgramBehaves (Raw.semantics (Open.meaning Console.library) H p) (.Terminates tr n)) :
    ∃ pcs, Starts (Open.meaning Console.library) ⟨name,p,exe⟩ depth pcs tr n := by
  obtain ⟨pcs,_,h⟩ := checkImageRawWith_performs hc hi hb
  exact ⟨pcs,fun bias s b => h bias s (checkImageServed_boots hc b)⟩

/-- Programs whose library functions also write memory. -/
theorem checkImageWrites_starts {H name p exe fuel} {tr : Trace} {n : Int32} {depth : Nat}
    (hc : checkImageWrites Strings.console H name p exe fuel = some depth)
    (hi : composable (Image.imports ⟨name,p,exe⟩) = true)
    (hb : ProgramBehaves (Strict.semantics (Open.change Strings.console) H p) (.Terminates tr n)) :
    ∃ pcs, Starts (.writes Strings.console) ⟨name,p,exe⟩ depth pcs tr n := by
  obtain ⟨pcs,_,h⟩ := checkImageWrites_performs hc hi hb
  exact ⟨pcs,fun bias s b => h bias s (checkImageServed_boots hc b)⟩

/-! ## Loaded states with an arena exist -/

/-- Memory outside the segments does not matter. -/
theorem Loaded.congr {u : Image} {bias mm mm'} (h : Loaded u bias mm)
    (same : ∀ g ∈ segments u.exe, ∀ a, g.addr ≤ a → a < g.addr + g.size → mm' (bias + a) = mm (bias + a)) :
    Loaded u bias mm' := by
  intro g hg a lo hi st
  have := h g hg a lo hi st
  rw [same g hg a lo hi]
  exact this

/-- A state after loading with the stack pointer at `sp` and the first word
    of an arena above it. -/
theorem Booted.arena {u : Image} (ok : Loadable u.exe) {bias depth sp A : Nat} (still : word u.exe 16 2 = 2 → bias = 0)
    (below : ∀ g ∈ segments u.exe, bias + g.addr + g.size ≤ sp - depth) (room : depth < sp) (above : sp + 8 ≤ A)
    (high : A + 16 < 2^64) (s : State) :
    ∃ s', Booted u bias depth s' ∧ (s'.regs rsp).toNat = sp ∧ read s'.mem A 8 = A + 16 := by
  obtain ⟨mm,hm⟩ := Loaded.exists ok bias
  have hsp : (set s.regs rsp (BitVec.ofNat 64 sp) rsp).toNat = sp := by
    rw [set_same, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  classical
  refine ⟨{ s with
    rip := if h : ∃ sym g, u.At 2 u.program.prog_main sym g then BitVec.ofNat 64 (bias + h.choose.addr) else 0
    regs := set s.regs rsp (BitVec.ofNat 64 sp)
    mem := write mm A (digits 8 (A + 16)) },⟨fun sym g hat => ?_,hm.congr fun g hg a lo hi => ?_,still,
      fun g hg => ?_,?_,?_,fun g hg => ?_⟩,hsp,read_digits (by omega)⟩
  · have ex : ∃ sym g, u.At 2 u.program.prog_main sym g := ⟨sym,g,hat⟩
    dsimp only
    rw [dif_pos ex]
    obtain ⟨g',hat'⟩ := ex.choose_spec
    rw [(hat'.unique hat).1]
  · have := below g hg
    exact write_other (.inl (by omega))
  · have := below g hg
    omega
  · rw [hsp]; exact room
  · rw [hsp]; omega
  · rw [hsp]
    have := below g hg
    exact .inr (by omega)

/-- For a checked image there is a state after loading with an aligned
    stack and an arena of any size above it, so `Starts` is not empty. The
    stack pointer is above 2^46, as on Linux, and the segments are below
    the stack region. -/
theorem Image.Table.bootable {u : Image} {H : Raw.Marks} {T V} (h : u.Table T V H) (ok : Loadable u.exe)
    {bias depth sp A N : Nat} (still : word u.exe 16 2 = 2 → bias = 0) (low : bias ≤ 2^45)
    (below : ∀ g ∈ segments u.exe, bias + g.addr + g.size ≤ sp - depth) (room : 2^46 + depth ≤ sp)
    (above : sp + 8 ≤ A) (size : 16 ≤ N) (high : A + N < 2^64) (s : State) :
    ∃ s', Booted u bias depth s' ∧ Arena u.parts bias depth A N s' ∧ (s'.regs rsp).toNat = sp := by
  have rigid : u.rigid = true → bias = 0 := fun hf => by
    unfold Image.rigid at hf
    exact still (of_decide_eq_true (Bool.and_eq_true_iff.mp hf).1)
  obtain ⟨_,_,ar,_,_⟩ := h.lists.arranged h.toLinked rigid low room above size high (ra := 0) (by decide) s
  obtain ⟨s',b,hsp,hA⟩ := Booted.arena ok still below (by omega) above (by omega) s
  exact ⟨s',b,⟨ar.positive,size,high,hA,by rw [hsp]; exact .inr above,ar.code,ar.data⟩,hsp⟩

theorem checkImageRaw_bootable {H name p exe} (hc : checkImageRaw H name p exe = true)
    {bias depth sp A N : Nat} (still : word exe 16 2 = 2 → bias = 0) (low : bias ≤ 2^45)
    (below : ∀ g ∈ segments exe, bias + g.addr + g.size ≤ sp - depth) (room : 2^46 + depth ≤ sp)
    (above : sp + 8 ≤ A) (size : 16 ≤ N) (high : A + N < 2^64) (s : State) :
    ∃ s', Booted ⟨name,p,exe⟩ bias depth s' ∧ Arena (Image.parts ⟨name,p,exe⟩) bias depth A N s' ∧
      (s'.regs rsp).toNat = sp := by
  obtain ⟨_,ok,_,T,V,h,_⟩ := checkImageRaw_sound hc
  exact h.bootable ok still low below room above size high s

/-- Also for `checkImageRawWith` and `checkImageWrites`. -/
theorem checkImageServed_bootable {F H name p exe fuel k} (hc : checkImageServed F H name p exe fuel = some k)
    {bias depth sp A N : Nat} (still : word exe 16 2 = 2 → bias = 0) (low : bias ≤ 2^45)
    (below : ∀ g ∈ segments exe, bias + g.addr + g.size ≤ sp - depth) (room : 2^46 + depth ≤ sp)
    (above : sp + 8 ≤ A) (size : 16 ≤ N) (high : A + N < 2^64) (s : State) :
    ∃ s', Booted ⟨name,p,exe⟩ bias depth s' ∧ Arena (Image.parts ⟨name,p,exe⟩) bias depth A N s' ∧
      (s'.regs rsp).toNat = sp := by
  obtain ⟨_,ok,_,T,V,h,_⟩ := checkImageServed_sound hc
  exact h.bootable ok still low below room above size high s

/-! ## The arena in terms of the file

`Arena` asks that the arena is apart from the code and the variables of
`Image.parts`. For a checked image these are inside the segments, so any
free region apart from the segments and from the stack region will do. -/

theorem Image.Table.text_within {u : Image} {H : Raw.Marks} {T V} (h : u.Table T V H) {f : Calls.Fn} (hf : f ∈ T)
    {x : Nat × Bytes} (hx : x ∈ f.texts) : ∃ g ∈ segments u.exe, g.Contains x.1 x.2.length := by
  obtain ⟨sym,g,d⟩ := h.described f hf
  rcases List.mem_cons.mp hx with rfl | hx
  · have hin := List.find?_some d.at_.found
    refine ⟨g,List.mem_of_find?_eq_some d.at_.found,?_⟩
    dsimp only
    rw [d.bytes, bytes_length, d.addr]
    exact of_decide_eq_true hin
  · rw [d.pool] at hx
    obtain ⟨g,hg,n,hin,hb,_⟩ := Image.pool_loaded hx
    refine ⟨g,hg,?_⟩
    rw [hb, bytes_length]
    exact hin

theorem Image.Table.data_within {u : Image} {H : Raw.Marks} {T V} (h : u.Table T V H) {bias : Nat}
    (rigid : u.rigid = true → bias = 0) {v : Calls.Var} (hv : v ∈ V) :
    ∃ g ∈ segments u.exe, g.Contains v.addr v.size := by
  obtain ⟨sym,g,d⟩ := h.named v hv
  have hin := List.find?_some d.at_.found
  have hb := d.bytes bias rigid
  have len : v.size = sym.size := by
    have := congrArg List.length hb
    rwa [v.load_length, relocated_length, bytes_length] at this
  refine ⟨g,List.mem_of_find?_eq_some d.at_.found,?_⟩
  rw [d.addr, len]
  exact of_decide_eq_true hin

/-- For a checked image every region with a first word as an arena has it,
    apart from the segments of the file and from the stack region, is an
    arena. -/
theorem Image.Table.arena {u : Image} {H : Raw.Marks} {T V} (h : u.Table T V H) {bias depth A N : Nat} {s : State}
    (still : word u.exe 16 2 = 2 → bias = 0) (positive : 0 < A) (room : 16 ≤ N) (high : A + N < 2^64)
    (start : read s.mem A 8 = A + 16)
    (stack : A + N ≤ (s.regs rsp).toNat - depth ∨ (s.regs rsp).toNat + 8 ≤ A)
    (apart : ∀ g ∈ segments u.exe, Separate A N (bias + g.addr) g.size) : Arena u.parts bias depth A N s := by
  have rigid : u.rigid = true → bias = 0 := fun hf => by
    unfold Image.rigid at hf
    exact still (of_decide_eq_true (Bool.and_eq_true_iff.mp hf).1)
  refine ⟨positive,room,high,start,stack,?_,?_⟩
  · intro x a xs h1 h2 hx
    obtain ⟨f,hf,hx⟩ := (h.lists.code a xs).mp hx
    obtain ⟨g,hg,hin⟩ := h.text_within hf hx
    have := hin.1
    have := hin.2
    dsimp only at *
    rcases apart g hg with q | q
    · exact .inl (by omega)
    · exact .inr (by omega)
  · rintro x h1 h2 ⟨a,xs,hx,h3,h4⟩
    obtain ⟨v,hv,rfl,rfl⟩ := (h.lists.data bias rigid a xs).mp hx
    obtain ⟨g,hg,hin⟩ := h.data_within rigid hv
    rw [v.load_length] at h4
    have := hin.1
    have := hin.2
    rcases apart g hg with q | q <;> omega

theorem checkImageRaw_arena {H name p exe} (hc : checkImageRaw H name p exe = true) {bias depth A N : Nat} {s : State}
    (still : word exe 16 2 = 2 → bias = 0) (positive : 0 < A) (room : 16 ≤ N) (high : A + N < 2^64)
    (start : read s.mem A 8 = A + 16)
    (stack : A + N ≤ (s.regs rsp).toNat - depth ∨ (s.regs rsp).toNat + 8 ≤ A)
    (apart : ∀ g ∈ segments exe, Separate A N (bias + g.addr) g.size) :
    Arena (Image.parts ⟨name,p,exe⟩) bias depth A N s := by
  obtain ⟨_,_,_,T,V,h,_⟩ := checkImageRaw_sound hc
  exact h.arena still positive room high start stack apart

/-- Also for `checkImageRawWith` and `checkImageWrites`. -/
theorem checkImageServed_arena {F H name p exe fuel k} (hc : checkImageServed F H name p exe fuel = some k)
    {bias depth A N : Nat} {s : State}
    (still : word exe 16 2 = 2 → bias = 0) (positive : 0 < A) (room : 16 ≤ N) (high : A + N < 2^64)
    (start : read s.mem A 8 = A + 16)
    (stack : A + N ≤ (s.regs rsp).toNat - depth ∨ (s.regs rsp).toNat + 8 ≤ A)
    (apart : ∀ g ∈ segments exe, Separate A N (bias + g.addr) g.size) :
    Arena (Image.parts ⟨name,p,exe⟩) bias depth A N s := by
  obtain ⟨_,_,_,T,V,h,_⟩ := checkImageServed_sound hc
  exact h.arena still positive room high start stack apart

/-! ## One statement

Everything above in one: what is assumed of the start is said about the
file, the first state and a free region, in elementary terms. -/

/-- From every state that a loader leaves (`Booted`) with RSP = 8 modulo 16,
    and for every region of at least 16 bytes that is apart from the
    segments of the file and from the stack region and has `A + 16` in its
    first word, there are external functions with this meaning which let
    the bytes run to the return address of main's caller with these events
    and this result, or up to a call of `malloc` for which the region is
    too small. -/
def Launches (F : Service) (u : Image) (depth : Nat) (pcs : List Nat) (tr : Trace) (n : Int32) : Prop :=
  ∀ bias s, Booted u bias depth s → (s.regs rsp).toNat % 16 = 8 →
    ∀ A N, 0 < A → 16 ≤ N → A + N < 2^64 → read s.mem A 8 = A + 16 →
      (A + N ≤ (s.regs rsp).toNat - depth ∨ (s.regs rsp).toNat + 8 ≤ A) →
      (∀ g ∈ segments u.exe, Separate A N (bias + g.addr) g.size) →
      ∀ flags : Nat → Flags, ∃ call, Obeys F u.parts (arena A N) bias depth s call ∧ ((∃ t,
        Exec (u.parts.Gate bias) (Popped s) (fun i => ⟨flags i,call⟩) s (loaded bias pcs) tr t ∧
          Returned (fun a => u.parts.Owned bias a ∨ A ≤ a ∧ a < A + N) n depth s t) ∨
        Starved u.parts bias (Popped s) (fun i => ⟨flags i,call⟩) s (loaded bias pcs) tr)

theorem Starts.launches {F : Service} {u : Image} {H : Raw.Marks} {T V} {depth pcs tr n}
    (st : Starts F u depth pcs tr n) (h : u.Table T V H) : Launches F u depth pcs tr n :=
  fun bias s b aligned A N positive room high start stack apart =>
    st bias s b aligned A N (h.arena b.still positive room high start stack apart)

/-- **A statically accepted image, from the loaded file to the return of
    main.** Programs with `printf`, `malloc` and `free`; nothing is run by
    the checker. -/
theorem checkImageRaw_launches {H name p exe} {tr : Trace} {n : Int32} {depth : Nat}
    (hc : checkImageRaw H name p exe = true) (hi : shareable (Image.imports ⟨name,p,exe⟩) = true)
    (hb : ProgramBehaves (Raw.semantics (Open.meaning Console.library) H p) (.Terminates tr n))
    (hd : External.Enough (Open.meaning Console.library) p depth H) :
    ∃ pcs, Launches (Open.meaning Console.library) ⟨name,p,exe⟩ depth pcs tr n := by
  obtain ⟨pcs,st⟩ := checkImageRaw_starts hc hi hb hd
  obtain ⟨_,_,_,T,V,h,_⟩ := checkImageRaw_sound hc
  exact ⟨pcs,st.launches h⟩

/-- The same with guarded lines, after one run of the Asm by the checker. -/
theorem checkImageRawWith_launches {H name p exe fuel} {tr : Trace} {n : Int32} {depth : Nat}
    (hc : checkImageRawWith (Open.meaning Console.library) H name p exe fuel = some depth)
    (hi : shareable (Image.imports ⟨name,p,exe⟩) = true)
    (hb : ProgramBehaves (Raw.semantics (Open.meaning Console.library) H p) (.Terminates tr n)) :
    ∃ pcs, Launches (Open.meaning Console.library) ⟨name,p,exe⟩ depth pcs tr n := by
  obtain ⟨pcs,st⟩ := checkImageRawWith_starts hc hi hb
  obtain ⟨_,_,_,T,V,h,_⟩ := checkImageServed_sound hc
  exact ⟨pcs,st.launches h⟩

/-- Programs whose library functions also write memory. -/
theorem checkImageWrites_launches {H name p exe fuel} {tr : Trace} {n : Int32} {depth : Nat}
    (hc : checkImageWrites Strings.console H name p exe fuel = some depth)
    (hi : composable (Image.imports ⟨name,p,exe⟩) = true)
    (hb : ProgramBehaves (Strict.semantics (Open.change Strings.console) H p) (.Terminates tr n)) :
    ∃ pcs, Launches (.writes Strings.console) ⟨name,p,exe⟩ depth pcs tr n := by
  obtain ⟨pcs,st⟩ := checkImageWrites_starts hc hi hb
  obtain ⟨_,_,_,T,V,h,_⟩ := checkImageServed_sound hc
  exact ⟨pcs,st.launches h⟩

end LCC.Binary.Calls
