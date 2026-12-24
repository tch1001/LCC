/- The contract with a machine caller. It mentions only link-time addresses
   and bytes, which each validator reads off its files, and no certificate.
   A complete execution of the expanded Asm fixes the trace, the result and
   the final memory for every caller. -/
import LCC.X86.Binary.Calls.Finish

namespace LCC.Binary.Calls

open Asm AsmexpandProof

/-- Link-time addresses and initial bytes of the parts of a program. -/
structure Parts where
  main : Nat → Prop
  /-- Every function, and every constant which the code reads and which is in
      no variable. -/
  code : Nat → Bytes → Prop
  /-- Every variable, with its initial value for the given load bias. An
      initializer may contain addresses. -/
  data : Nat → Nat → Bytes → Prop
  /-- The program may only be loaded at its link-time addresses. -/
  fixed : Prop
  /-- Where calls to external functions go, by name and signature. -/
  gate : Nat → String → Signature → Prop := fun _ _ _ => False

/-- What the machine provides at the first instruction of main. All other
    registers, all flags and all other memory are arbitrary. `depth` bytes
    below the return slot are ordinary writable stack. -/
structure Caller (L : Parts) (bias depth : Nat) (s : State) : Prop where
  /-- RIP is the loaded address of main. -/
  rip : ∀ a, L.main a → s.rip = BitVec.ofNat 64 (bias + a)
  /-- Every function is loaded, and every variable has its initial value. -/
  code : ∀ a xs, L.code a xs → Machine.Holds s.mem (bias + a) xs
  data : ∀ a xs, L.data bias a xs → Machine.Holds s.mem (bias + a) xs
  still : L.fixed → bias = 0
  range : ∀ a xs, L.code a xs → bias + a + xs.length ≤ 2^64
  extent : ∀ a xs, L.data bias a xs → bias + a + xs.length < 2^64
  /-- The stack region neither wraps nor meets the code or the data, and the
      return address is not in a variable. -/
  room : depth < (s.regs rsp).toNat
  high : (s.regs rsp).toNat + 8 < 2^64
  apart : ∀ a xs, L.code a xs → Separate ((s.regs rsp).toNat - depth) depth (bias + a) xs.length
  clear : ∀ a xs, L.data bias a xs → Separate ((s.regs rsp).toNat - depth) (depth + 8) (bias + a) xs.length

/-- Addresses of the variables. -/
def Parts.Owned (L : Parts) (bias x : Nat) : Prop :=
  ∃ a xs, L.data bias a xs ∧ bias + a ≤ x ∧ x < bias + a + xs.length

/-- For every caller and every choice of undefined flags the bytes run to
    the caller's return address along the same link-time addresses. -/
def Completes (L : Parts) (depth : Nat) (pcs : List Nat) (n : Int32) : Prop :=
  ∀ bias s, Caller L bias depth s → ∀ choices, ∃ t,
    Run (Popped s) choices s (loaded bias pcs) t ∧ Returned (L.Owned bias) n depth s t

/-- No other trace, final state or result is possible. -/
theorem Completes.unique {L depth pcs n} (h : Completes L depth pcs n) {bias s}
    (caller : Caller L bias depth s) {choices ws t} (hr : Run (Popped s) choices s ws t) :
    ws = loaded bias pcs ∧ Returned (L.Owned bias) n depth s t := by
  obtain ⟨t',ht,hret⟩ := h bias s caller choices
  obtain ⟨rfl,rfl⟩ := hr.unique ht
  exact ⟨rfl,hret⟩

/-- A run with a given trace and value of EAX exists exactly for the
    certified trace and result. -/
theorem Completes.iff_run {L depth pcs n} (h : Completes L depth pcs n) {bias s}
    (caller : Caller L bias depth s) (choices : Nat → Flags) {ws : List Word} {v : Int32} :
    (∃ t, Run (Popped s) choices s ws t ∧ low (t.regs 0) = v) ↔ ws = loaded bias pcs ∧ v = n := by
  constructor
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨rfl,hr⟩ := h.unique caller ht
    exact ⟨rfl,hr.value⟩
  · rintro ⟨rfl,rfl⟩
    obtain ⟨t,ht,hr⟩ := h bias s caller choices
    exact ⟨t,ht,hr.value⟩

/-- The table lists exactly the parts of the program. -/
structure Parts.Lists (L : Parts) (p : Asm.program) (T : List Fn) (V : List Var) : Prop where
  main : ∀ a, L.main a ↔ ∃ f ∈ T, f.id = p.prog_main ∧ f.addr = a
  code : ∀ a xs, L.code a xs ↔ ∃ f ∈ T, (a,xs) ∈ f.texts
  data : ∀ bias, (L.fixed → bias = 0) → ∀ a xs, L.data bias a xs ↔ ∃ v ∈ V, v.addr = a ∧ v.load bias = xs
  fixed : ∀ f ∈ T, f.fixed = true → L.fixed
  gate : ∀ a name sg, L.gate a name sg ↔ ∃ f ∈ T, ∃ x ∈ f.imports, x.helper = none ∧ x.addr = a ∧ x.name = name ∧ x.sig = sg

theorem Parts.Lists.caller {L : Parts} {p T V} (h : L.Lists p T V) {bias depth s} :
    Caller L bias depth s ↔ (L.fixed → bias = 0) ∧ Entry p T V bias depth s := by
  constructor
  · intro c
    have data := h.data bias c.still
    refine ⟨c.still,fun f hf hid => c.rip _ ((h.main _).mpr ⟨f,hf,hid,rfl⟩),
      fun f hf x hx => c.code _ _ ((h.code _ _).mpr ⟨f,hf,hx⟩),
      fun v hv => c.data _ _ ((data _ _).mpr ⟨v,hv,rfl,rfl⟩),fun f hf hx => c.still (h.fixed f hf hx),
      fun f hf x hx => c.range _ _ ((h.code _ _).mpr ⟨f,hf,hx⟩),fun v hv => ?_,c.room,c.high,
      fun f hf x hx => c.apart _ _ ((h.code _ _).mpr ⟨f,hf,hx⟩),fun v hv => ?_⟩
    · have := c.extent _ _ ((data _ _).mpr ⟨v,hv,rfl,rfl⟩)
      rwa [v.load_length] at this
    · have := c.clear _ _ ((data _ _).mpr ⟨v,hv,rfl,rfl⟩)
      rwa [v.load_length] at this
  · rintro ⟨still,e⟩
    have data := h.data bias still
    refine ⟨fun a ha => ?_,fun a xs ha => ?_,fun a xs ha => ?_,still,fun a xs ha => ?_,fun a xs ha => ?_,
      e.room,e.high,fun a xs ha => ?_,fun a xs ha => ?_⟩
    · obtain ⟨f,hf,hid,rfl⟩ := (h.main a).mp ha
      exact e.rip f hf hid
    · obtain ⟨f,hf,hx⟩ := (h.code _ _).mp ha
      exact e.code f hf _ hx
    · obtain ⟨v,hv,rfl,rfl⟩ := (data _ _).mp ha
      exact e.data v hv
    · obtain ⟨f,hf,hx⟩ := (h.code _ _).mp ha
      exact e.range f hf _ hx
    · obtain ⟨v,hv,rfl,rfl⟩ := (data _ _).mp ha
      rw [v.load_length]
      exact e.extent v hv
    · obtain ⟨f,hf,hx⟩ := (h.code _ _).mp ha
      exact e.apart f hf _ hx
    · obtain ⟨v,hv,rfl,rfl⟩ := (data _ _).mp ha
      rw [v.load_length]
      exact e.clear v hv

theorem Parts.Lists.owned {L : Parts} {p T V} (h : L.Lists p T V) {bias : Nat} (still : L.fixed → bias = 0) :
    Variable V bias = L.Owned bias := by
  funext x
  refine propext ⟨?_,?_⟩
  · rintro ⟨v,hv,hx⟩
    rw [← v.load_length bias] at hx
    exact ⟨_,_,(h.data bias still _ _).mpr ⟨v,hv,rfl,rfl⟩,hx⟩
  · rintro ⟨a,xs,ha,hx⟩
    obtain ⟨v,hv,rfl,rfl⟩ := (h.data bias still _ _).mp ha
    rw [v.load_length] at hx
    exact ⟨v,hv,hx⟩

/-- A complete Asm path fixes the outcome of every caller. -/
theorem Parts.Lists.completes {L : Parts} {p : Asm.program} {T V} (hL : L.Lists p T V)
    (h : Linked p T V) {depth : Nat} {st sts sf n} (hs : start p = some st)
    (path : Path (Genv.globalenv p) st sts sf) (exit : exitResult sf = some n) (hd : Enough p depth)
    (safe : Safe p T V) : Completes L depth (trace T sts) n := by
  intro bias s caller choices
  rw [← hL.owned caller.still]
  exact h.completes hs path exit hd safe (hL.caller.mp caller).2 choices

/-- The behavior of the expanded program may be established in any way, for
    instance by the compiler's correctness. -/
theorem Parts.Lists.terminates {L : Parts} {p : Asm.program} {T V} (hL : L.Lists p T V)
    (h : Linked p T V) {n : Int32} {depth : Nat}
    (hb : ProgramBehaves (semantics p) (.Terminates E0 n)) (hd : Enough p depth)
    (safe : Safe p T V) : ∃ pcs, Completes L depth pcs n := by
  obtain ⟨st,sts,sf,hs,hp,hx⟩ := terminates_path hb
  exact ⟨_,hL.completes h hs hp hx hd safe⟩

end LCC.Binary.Calls
