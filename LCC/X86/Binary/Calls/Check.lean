/- Validate the object and the linked image of a program with calls against
   its expanded Asm. The check is static: one certificate per instruction
   and no execution, hence no fuel and no bound on recursion. Acceptance
   turns every terminating behavior of the expanded Asm semantics into a
   run of the bytes, with a trace fixed before the caller is known. -/
import LCC.X86.Binary.Calls.Finish
import LCC.X86.Binary.Calls.Table
import LCC.X86.Binary.Validate
import LCC.X86.Binary.Call

namespace LCC.Binary.Calls

open Asm AsmexpandProof Elf

/-! ## The checker -/

/-- A certified table of all functions and variables, located in the files. -/
structure Table (u : Input) (T : List Fn) (V : List Var) : Prop extends Linked u.program T V where
  complete : T.map Fn.id = definedIds u.program
  described : ∀ f ∈ T, ∃ s fn, Describes u f s fn
  whole : V.map Var.id = variableIds u.program
  named : ∀ v ∈ V, ∃ s, v.Names u s

/-- The code of all internal functions. -/
def codes (p : Asm.program) : List (Ident × Asm.code) :=
  p.prog_defs.filterMap fun d => match d.2 with
    | .Gfun (.Internal fn) => some (d.1,fn.fn_code)
    | _ => none

/-- The certified table of all internal functions and variables. -/
def table (u : Input) : Option (List Fn × List Var) :=
  match tabulate u (proposals (codes u.program)) (definedIds u.program), allocateAll u (variableIds u.program) with
  | some T, some V => if certified u.program T.val V.val then some (T.val,V.val) else none
  | _, _ => none

def check (name : Ident → String) (p : Asm.program) (obj exe : ByteArray) : Bool :=
  validate name p obj exe && (table ⟨name,p,obj,exe⟩).isSome

theorem table_sound {u : Input} {T V} (h : table u = some (T,V)) : Table u T V := by
  unfold table at h
  split at h <;> try contradiction
  next T' V' _ _ =>
  split at h <;> try contradiction
  next hc =>
  cases h
  refine ⟨certified_sound hc (fun f hf => ?_) fun v hv => (V'.property.2 v hv).1,T'.property.1,T'.property.2,
    V'.property.1,fun v hv => (V'.property.2 v hv).2⟩
  obtain ⟨_,fn,d⟩ := T'.property.2 f hf
  exact ⟨fn,d.symbol,d.code,d.lines⟩

/-- File contents, all function bodies and all certificates. -/
theorem check_sound {name p obj exe} (h : check name p obj exe = true) :
    Valid name p obj exe ∧ ∃ T V, table ⟨name,p,obj,exe⟩ = some (T,V) ∧ Table ⟨name,p,obj,exe⟩ T V := by
  obtain ⟨hv,ht⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨⟨T,V⟩,ht⟩ := Option.isSome_iff_exists.mp ht
  exact ⟨validate_sound hv,T,V,ht,table_sound ht⟩

/-! ## The entry contract -/

/-- What the machine provides at the first instruction of main. All other
    registers, all flags and all other memory are arbitrary. `depth` bytes
    below the return slot are ordinary writable stack. -/
structure Caller (u : Input) (bias depth : Nat) (s : State) : Prop where
  /-- RIP is the loaded address of main. -/
  rip : ∀ l, Located u u.program.prog_main l → s.rip = BitVec.ofNat 64 (bias + l.exe.addr)
  /-- Every function has the bytes of the linked image. -/
  code : ∀ id l, Located u id l → Machine.Loaded u.exe l.exe bias s.mem
  range : ∀ id l, Located u id l → bias + l.exe.addr + l.exe.size ≤ 2^64
  /-- Every variable has its initial contents from the linked image. -/
  data : ∀ id l, DataAt u id l → Machine.Loaded u.exe l.exe bias s.mem
  extent : ∀ id l, DataAt u id l → bias + l.exe.addr + l.exe.size ≤ 2^64
  /-- The stack region neither wraps nor meets the code or the data, and the
      return address is not in a variable. -/
  room : depth ≤ (s.regs rsp).toNat
  high : (s.regs rsp).toNat + 8 < 2^64
  apart : ∀ id l, Located u id l →
    Apart ((s.regs rsp).toNat - depth) depth (bias + l.exe.addr) l.exe.size
  clear : ∀ id l, DataAt u id l →
    Apart ((s.regs rsp).toNat - depth) (depth + 8) (bias + l.exe.addr) l.exe.size

/-- Addresses of the program's variables. -/
def Owned (u : Input) (bias a : Nat) : Prop :=
  ∃ id l, DataAt u id l ∧ bias + l.exe.addr ≤ a ∧ a < bias + l.exe.addr + l.exe.size

theorem Table.entry {u T V} (h : Table u T V) {bias depth s} (caller : Caller u bias depth s) :
    Entry u.program T V bias depth s := by
  constructor
  · intro f hf hid
    obtain ⟨l,fn,d⟩ := h.described f hf
    rw [caller.rip l (hid ▸ d.located), d.addr]
  · intro f hf
    obtain ⟨l,fn,d⟩ := h.described f hf
    rw [d.addr, d.bytes]
    exact (caller.code _ l d.located).holds
  · intro v hv
    obtain ⟨l,d⟩ := h.named v hv
    rw [d.addr, d.bytes]
    exact (caller.data _ l d.located).holds
  · intro f hf
    obtain ⟨l,fn,d⟩ := h.described f hf
    have := caller.range _ l d.located
    rw [d.addr, d.bytes, Symbol.bytes, slice_length]
    exact this
  · intro v hv
    obtain ⟨l,d⟩ := h.named v hv
    have := caller.extent _ l d.located
    rw [d.addr, d.bytes, Symbol.bytes, slice_length]
    exact this
  · exact caller.room
  · exact caller.high
  · intro f hf
    obtain ⟨l,fn,d⟩ := h.described f hf
    rw [d.addr, d.bytes, Symbol.bytes, slice_length]
    exact caller.apart _ l d.located
  · intro v hv
    obtain ⟨l,d⟩ := h.named v hv
    rw [d.addr, d.bytes, Symbol.bytes, slice_length]
    exact caller.clear _ l d.located

theorem Table.owned {u T V} (h : Table u T V) {bias a} (ha : Variable V bias a) : Owned u bias a := by
  obtain ⟨v,hv,ha⟩ := ha
  obtain ⟨l,d⟩ := h.named v hv
  rw [d.addr, d.bytes, Symbol.bytes, slice_length] at ha
  exact ⟨_,l,d.located,ha⟩

theorem Returned.mono {data data' : Nat → Prop} {n depth s t} (h : Returned data n depth s t)
    (hd : ∀ a, data a → data' a) : Returned data' n depth s t :=
  ⟨h.value,h.rip,h.sp,h.kept,fun a ha hn => h.memory a ha fun h => hn (hd a h)⟩

/-! ## The outcome -/

/-- For every caller and every choice of undefined flags the bytes run to
    the caller's return address along the same link-time addresses. -/
def Completes (u : Input) (depth : Nat) (pcs : List Nat) (n : Int32) : Prop :=
  ∀ bias s, Caller u bias depth s → ∀ choices, ∃ t,
    Run (Popped s) choices s (loaded bias pcs) t ∧ Returned (Owned u bias) n depth s t

/-- A complete Asm path fixes the outcome of every caller. -/
theorem Table.completes {u : Input} {T V} (h : Table u T V) {depth : Nat} {st sts sf n}
    (hs : start u.program = some st) (path : Path (Genv.globalenv u.program) st sts sf)
    (exit : exitResult sf = some n) (hd : Enough u.program depth) :
    Completes u depth (trace T sts) n := by
  intro bias s caller choices
  obtain ⟨t,ht,hr⟩ := h.toLinked.completes hs path exit hd (h.entry caller) choices
  exact ⟨t,ht,hr.mono fun _ => h.owned⟩

/-- No other trace, final state or result is possible. -/
theorem Completes.unique {u depth pcs n} (h : Completes u depth pcs n) {bias s}
    (caller : Caller u bias depth s) {choices ws t} (hr : Run (Popped s) choices s ws t) :
    ws = loaded bias pcs ∧ Returned (Owned u bias) n depth s t := by
  obtain ⟨t',ht,hret⟩ := h bias s caller choices
  obtain ⟨rfl,rfl⟩ := hr.unique ht
  exact ⟨rfl,hret⟩

/-- A run with a given trace and value of EAX exists exactly for the
    certified trace and result. -/
theorem Completes.iff_run {u depth pcs n} (h : Completes u depth pcs n) {bias s}
    (caller : Caller u bias depth s) (choices : Nat → Flags) {ws : List Word} {v : Int32} :
    (∃ t, Run (Popped s) choices s ws t ∧ low (t.regs 0) = v) ↔ ws = loaded bias pcs ∧ v = n := by
  constructor
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨rfl,hr⟩ := h.unique caller ht
    exact ⟨rfl,hr.value⟩
  · rintro ⟨rfl,rfl⟩
    obtain ⟨t,ht,hr⟩ := h bias s caller choices
    exact ⟨t,ht,hr.value⟩

/-! ## Composition with the expanded semantics -/

/-- Statement for integration. The behavior of the expanded program may be
    established in any way, for instance by the compiler's correctness. -/
theorem check_terminates {name p obj exe} {n : Int32} {depth : Nat}
    (hc : check name p obj exe = true)
    (hb : ProgramBehaves (semantics p) (.Terminates E0 n)) (hd : Enough p depth) :
    ∃ pcs, Completes ⟨name,p,obj,exe⟩ depth pcs n := by
  obtain ⟨_,T,V,_,h⟩ := check_sound hc
  obtain ⟨st,sts,sf,hs,hp,hx⟩ := terminates_path hb
  exact ⟨_,h.completes hs hp hx hd⟩

end LCC.Binary.Calls
