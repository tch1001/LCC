/- Validate the object and the linked image of a program with calls against
   its expanded Asm. The check is static: one certificate per instruction
   and no execution, hence no fuel and no bound on recursion. Acceptance
   turns every terminating behavior of the expanded Asm semantics into a
   run of the bytes, with a trace fixed before the caller is known. -/
import LCC.X86.Binary.Calls.Caller
import LCC.X86.Binary.Calls.Table
import LCC.X86.Binary.Validate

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

/-- Symbols present in both files, and their bytes in the linked image. -/
def _root_.LCC.Binary.Input.parts (u : Input) : Parts where
  main a := ∃ l, Located u u.program.prog_main l ∧ l.exe.addr = a
  code a xs := ∃ id l, Located u id l ∧ l.exe.addr = a ∧ l.exe.bytes u.exe = xs
  data a xs := ∃ id l, DataAt u id l ∧ l.exe.addr = a ∧ l.exe.bytes u.exe = xs

theorem Table.lookup {u T V} (h : Table u T V) {id l} (hl : Located u id l) :
    ∃ f ∈ T, f.id = id ∧ f.addr = l.exe.addr ∧ f.body = l.exe.bytes u.exe := by
  have hm : id ∈ T.map Fn.id := by rw [h.complete]; exact hl.1
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hm
  obtain ⟨l',fn,d⟩ := h.described f hf
  obtain rfl := d.located.unique hl
  exact ⟨f,hf,rfl,d.addr,d.bytes⟩

theorem Table.lists {u T V} (h : Table u T V) : u.parts.Lists u.program T V := by
  constructor
  · intro a
    constructor
    · rintro ⟨l,hl,rfl⟩
      obtain ⟨f,hf,hid,ha,_⟩ := h.lookup hl
      exact ⟨f,hf,hid,ha⟩
    · rintro ⟨f,hf,hid,rfl⟩
      obtain ⟨l,fn,d⟩ := h.described f hf
      exact ⟨l,hid ▸ d.located,d.addr.symm⟩
  · intro a xs
    constructor
    · rintro ⟨id,l,hl,rfl,rfl⟩
      obtain ⟨f,hf,_,ha,hb⟩ := h.lookup hl
      exact ⟨f,hf,ha,hb⟩
    · rintro ⟨f,hf,rfl,rfl⟩
      obtain ⟨l,fn,d⟩ := h.described f hf
      exact ⟨_,l,d.located,d.addr.symm,d.bytes.symm⟩
  · intro a xs
    constructor
    · rintro ⟨id,l,hl,rfl,rfl⟩
      have hm : id ∈ V.map Var.id := by rw [h.whole]; exact hl.1
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
      obtain ⟨l',d⟩ := h.named v hv
      obtain rfl := d.located.unique hl
      exact ⟨v,hv,d.addr,d.bytes⟩
    · rintro ⟨v,hv,rfl,rfl⟩
      obtain ⟨l,d⟩ := h.named v hv
      exact ⟨_,l,d.located,d.addr.symm,d.bytes.symm⟩

/-! ## Composition with the expanded semantics -/

/-- Statement for integration. -/
theorem check_terminates {name p obj exe} {n : Int32} {depth : Nat}
    (hc : check name p obj exe = true)
    (hb : ProgramBehaves (semantics p) (.Terminates E0 n)) (hd : Enough p depth) :
    ∃ pcs, Completes (Input.parts ⟨name,p,obj,exe⟩) depth pcs n := by
  obtain ⟨_,T,V,_,h⟩ := check_sound hc
  exact h.lists.terminates h.toLinked hb hd

end LCC.Binary.Calls
