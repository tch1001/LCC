/- Validate the object and the linked image of a program with calls against
   its expanded Asm. `check` is static: one certificate per instruction
   and no execution, hence no fuel and no bound on recursion. `checkRun`
   also accepts lines which need a condition on the run, as accesses
   through pointers to local variables do, and evaluates that condition.
   Acceptance turns every terminating behavior of the expanded Asm into a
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

/-- The certified table of all internal functions and variables. -/
def table (u : Input) : Option (List Fn × List Var) :=
  match tabulate u (proposals u.program) (definedIds u.program), allocateAll u (variableIds u.program) with
  | some T, some V => if certified u.program T.val V.val then some (T.val,V.val) else none
  | _, _ => none

def check (name : Ident → String) (p : Asm.program) (obj exe : ByteArray) : Bool :=
  validate name p obj exe &&
    match table ⟨name,p,obj,exe⟩ with
    | some t => closed t.1
    | none => false

/-- One execution of the expanded Asm within the given number of steps shows
    the conditions of guarded lines. The result is its stack depth. -/
def checkRun (name : Ident → String) (p : Asm.program) (obj exe : ByteArray) (fuel : Nat) : Option Nat :=
  if validate name p obj exe then
    (table ⟨name,p,obj,exe⟩).bind fun t => survey (guarded t.1 t.2 (Genv.globalenv p)) p fuel
  else none

theorem table_sound {u : Input} {T V} (h : table u = some (T,V)) : Table u T V := by
  unfold table at h
  split at h <;> try contradiction
  next T' V' _ _ =>
  split at h <;> try contradiction
  next hc =>
  cases h
  refine ⟨certified_sound hc (fun f hf => ?_) (fun v hv => (V'.property.2 v hv).1) (fun f hf x hx => ?_),
    T'.property.1,T'.property.2,V'.property.1,fun v hv => (V'.property.2 v hv).2⟩
  · obtain ⟨_,fn,d⟩ := T'.property.2 f hf
    exact ⟨fn,d.symbol,d.code,d.lines⟩
  · obtain ⟨_,fn,d⟩ := T'.property.2 f hf
    rw [d.closed] at hx
    exact nomatch hx

/-- File contents, all function bodies and all certificates. -/
theorem check_sound {name p obj exe} (h : check name p obj exe = true) :
    Valid name p obj exe ∧ ∃ T V, table ⟨name,p,obj,exe⟩ = some (T,V) ∧ Table ⟨name,p,obj,exe⟩ T V ∧
      closed T = true := by
  obtain ⟨hv,ht⟩ := Bool.and_eq_true_iff.mp h
  split at ht <;> try contradiction
  next t hs => exact ⟨validate_sound hv,t.1,t.2,hs,table_sound hs,ht⟩

theorem checkRun_sound {name p obj exe fuel depth} (h : checkRun name p obj exe fuel = some depth) :
    Valid name p obj exe ∧ ∃ T V, table ⟨name,p,obj,exe⟩ = some (T,V) ∧ Table ⟨name,p,obj,exe⟩ T V ∧
      Enough p depth ∧ Safe p T V := by
  unfold checkRun at h
  split at h <;> try contradiction
  next hv =>
  obtain ⟨t,hs,h⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨validate_sound hv,t.1,t.2,hs,table_sound hs,survey_safe h⟩

/-! ## The entry contract -/

/-- Symbols present in both files, and their bytes in the linked image,
    which holds no address. -/
def _root_.LCC.Binary.Input.parts (u : Input) : Parts where
  main a := ∃ l, Located u u.program.prog_main l ∧ l.exe.addr = a
  code a xs := ∃ id l, Located u id l ∧ l.exe.addr = a ∧ l.exe.bytes u.exe = xs
  data _ a xs := ∃ id l, DataAt u id l ∧ l.exe.addr = a ∧ l.exe.bytes u.exe = xs
  fixed := False

theorem Table.lookup {u T V} (h : Table u T V) {id l} (hl : Located u id l) :
    ∃ f ∈ T, f.id = id ∧ f.addr = l.exe.addr ∧ f.body = l.exe.bytes u.exe := by
  have hm : id ∈ T.map Fn.id := by rw [h.complete]; exact hl.1
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hm
  obtain ⟨l',fn,d⟩ := h.described f hf
  obtain rfl := d.located.unique hl
  exact ⟨f,hf,rfl,d.addr,d.bytes⟩

theorem Table.lists {u T V} (h : Table u T V) : u.parts.Lists u.program T V := by
  refine ⟨?_,?_,?_,?_,?_⟩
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
      exact ⟨f,hf,by rw [← ha, ← hb]; exact f.main_text⟩
    · rintro ⟨f,hf,hx⟩
      obtain ⟨l,fn,d⟩ := h.described f hf
      rw [Fn.texts, d.empty] at hx
      cases List.mem_singleton.mp hx
      exact ⟨_,l,d.located,d.addr.symm,d.bytes.symm⟩
  · intro bias _ a xs
    have load : ∀ {v : Var} {l}, v.Names u l → v.load bias = l.exe.bytes u.exe := by
      intro v l d
      rw [Var.load, d.bytes, plain_load]
    constructor
    · rintro ⟨id,l,hl,rfl,rfl⟩
      have hm : id ∈ V.map Var.id := by rw [h.whole]; exact hl.1
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
      obtain ⟨l',d⟩ := h.named v hv
      obtain rfl := d.located.unique hl
      exact ⟨v,hv,d.addr,load d⟩
    · rintro ⟨v,hv,rfl,rfl⟩
      obtain ⟨l,d⟩ := h.named v hv
      exact ⟨_,l,d.located,d.addr.symm,(load d).symm⟩
  · intro f hf hx
    obtain ⟨_,_,d⟩ := h.described f hf
    rw [d.free] at hx
    exact nomatch hx
  · refine fun a name sg => ⟨fun h => h.elim,?_⟩
    rintro ⟨f,hf,x,hx,_⟩
    obtain ⟨_,_,d⟩ := h.described f hf
    rw [d.closed] at hx
    exact nomatch hx

/-! ## Composition with the expanded semantics -/

/-- Statement for integration. -/
theorem check_terminates {name p obj exe} {n : Int32} {depth : Nat}
    (hc : check name p obj exe = true)
    (hb : ProgramBehaves (semantics p) (.Terminates E0 n)) (hd : Enough p depth) :
    ∃ pcs, Completes (Input.parts ⟨name,p,obj,exe⟩) depth pcs n := by
  obtain ⟨_,T,V,_,h,hs⟩ := check_sound hc
  exact h.lists.terminates h.toLinked hb hd (.closed hs)

/-- The same with guarded lines. The depth comes from the evaluation. -/
theorem checkRun_terminates {name p obj exe fuel} {n : Int32} {depth : Nat}
    (hc : checkRun name p obj exe fuel = some depth)
    (hb : ProgramBehaves (semantics p) (.Terminates E0 n)) :
    ∃ pcs, Completes (Input.parts ⟨name,p,obj,exe⟩) depth pcs n := by
  obtain ⟨_,T,V,_,h,hd,hs⟩ := checkRun_sound hc
  exact h.lists.terminates h.toLinked hb hd hs

end LCC.Binary.Calls
