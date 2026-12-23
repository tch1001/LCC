/- Validate a linked image alone. The object is not needed: positions come
   from decoding the image, and a certificate accepts them or not. Symbols
   may be local, and variables may be zero-initialized, read-only or
   uninitialized common ones, as their contents are those which the program
   headers give to the loaded segment, not those of a section. -/
import LCC.X86.Binary.Calls.Infer
import LCC.X86.Binary.Calls.Witness

namespace LCC.Binary.Calls

open Asm AsmexpandProof Elf

/-! ## Loaded segments -/

structure Segment where
  kind : Nat
  flags : Nat
  off : Nat
  addr : Nat
  filed : Nat
  size : Nat
  deriving DecidableEq, Repr

/-- Program header number i. -/
def segment (b : ByteArray) (i : Nat) : Segment :=
  let p := word b 32 8 + 56*i
  ⟨word b p 4,word b (p+4) 4,word b (p+8) 8,word b (p+16) 8,word b (p+32) 8,word b (p+40) 8⟩

def segments (b : ByteArray) : List Segment :=
  ((List.range (phnum b)).map (segment b)).filter (·.kind = 1)

/-- PT_LOAD segments are inside the file and apart from each other. -/
def Loadable (b : ByteArray) : Prop :=
  (∀ g ∈ segments b, g.off + g.filed ≤ b.size ∧ g.filed ≤ g.size ∧ g.addr + g.size ≤ 2^64 ∧
    g.off % 4096 = g.addr % 4096) ∧
  (segments b).Pairwise fun g h => Separate g.addr g.size h.addr h.size

instance (b : ByteArray) : Decidable (Loadable b) := by unfold Loadable; infer_instance

def Segment.Contains (g : Segment) (a n : Nat) : Prop := g.addr ≤ a ∧ a + n ≤ g.addr + g.size

instance (g : Segment) (a n : Nat) : Decidable (g.Contains a n) := by unfold Segment.Contains; infer_instance

/-- Initial memory of a segment: the bytes of the file, then zeros. -/
def Segment.byte (g : Segment) (b : ByteArray) (a : Nat) : Nat :=
  if a < g.addr + g.filed then Binary.byte b (g.off + (a - g.addr)) else 0

def Segment.bytes (g : Segment) (b : ByteArray) (a n : Nat) : Bytes :=
  (List.range n).map fun i => g.byte b (a+i)

/-! ## Symbols -/

structure Image where
  name : Ident → String
  program : Asm.program
  exe : ByteArray

/-- A symbol of the given type inside an allocated section, local or global
    as in the program. -/
abbrev Object (b : ByteArray) (type : Nat) (isPublic : Bool) (s : Symbol) : Prop :=
  let c := sh b s.sec
  0 < s.index ∧ s.info = (if isPublic then 16 else 0) + type ∧ s.visibility = 0 ∧
  0 < s.sec ∧ s.sec < shnum b ∧ c.flags / 2 % 2 = 1 ∧ 0 < s.size ∧
  c.addr ≤ s.addr ∧ s.addr + s.size ≤ c.addr + c.size

/-- The only symbol of this name, and the segment which holds all of it. -/
structure Image.At (u : Image) (type : Nat) (id : Ident) (s : Symbol) (g : Segment) : Prop where
  record : Record u.exe (Object u.exe type (decide (id ∈ u.program.prog_public))) (u.name id) s
  found : (segments u.exe).find? (fun g => decide (g.Contains s.addr s.size)) = some g

theorem Image.At.unique {u : Image} {type id s g s' g'} (h : u.At type id s g) (h' : u.At type id s' g') :
    s = s' ∧ g = g' := by
  obtain rfl := h.record.unique h'.record
  exact ⟨rfl,Option.some.inj (h.found.symm.trans h'.found)⟩

def Image.at (u : Image) (type : Nat) (id : Ident) : Option {x : Symbol × Segment // u.At type id x.1 x.2} :=
  match hs : lookupWith u.exe (Object u.exe type (decide (id ∈ u.program.prog_public))) (u.name id) with
  | none => none
  | some s =>
    match hg : (segments u.exe).find? fun g => decide (g.Contains s.addr s.size) with
    | none => none
    | some g => some ⟨(s,g),lookupWith_sound hs,hg⟩

/-- Functions are in executable segments and written variables in writable
    ones, and code is not zero-filled. -/
def Executable (g : Segment) (s : Symbol) : Prop := g.flags = 5 ∧ s.addr + s.size ≤ g.addr + g.filed

instance (g : Segment) (s : Symbol) : Decidable (Executable g s) := by unfold Executable; infer_instance

/-- The parts of the program as symbols of the image. -/
def Image.parts (u : Image) : Parts where
  main a := ∃ s g, u.At 2 u.program.prog_main s g ∧ s.addr = a
  code a xs := ∃ id s g, id ∈ definedIds u.program ∧ u.At 2 id s g ∧ s.addr = a ∧ g.bytes u.exe s.addr s.size = xs
  data a xs := ∃ id s g, id ∈ variableIds u.program ∧ u.At 1 id s g ∧ s.addr = a ∧
    g.bytes u.exe s.addr s.size = xs

/-! ## The table -/

structure Image.Fn (u : Image) (f : Calls.Fn) (s : Symbol) (g : Segment) : Prop where
  at_ : u.At 2 f.id s g
  executable : Executable g s
  addr : f.addr = s.addr
  bytes : f.body = g.bytes u.exe s.addr s.size
  function : ∃ fn, Genv.find_symbol (Genv.globalenv u.program) f.id = some f.block ∧
    Genv.find_funct_ptr (Genv.globalenv u.program) f.block = some (.Internal fn) ∧ fn.fn_code = f.code

structure Image.Var (u : Image) (v : Calls.Var) (s : Symbol) (g : Segment) : Prop where
  at_ : u.At 1 v.id s g
  /-- A variable which the program may write is in a writable segment. -/
  writable : ∀ x, Genv.find_var_info (Genv.globalenv u.program) v.block = some x →
    x.gvar_readonly = false → g.flags = 6
  addr : v.addr = s.addr
  bytes : v.bytes = g.bytes u.exe s.addr s.size

/-- Positions by decoding, one line after the other. -/
def decodeLines (f : Calls.Fn) : Nat → Asm.code → List (Option Abs) → List Line
  | pc, i :: code, facts =>
    let (emits,next) := match lower i with
      | some ops => (f.follows ops pc).getD ([pc],pc)
      | none => ([pc],pc + ((f.fetch pc).map Instruction.size).getD 0)
    ⟨i,facts.headD none,pc,emits,needs (facts.headD none) i⟩ :: decodeLines f next code facts.tail
  | _, [], _ => []

def Image.describe (u : Image) (ps : List Proposal) (id : Ident) :
    Option {f : Calls.Fn // f.id = id ∧ ∃ s g, u.Fn f s g} :=
  match hs : Genv.find_symbol (Genv.globalenv u.program) id with
  | none => none
  | some b =>
    match hf : Genv.find_funct_ptr (Genv.globalenv u.program) b, u.at 2 id,
        ps.find? fun p => decide (p.id = id) with
    | some (.Internal fn), some ⟨(s,g),hl⟩, some p =>
      let bytes := g.bytes u.exe s.addr s.size
      let ls := decodeLines ⟨id,b,s.addr,bytes,0,[],false,[]⟩ 0 fn.fn_code p.facts
      if h : Executable g s ∧ fn.fn_code = ls.map Line.instr then
        some ⟨⟨id,b,s.addr,bytes,argumentBytes fn.fn_code p.facts,p.given,p.result,ls⟩,rfl,s,g,
          hl,h.1,rfl,rfl,fn,hs,hf,h.2⟩
      else none
    | _, _, _ => none

def Image.allocate (u : Image) (id : Ident) :
    Option {v : Calls.Var // v.id = id ∧ v.Holds u.program ∧ ∃ s g, u.Var v s g} :=
  match hs : Genv.find_symbol (Genv.globalenv u.program) id with
  | none => none
  | some b =>
    match hg : Genv.find_var_info (Genv.globalenv u.program) b, u.at 1 id with
    | some x, some ⟨(s,g),hl⟩ =>
      if h : (x.gvar_volatile = false ∧ contents x.gvar_init = some (g.bytes u.exe s.addr s.size)) ∧
          (x.gvar_readonly = false → g.flags = 6) then
        some ⟨⟨id,b,s.addr,g.bytes u.exe s.addr s.size⟩,rfl,⟨hs,x,hg,h.1⟩,s,g,hl,
          fun y hy hr => by
            have : some x = some y := hg.symm.trans hy
            cases this
            exact h.2 hr,rfl,rfl⟩
      else none
    | _, _ => none

/-- Collect one entry for each identifier. -/
def collect {α : Type} {key : α → Ident} {P : α → Prop} (get : (id : Ident) → Option {x : α // key x = id ∧ P x}) :
    (ids : List Ident) → Option {xs : List α // xs.map key = ids ∧ ∀ x ∈ xs, P x}
  | [] => some ⟨[],rfl,by simp⟩
  | id :: ids =>
    match get id, collect get ids with
    | some x, some xs => some ⟨x.val :: xs.val, by rw [List.map_cons, x.property.1, xs.property.1], by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact x.property.2
        · exact xs.property.2 y hy⟩
    | _, _ => none

/-- A certified table of all functions and variables, located in the image. -/
structure Image.Table (u : Image) (T : List Calls.Fn) (V : List Calls.Var) : Prop extends
    Linked u.program T V where
  complete : T.map Fn.id = definedIds u.program
  described : ∀ f ∈ T, ∃ s g, u.Fn f s g
  whole : V.map Var.id = variableIds u.program
  named : ∀ v ∈ V, ∃ s g, u.Var v s g

def Image.table (u : Image) : Option (List Calls.Fn × List Calls.Var) :=
  match collect (key := Fn.id) (u.describe (proposals (codes u.program))) (definedIds u.program),
      collect (key := Var.id) u.allocate (variableIds u.program) with
  | some T, some V => if certified u.program T.val V.val then some (T.val,V.val) else none
  | _, _ => none

theorem Image.table_sound {u : Image} {T V} (h : u.table = some (T,V)) : u.Table T V := by
  unfold Image.table at h
  split at h <;> try contradiction
  next T' V' _ _ =>
  split at h <;> try contradiction
  next hc =>
  cases h
  refine ⟨certified_sound hc (fun f hf => ?_) fun v hv => (V'.property.2 v hv).1,T'.property.1,T'.property.2,
    V'.property.1,fun v hv => (V'.property.2 v hv).2⟩
  obtain ⟨_,_,d⟩ := T'.property.2 f hf
  exact d.function

def checkImage (name : Ident → String) (p : Asm.program) (exe : ByteArray) : Bool :=
  decide (Header exe true) && decide (Loadable exe) && decide (Shape name p) &&
    match Image.table ⟨name,p,exe⟩ with
    | some t => closed t.1
    | none => false

/-- One execution of the expanded Asm within the given number of steps shows
    the conditions of guarded lines. The result is its stack depth. -/
def checkImageRun (name : Ident → String) (p : Asm.program) (exe : ByteArray) (fuel : Nat) : Option Nat :=
  if Header exe true ∧ Loadable exe ∧ Shape name p then
    (Image.table ⟨name,p,exe⟩).bind fun t => survey (guarded t.1 t.2 (Genv.globalenv p)) p fuel
  else none

theorem checkImage_sound {name p exe} (h : checkImage name p exe = true) :
    Header exe true ∧ Loadable exe ∧ Shape name p ∧
      ∃ T V, Image.table ⟨name,p,exe⟩ = some (T,V) ∧ Image.Table ⟨name,p,exe⟩ T V ∧ closed T = true := by
  simp only [checkImage, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,ht⟩ := h
  split at ht <;> try contradiction
  next t hs => exact ⟨h1,h2,h3,t.1,t.2,hs,Image.table_sound hs,ht⟩

theorem checkImageRun_sound {name p exe fuel depth} (h : checkImageRun name p exe fuel = some depth) :
    Header exe true ∧ Loadable exe ∧ Shape name p ∧ ∃ T V, Image.table ⟨name,p,exe⟩ = some (T,V) ∧
      Image.Table ⟨name,p,exe⟩ T V ∧ Enough p depth ∧ Safe p T V := by
  unfold checkImageRun at h
  split at h <;> try contradiction
  next hv =>
  obtain ⟨t,hs,h⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨hv.1,hv.2.1,hv.2.2,t.1,t.2,hs,Image.table_sound hs,survey_safe h⟩

theorem Image.Table.lists {u : Image} {T V} (h : u.Table T V) : u.parts.Lists u.program T V := by
  constructor
  · intro a
    constructor
    · rintro ⟨s,g,hs,rfl⟩
      obtain ⟨f,hf,hid,_⟩ := h.main
      obtain ⟨s',g',d⟩ := h.described f hf
      have := d.at_
      rw [hid] at this
      obtain ⟨rfl,rfl⟩ := this.unique hs
      exact ⟨f,hf,hid,d.addr⟩
    · rintro ⟨f,hf,hid,rfl⟩
      obtain ⟨s,g,d⟩ := h.described f hf
      exact ⟨s,g,hid ▸ d.at_,d.addr.symm⟩
  · intro a xs
    constructor
    · rintro ⟨id,s,g,hid,hs,rfl,rfl⟩
      rw [← h.complete] at hid
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hid
      obtain ⟨s',g',d⟩ := h.described f hf
      obtain ⟨rfl,rfl⟩ := d.at_.unique hs
      exact ⟨f,hf,d.addr,d.bytes⟩
    · rintro ⟨f,hf,rfl,rfl⟩
      obtain ⟨s,g,d⟩ := h.described f hf
      exact ⟨f.id,s,g,h.complete ▸ List.mem_map_of_mem hf,d.at_,d.addr.symm,d.bytes.symm⟩
  · intro a xs
    constructor
    · rintro ⟨id,s,g,hid,hs,rfl,rfl⟩
      rw [← h.whole] at hid
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hid
      obtain ⟨s',g',d⟩ := h.named v hv
      obtain ⟨rfl,rfl⟩ := d.at_.unique hs
      exact ⟨v,hv,d.addr,d.bytes⟩
    · rintro ⟨v,hv,rfl,rfl⟩
      obtain ⟨s,g,d⟩ := h.named v hv
      exact ⟨v.id,s,g,h.whole ▸ List.mem_map_of_mem hv,d.at_,d.addr.symm,d.bytes.symm⟩

/-- Statement for integration, from the linked image alone. -/
theorem checkImage_terminates {name p exe} {n : Int32} {depth : Nat}
    (hc : checkImage name p exe = true)
    (hb : ProgramBehaves (semantics p) (.Terminates E0 n)) (hd : Enough p depth) :
    ∃ pcs, Completes (Image.parts ⟨name,p,exe⟩) depth pcs n := by
  obtain ⟨_,_,_,T,V,_,h,hs⟩ := checkImage_sound hc
  exact h.lists.terminates h.toLinked hb hd (.closed hs)

/-- The same with guarded lines. The depth comes from the evaluation. -/
theorem checkImageRun_terminates {name p exe fuel} {n : Int32} {depth : Nat}
    (hc : checkImageRun name p exe fuel = some depth)
    (hb : ProgramBehaves (semantics p) (.Terminates E0 n)) :
    ∃ pcs, Completes (Image.parts ⟨name,p,exe⟩) depth pcs n := by
  obtain ⟨_,_,_,T,V,_,h,hd,hs⟩ := checkImageRun_sound hc
  exact h.lists.terminates h.toLinked hb hd hs

theorem checkImage_inhabited {name p exe} (hc : checkImage name p exe = true) {bias depth sp ra : Nat}
    (low : bias ≤ 2^45) (room : 2^46 + depth ≤ sp) (high : sp + 8 < 2^64) (hra : ra < 2^64) (s : State) :
    ∃ s', Caller (Image.parts ⟨name,p,exe⟩) bias depth s' ∧ Framed sp ra s s' := by
  obtain ⟨_,_,_,T,V,_,h,_⟩ := checkImage_sound hc
  exact h.lists.inhabited h.toLinked low room high hra s

theorem checkImageRun_inhabited {name p exe fuel k} (hc : checkImageRun name p exe fuel = some k)
    {bias depth sp ra : Nat} (low : bias ≤ 2^45) (room : 2^46 + depth ≤ sp) (high : sp + 8 < 2^64)
    (hra : ra < 2^64) (s : State) :
    ∃ s', Caller (Image.parts ⟨name,p,exe⟩) bias depth s' ∧ Framed sp ra s s' := by
  obtain ⟨_,_,_,T,V,_,h,_⟩ := checkImageRun_sound hc
  exact h.lists.inhabited h.toLinked low room high hra s

end LCC.Binary.Calls
