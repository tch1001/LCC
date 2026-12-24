/- Validate a linked image alone. The object is not needed: positions come
   from decoding the image, and a certificate accepts them or not. Symbols
   may be local, and variables may be zero-initialized, read-only or
   uninitialized common ones, as their contents are those which the program
   headers give to the loaded segment, not those of a section. The dynamic
   linker may write addresses into them, as described by the relocations of
   the image. -/
import LCC.X86.Binary.Calls.Segments
import LCC.X86.Binary.Calls.Witness

namespace LCC.Binary.Calls

open Asm AsmexpandProof Elf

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

/-- Whether instructions or initializers contain addresses in absolute form:
    then an executable of type ET_EXEC is right at one place only. -/
def absolute (p : Asm.program) : Bool :=
  !(exported p).isEmpty || (codes p).any fun c => c.2.any fun
    | .Pmov_rs .. => true
    | _ => false

def Image.rigid (u : Image) : Bool := decide (word u.exe 16 2 = 2) && absolute u.program

/-- An external function which the program declares and the image imports. -/
structure Image.Import (u : Image) (x : Calls.Import) : Prop where
  symbol : Genv.find_symbol (Genv.globalenv u.program) x.id = some x.block
  function : Genv.find_funct_ptr (Genv.globalenv u.program) x.block = some (.External (.EF_external x.name x.sig))
  name : u.name x.id = x.name
  door : door u.exe x.name = some x.addr

def Image.import (u : Image) (id : Ident) : Option Calls.Import :=
  match Genv.find_symbol (Genv.globalenv u.program) id with
  | none => none
  | some b =>
    match Genv.find_funct_ptr (Genv.globalenv u.program) b with
    | some (.External (.EF_external name sg)) =>
      if u.name id = name then (door u.exe name).map fun a => ⟨id,b,a,name,sg⟩ else none
    | _ => none

def Image.imports (u : Image) : List Calls.Import := (u.program.prog_defs.map Prod.fst).filterMap u.import

theorem Image.mem_imports {u : Image} {x : Calls.Import} : x ∈ u.imports ↔ u.Import x := by
  constructor
  · intro h
    obtain ⟨id,_,h⟩ := List.mem_filterMap.mp h
    unfold Image.import at h
    split at h <;> try contradiction
    next b hb =>
    split at h <;> try contradiction
    next name sg hf =>
    split at h <;> try contradiction
    next hn =>
    obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨hb,hf,hn,ha⟩
  · intro h
    refine List.mem_filterMap.mpr ⟨x.id,?_,?_⟩
    · exact Genv.find_symbol_inversion u.program h.symbol
    · unfold Image.import
      rw [h.symbol]
      dsimp only
      rw [h.function]
      dsimp only
      rw [if_pos h.name, h.door]
      rfl

/-- Whether an instruction loads a word of the table at the address in `t`. -/
def tabular (t : Reg) : Option Instruction → Bool
  | some ⟨_,.widen _ ⟨some b,some (_,4),0⟩⟩ => decide (b = t)
  | _ => false

/-- Operands of vector instructions at a fixed distance from RIP, 64-bit
    immediates and jump tables: link-time addresses and sizes, for the
    function with these bytes, by decoding one instruction after the other.
    The lengths of the jump tables are given in the order of the code. -/
def operands (a : Nat) (bytes : Bytes) : Nat → Nat → List Nat → List (Nat × Nat)
  | 0, _, _ => []
  | fuel+1, pc, tables =>
    let fetch := Calls.Fn.fetch ⟨.xH,.xH,a,bytes,0,[],{},[],false,[],[],[]⟩
    match fetch pc with
    | none => []
    | some i =>
      let at_ (disp : Int) := ((a : Int) + ((pc + i.size : Nat) : Int) + disp).toNat
      let table := match i.op with
        | .rip (.lea t) _ => tabular t (fetch (pc + i.size))
        | _ => false
      (match i.op with
        | .rip (.loadV n _) disp => [(at_ disp,n.bytes)]
        | .rip (.mask _ _) disp => [(at_ disp,16)]
        | .rip (.lea _) disp => if table then [(at_ disp,4 * tables.headD 0)] else []
        | .constant _ _ disp => [(at_ disp,8)]
        | _ => []) ++ operands a bytes fuel (pc + i.size) (if table then tables.tail else tables)

/-- Lengths of the jump tables of a function. -/
def tables (p : Asm.program) (id : Ident) : List Nat :=
  match (Genv.find_symbol (Genv.globalenv p) id).bind (Genv.find_funct_ptr (Genv.globalenv p)) with
  | some (.Internal fn) => fn.fn_code.filterMap fun
    | .Pjmptbl _ t => some t.length
    | _ => none
  | _ => []

/-- Constants of the code: floating-point numbers, masks, 64-bit integers and
    jump tables. The
    compiler places them outside of all variables. They are in a segment
    which is not writable, and no relocation applies to them. The masks have
    to be aligned, as their instructions require. -/
def Image.pool (u : Image) : List (Nat × Bytes) :=
  let vs := (variableIds u.program).filterMap fun id => (u.at 1 id).map fun x => (x.val.1.addr,x.val.1.size)
  let xs := (definedIds u.program).flatMap fun id => match u.at 2 id with
    | some x => operands x.val.1.addr (x.val.2.bytes u.exe x.val.1.addr x.val.1.size) x.val.1.size 0 (tables u.program id)
    | none => []
  let rs := relocations u.exe
  let gs := segments u.exe
  xs.eraseDups.filterMap fun x =>
    if vs.all (fun v => decide (Separate x.1 x.2 v.1 v.2)) && rs.all fun r => decide (Separate x.1 x.2 r.addr 8) then
      (gs.find? fun g => decide (g.Contains x.1 x.2 ∧ g.flags / 2 % 2 = 0 ∧ (x.2 = 16 → x.1 % 16 = 0))).map fun g => (x.1,g.bytes u.exe x.1 x.2)
    else none

/-- The parts of the program as symbols of the image, with the constants of
    the code. The dynamic linker has relocated the variables. -/
def Image.parts (u : Image) : Parts where
  main a := ∃ s g, u.At 2 u.program.prog_main s g ∧ s.addr = a
  code a xs := (∃ id s g, id ∈ definedIds u.program ∧ u.At 2 id s g ∧ s.addr = a ∧ g.bytes u.exe s.addr s.size = xs) ∨
    (a,xs) ∈ u.pool
  data bias a xs := ∃ id s g, id ∈ variableIds u.program ∧ u.At 1 id s g ∧ s.addr = a ∧
    relocated (relative u.exe) bias s.addr (g.bytes u.exe s.addr s.size) = xs
  fixed := u.rigid = true
  gate a name sg := ∃ x, u.Import x ∧ x.addr = a ∧ x.name = name ∧ x.sig = sg

/-! ## The table -/

structure Image.Fn (u : Image) (f : Calls.Fn) (s : Symbol) (g : Segment) : Prop where
  at_ : u.At 2 f.id s g
  executable : Executable g s
  addr : f.addr = s.addr
  bytes : f.body = g.bytes u.exe s.addr s.size
  function : ∃ fn, Genv.find_symbol (Genv.globalenv u.program) f.id = some f.block ∧
    Genv.find_funct_ptr (Genv.globalenv u.program) f.block = some (.Internal fn) ∧ fn.fn_code = f.code
  fixed : f.fixed = u.rigid
  /-- No relocation applies to code. -/
  untouched : ∀ r ∈ relocations u.exe, Separate s.addr s.size r.addr 8
  imports : f.imports = u.imports
  pool : f.pool = u.pool

structure Image.Var (u : Image) (v : Calls.Var) (s : Symbol) (g : Segment) : Prop where
  at_ : u.At 1 v.id s g
  /-- A variable which the program may write is in a writable segment. -/
  writable : ∀ x, Genv.find_var_info (Genv.globalenv u.program) v.block = some x →
    x.gvar_readonly = false → g.flags = 6
  addr : v.addr = s.addr
  bytes : ∀ bias, (u.rigid = true → bias = 0) →
    v.load bias = relocated (relative u.exe) bias s.addr (g.bytes u.exe s.addr s.size)
  /-- No relocation to an external symbol applies to a variable. -/
  internal : ∀ r ∈ relocations u.exe, r.kind ≠ 8 → Separate s.addr s.size r.addr 8

/-- Positions by decoding, one line after the other. -/
def decodeLines (f : Calls.Fn) : Nat → Asm.code → List (Option Abs) → List Line
  | pc, i :: code, facts =>
    let after (pc : Nat) := pc + ((f.fetch pc).map Instruction.size).getD 0
    let (emits,next) := match lower i, i with
      | some ops, _ => (f.follows ops pc).getD ([pc],pc)
      | none, .Pjmptbl .. =>
        let p1 := after pc
        let p2 := after p1
        let p3 := after p2
        ([pc,p1,p2,p3],after p3)
      | none, _ => ([pc],after pc)
    ⟨i,facts.headD none,pc,emits,needs (facts.headD none) i⟩ :: decodeLines f next code facts.tail
  | _, [], _ => []

def Image.describe (u : Image) (ps : List Proposal) (xs : {xs // xs = u.imports}) (cs : {cs // cs = u.pool}) (id : Ident) :
    Option {f : Calls.Fn // f.id = id ∧ ∃ s g, u.Fn f s g} :=
  match hs : Genv.find_symbol (Genv.globalenv u.program) id with
  | none => none
  | some b =>
    match hf : Genv.find_funct_ptr (Genv.globalenv u.program) b, u.at 2 id,
        ps.find? fun p => decide (p.id = id) with
    | some (.Internal fn), some ⟨(s,g),hl⟩, some p =>
      let bytes := g.bytes u.exe s.addr s.size
      let ls := decodeLines ⟨id,b,s.addr,bytes,0,[],{},[],false,[],cs.val,[]⟩ 0 fn.fn_code p.facts
      if h : (Executable g s ∧ fn.fn_code = ls.map Line.instr) ∧
          ∀ r ∈ relocations u.exe, Separate s.addr s.size r.addr 8 then
        some ⟨⟨id,b,s.addr,bytes,argumentBytes fn.fn_code p.facts,p.given,p.result,ls,u.rigid,xs.val,cs.val,p.brief⟩,rfl,s,g,
          hl,h.1.1,rfl,rfl,⟨fn,hs,hf,h.1.2⟩,rfl,h.2,xs.property,cs.property⟩
      else none
    | _, _, _ => none

/-- The link-time address of a symbol of either kind. -/
def Image.look (u : Image) (id : Ident) : Option Nat :=
  match u.at 1 id with
  | some x => some x.val.1.addr
  | none => (u.at 2 id).map fun x => x.val.1.addr

/-- The pieces of an initializer, if the image has their bytes. -/
def Image.pieces (u : Image) (init : List InitData) (a : Nat) (ys : Bytes) :
    Option {ps : List Piece // ∀ bias, (u.rigid = true → bias = 0) →
      ps.flatMap (Piece.load bias) = relocated (relative u.exe) bias a ys} :=
  match contents u.look init with
  | none => none
  | some ps =>
    if h : agrees (relative u.exe) a ps ys = true then some ⟨ps,fun bias _ => (agrees_sound h bias).symm⟩
    else if h : u.rigid = true ∧ ps.flatMap (Piece.load 0) = relocated (relative u.exe) 0 a ys then
      some ⟨ps,fun bias hb => by rw [hb h.1]; exact h.2⟩
    else none

/-- Constants which share bytes with others, by the symbol table. The linker
    keeps one copy of equal strings and of equal ends of strings. -/
def Image.merged (u : Image) : List Ident :=
  let xs := u.program.prog_defs.filterMap fun d => match d.2 with
    | .Gvar v => if v.gvar_readonly then (u.at 1 d.1).map fun x => (d.1,x.val.1.addr,x.val.1.size) else none
    | _ => none
  (xs.filter fun x => xs.any fun y => decide (y.1 ≠ x.1 ∧ ¬ Separate x.2.1 x.2.2 y.2.1 y.2.2)).map Prod.fst

def Image.allocate (u : Image) (merged : List Ident) (id : Ident) :
    Option {v : Calls.Var // v.id = id ∧ v.Holds u.program ∧ ∃ s g, u.Var v s g} :=
  match hs : Genv.find_symbol (Genv.globalenv u.program) id with
  | none => none
  | some b =>
    match hg : Genv.find_var_info (Genv.globalenv u.program) b, u.at 1 id with
    | some x, some ⟨(s,g),hl⟩ =>
      match u.pieces x.gvar_init s.addr (g.bytes u.exe s.addr s.size) with
      | none => none
      | some ⟨ps,hp⟩ =>
        if h : (x.gvar_volatile = false ∧ (x.gvar_readonly = false → g.flags = 6)) ∧
            ∀ r ∈ relocations u.exe, r.kind ≠ 8 → Separate s.addr s.size r.addr 8 then
          some ⟨⟨id,b,s.addr,x.gvar_init,ps,decide (id ∈ merged)⟩,rfl,⟨hs,x,hg,h.1.1,rfl⟩,s,g,hl,
            fun y hy hr => by
              have : some x = some y := hg.symm.trans hy
              cases this
              exact h.1.2 hr,rfl,hp,h.2⟩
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
  match collect (key := Fn.id) (u.describe (proposals u.program) ⟨u.imports,rfl⟩ ⟨u.pool,rfl⟩) (definedIds u.program),
      collect (key := Var.id) (u.allocate u.merged) (variableIds u.program) with
  | some T, some V => if certified u.program T.val V.val then some (T.val,V.val) else none
  | _, _ => none

theorem Image.table_sound {u : Image} {T V} (h : u.table = some (T,V)) : u.Table T V := by
  unfold Image.table at h
  split at h <;> try contradiction
  next T' V' _ _ =>
  split at h <;> try contradiction
  next hc =>
  cases h
  refine ⟨certified_sound hc (fun f hf => ?_) (fun v hv => (V'.property.2 v hv).1) (fun f hf x hx => ?_),
    T'.property.1,T'.property.2,V'.property.1,fun v hv => (V'.property.2 v hv).2⟩
  · obtain ⟨_,_,d⟩ := T'.property.2 f hf
    exact d.function
  · obtain ⟨_,_,d⟩ := T'.property.2 f hf
    rw [d.imports] at hx
    have hx := Image.mem_imports.mp hx
    exact ⟨hx.symbol,hx.function⟩

/-- Conditions on the program and its names. Several external functions may
    have the same name and different signatures, as calls of a variadic
    function do. -/
abbrev Image.Shape (name : Ident → String) (p : Asm.program) : Prop :=
  p.prog_main ∈ definedIds p ∧ name p.prog_main = "main" ∧ p.prog_main ∈ p.prog_public ∧
    (prog_defs_names p).Nodup ∧ ((definedIds p ++ variableIds p).map name).Nodup

def checkImage (name : Ident → String) (p : Asm.program) (exe : ByteArray) : Bool :=
  decide (Header exe true) && decide (Loadable exe) && decide (Image.Shape name p) &&
    match Image.table ⟨name,p,exe⟩ with
    | some t => closed t.1
    | none => false

/-- One execution of the expanded Asm within the given number of steps shows
    the conditions of guarded lines. The result is its stack depth. -/
def checkImageRun (name : Ident → String) (p : Asm.program) (exe : ByteArray) (fuel : Nat) : Option Nat :=
  if Header exe true ∧ Loadable exe ∧ Image.Shape name p then
    (Image.table ⟨name,p,exe⟩).bind fun t => survey (guarded t.1 t.2 (Genv.globalenv p)) p fuel
  else none

theorem checkImage_sound {name p exe} (h : checkImage name p exe = true) :
    Header exe true ∧ Loadable exe ∧ Image.Shape name p ∧
      ∃ T V, Image.table ⟨name,p,exe⟩ = some (T,V) ∧ Image.Table ⟨name,p,exe⟩ T V ∧ closed T = true := by
  simp only [checkImage, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,ht⟩ := h
  split at ht <;> try contradiction
  next t hs => exact ⟨h1,h2,h3,t.1,t.2,hs,Image.table_sound hs,ht⟩

theorem checkImageRun_sound {name p exe fuel depth} (h : checkImageRun name p exe fuel = some depth) :
    Header exe true ∧ Loadable exe ∧ Image.Shape name p ∧ ∃ T V, Image.table ⟨name,p,exe⟩ = some (T,V) ∧
      Image.Table ⟨name,p,exe⟩ T V ∧ Enough p depth ∧ Safe p T V := by
  unfold checkImageRun at h
  split at h <;> try contradiction
  next hv =>
  obtain ⟨t,hs,h⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨hv.1,hv.2.1,hv.2.2,t.1,t.2,hs,Image.table_sound hs,survey_safe h⟩

theorem Image.Table.lists {u : Image} {T V} (h : u.Table T V) : u.parts.Lists u.program T V := by
  refine ⟨?_,?_,?_,?_,?_⟩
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
    · rintro (⟨id,s,g,hid,hs,rfl,rfl⟩ | hx)
      · rw [← h.complete] at hid
        obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hid
        obtain ⟨s',g',d⟩ := h.described f hf
        obtain ⟨rfl,rfl⟩ := d.at_.unique hs
        exact ⟨f,hf,by rw [← d.bytes, ← d.addr]; exact f.main_text⟩
      · obtain ⟨f,hf,_⟩ := h.main
        obtain ⟨_,_,d⟩ := h.described f hf
        exact ⟨f,hf,.tail _ (d.pool ▸ hx)⟩
    · rintro ⟨f,hf,hx⟩
      obtain ⟨s,g,d⟩ := h.described f hf
      rcases List.mem_cons.mp hx with hx | hx
      · cases hx
        exact .inl ⟨f.id,s,g,h.complete ▸ List.mem_map_of_mem hf,d.at_,d.addr.symm,d.bytes.symm⟩
      · exact .inr (d.pool ▸ hx)
  · intro bias still a xs
    constructor
    · rintro ⟨id,s,g,hid,hs,rfl,rfl⟩
      rw [← h.whole] at hid
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hid
      obtain ⟨s',g',d⟩ := h.named v hv
      obtain ⟨rfl,rfl⟩ := d.at_.unique hs
      exact ⟨v,hv,d.addr,d.bytes bias still⟩
    · rintro ⟨v,hv,rfl,rfl⟩
      obtain ⟨s,g,d⟩ := h.named v hv
      exact ⟨v.id,s,g,h.whole ▸ List.mem_map_of_mem hv,d.at_,d.addr.symm,(d.bytes bias still).symm⟩
  · intro f hf hx
    obtain ⟨_,_,d⟩ := h.described f hf
    exact d.fixed.symm.trans hx
  · intro a name sg
    constructor
    · rintro ⟨x,hx,rfl,rfl,rfl⟩
      obtain ⟨f,hf,_⟩ := h.main
      obtain ⟨_,_,d⟩ := h.described f hf
      exact ⟨f,hf,x,d.imports ▸ Image.mem_imports.mpr hx,rfl,rfl,rfl⟩
    · rintro ⟨f,hf,x,hx,rfl,rfl,rfl⟩
      obtain ⟨_,_,d⟩ := h.described f hf
      exact ⟨x,Image.mem_imports.mp (d.imports ▸ hx),rfl,rfl,rfl⟩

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

/-- Callers exist, for every load bias unless the image is of type ET_EXEC and
    contains absolute addresses. -/
theorem checkImage_inhabited {name p exe} (hc : checkImage name p exe = true) {bias depth sp ra : Nat}
    (still : (Image.parts ⟨name,p,exe⟩).fixed → bias = 0) (low : bias ≤ 2^45) (room : 2^46 + depth ≤ sp) (high : sp + 8 < 2^64) (hra : ra < 2^64) (s : State) :
    ∃ s', Caller (Image.parts ⟨name,p,exe⟩) bias depth s' ∧ Framed sp ra s s' := by
  obtain ⟨_,_,_,T,V,_,h,_⟩ := checkImage_sound hc
  exact h.lists.inhabited h.toLinked still low room high hra s

theorem checkImageRun_inhabited {name p exe fuel k} (hc : checkImageRun name p exe fuel = some k)
    {bias depth sp ra : Nat} (still : (Image.parts ⟨name,p,exe⟩).fixed → bias = 0)
    (low : bias ≤ 2^45) (room : 2^46 + depth ≤ sp) (high : sp + 8 < 2^64) (hra : ra < 2^64) (s : State) :
    ∃ s', Caller (Image.parts ⟨name,p,exe⟩) bias depth s' ∧ Framed sp ra s s' := by
  obtain ⟨_,_,_,T,V,_,h,_⟩ := checkImageRun_sound hc
  exact h.lists.inhabited h.toLinked still low room high hra s

end LCC.Binary.Calls
