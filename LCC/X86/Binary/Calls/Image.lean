/- Validate a linked image alone. The object is not needed: positions come
   from decoding the image, and a certificate accepts them or not. Symbols
   may be local, and variables may be zero-initialized, read-only or
   uninitialized common ones, as their contents are those which the program
   headers give to the loaded segment, not those of a section. The dynamic
   linker may write addresses into them, as described by the relocations of
   the image. -/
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

def Segment.Contains (g : Segment) (a n : Nat) : Prop := g.addr ≤ a ∧ a + n ≤ g.addr + g.size

instance (g : Segment) (a n : Nat) : Decidable (g.Contains a n) := by unfold Segment.Contains; infer_instance

/-- Initial memory of a segment: the bytes of the file, then zeros. -/
def Segment.byte (g : Segment) (b : ByteArray) (a : Nat) : Nat :=
  if a < g.addr + g.filed then Binary.byte b (g.off + (a - g.addr)) else 0

def Segment.bytes (g : Segment) (b : ByteArray) (a n : Nat) : Bytes :=
  (List.range n).map fun i => g.byte b (a+i)

/-! ## Relocations of the image

The dynamic linker writes eight bytes for each of them before the program
starts. Only those of type R_X86_64_RELATIVE have a value which follows from
the load bias: the sum of the bias and a constant. -/

/-- Eight bytes at a link-time address. -/
def loadedWord (b : ByteArray) (a : Nat) : Nat :=
  match (segments b).find? fun g => decide (g.Contains a 8) with
  | some g => unsigned (g.bytes b a 8)
  | none => 0

/-- Entries of the dynamic section, up to its end mark. -/
def dynamic (b : ByteArray) : List (Nat × Nat) :=
  match ((List.range (phnum b)).map (segment b)).find? fun g => decide (g.kind = 2) with
  | some g => ((List.range (g.filed/16)).map fun i => (word b (g.off + 16*i) 8,word b (g.off + 16*i + 8) 8)).takeWhile
      fun x => decide (x.1 ≠ 0)
  | none => []

def tag (b : ByteArray) (t : Nat) : Option Nat :=
  ((dynamic b).find? fun x => decide (x.1 = t)).map Prod.snd

structure Relocation where
  kind : Nat
  symbol : Nat
  addr : Nat
  addend : Nat
  deriving DecidableEq, Repr

/-- The table with this address and this size in bytes. -/
def relocationsAt (b : ByteArray) : Option Nat → Option Nat → List Relocation
  | some a, some n => (List.range (n/24)).map fun i =>
      ⟨loadedWord b (a + 24*i + 8) % 2^32,loadedWord b (a + 24*i + 8) / 2^32,loadedWord b (a + 24*i),loadedWord b (a + 24*i + 16)⟩
  | _, _ => []

/-- DT_RELA and DT_JMPREL. -/
def relocations (b : ByteArray) : List Relocation :=
  relocationsAt b (tag b 7) (tag b 8) ++ relocationsAt b (tag b 23) (tag b 2)

def relative (b : ByteArray) : List Relocation := (relocations b).filter fun r => decide (r.kind = 8)

def Relocation.covers (a : Nat) (r : Relocation) : Bool := decide (r.addr ≤ a ∧ a < r.addr + 8)

/-- Bytes of the file at a link-time address, after relocation. -/
def relocated (rs : List Relocation) (bias : Nat) : Nat → Bytes → Bytes
  | _, [] => []
  | a, x :: xs => (match rs.find? (Relocation.covers a) with
      | some r => byteOf (bias + r.addend) (a - r.addr)
      | none => x) :: relocated rs bias (a+1) xs

/-- PT_LOAD segments are inside the file and apart from each other. There are
    no relocations of other formats, each writes eight bytes, and no two of
    them write the same byte. -/
def Loadable (b : ByteArray) : Prop :=
  ((∀ g ∈ segments b, g.off + g.filed ≤ b.size ∧ g.filed ≤ g.size ∧ g.addr + g.size ≤ 2^64 ∧
    g.off % 4096 = g.addr % 4096) ∧
  (segments b).Pairwise fun g h => Separate g.addr g.size h.addr h.size) ∧
  (tag b 17 = none ∧ tag b 36 = none ∧ (∀ n ∈ tag b 9, n = 24) ∧ ∀ n ∈ tag b 20, n = 7) ∧
  (∀ r ∈ relocations b, r.kind ∈ [1,6,7,8,37] ∧ (r.kind = 8 → r.symbol = 0)) ∧
  (relocations b).Pairwise fun r s => Separate r.addr 8 s.addr 8

instance (b : ByteArray) : Decidable (Loadable b) := by unfold Loadable; infer_instance

/-- The pieces of a variable are what relocation makes of the file, for
    every load bias. -/
def agrees (rs : List Relocation) : Nat → List Piece → Bytes → Bool
  | _, [], ys => ys.isEmpty
  | a, .byte x :: ps, y :: ys => decide (x = y) && (rs.find? (Relocation.covers a)).isNone && agrees rs (a+1) ps ys
  | _, .byte _ :: _, [] => false
  | a, .word t :: ps, ys => decide (8 ≤ ys.length) &&
      ((List.range 8).all fun i => decide (rs.find? (Relocation.covers (a+i)) = some ⟨8,0,a,t⟩)) &&
      agrees rs (a+8) ps (ys.drop 8)

@[simp] theorem relocated_length (rs bias a xs) : (relocated rs bias a xs).length = xs.length := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => rw [relocated, List.length_cons, ih, List.length_cons]

theorem relocated_append (rs bias a xs ys) :
    relocated rs bias a (xs ++ ys) = relocated rs bias a xs ++ relocated rs bias (a + xs.length) ys := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append, relocated, relocated, ih, List.cons_append, List.length_cons,
      show a + 1 + xs.length = a + (xs.length + 1) by omega]

theorem relocated_get {rs bias a xs} {i : Nat} {r : Relocation} (hi : i < xs.length)
    (h : rs.find? (Relocation.covers (a+i)) = some r) :
    (relocated rs bias a xs)[i]? = some (byteOf (bias + r.addend) (a + i - r.addr)) := by
  induction xs generalizing a i with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons x xs ih =>
    rw [relocated]
    cases i with
    | zero =>
      rw [Nat.add_zero] at h ⊢
      rw [h]
      rfl
    | succ i =>
      rw [List.getElem?_cons_succ, ih (Nat.lt_of_succ_lt_succ hi) (by rwa [show a + 1 + i = a + (i + 1) by omega]),
        show a + 1 + i = a + (i + 1) by omega]

theorem agrees_sound {rs a ps ys} (h : agrees rs a ps ys = true) (bias : Nat) :
    relocated rs bias a ys = ps.flatMap (Piece.load bias) := by
  induction ps generalizing a ys with
  | nil => rw [List.isEmpty_iff.mp h]; rfl
  | cons p ps ih =>
    rw [List.flatMap_cons]
    cases p with
    | byte x =>
      cases ys with
      | nil => exact nomatch h
      | cons y ys =>
        simp only [agrees, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at h
        obtain ⟨⟨rfl,hn⟩,h⟩ := h
        rw [relocated, hn, ih h]
        rfl
    | word t =>
      simp only [agrees, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
      obtain ⟨⟨len,hw⟩,h⟩ := h
      have h8 : (ys.take 8).length = 8 := by rw [List.length_take]; omega
      rw [← List.take_append_drop 8 ys, relocated_append, h8, ih h]
      congr 1
      apply List.ext_getElem?
      intro i
      by_cases hi : i < 8
      · rw [relocated_get (by omega) (hw i hi), Nat.add_sub_cancel_left]
        exact (digits_get hi).symm
      · rw [List.getElem?_eq_none (by rw [relocated_length]; omega),
          List.getElem?_eq_none (by rw [Piece.load_length]; exact Nat.le_of_not_lt hi)]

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

/-- The parts of the program as symbols of the image. The dynamic linker
    has relocated the variables. -/
def Image.parts (u : Image) : Parts where
  main a := ∃ s g, u.At 2 u.program.prog_main s g ∧ s.addr = a
  code a xs := ∃ id s g, id ∈ definedIds u.program ∧ u.At 2 id s g ∧ s.addr = a ∧ g.bytes u.exe s.addr s.size = xs
  data bias a xs := ∃ id s g, id ∈ variableIds u.program ∧ u.At 1 id s g ∧ s.addr = a ∧
    relocated (relative u.exe) bias s.addr (g.bytes u.exe s.addr s.size) = xs
  fixed := u.rigid = true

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
      let ls := decodeLines ⟨id,b,s.addr,bytes,0,[],false,[],false⟩ 0 fn.fn_code p.facts
      if h : (Executable g s ∧ fn.fn_code = ls.map Line.instr) ∧
          ∀ r ∈ relocations u.exe, Separate s.addr s.size r.addr 8 then
        some ⟨⟨id,b,s.addr,bytes,argumentBytes fn.fn_code p.facts,p.given,p.result,ls,u.rigid⟩,rfl,s,g,
          hl,h.1.1,rfl,rfl,⟨fn,hs,hf,h.1.2⟩,rfl,h.2⟩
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

def Image.allocate (u : Image) (id : Ident) :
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
          some ⟨⟨id,b,s.addr,x.gvar_init,ps⟩,rfl,⟨hs,x,hg,h.1.1,rfl⟩,s,g,hl,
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
  match collect (key := Fn.id) (u.describe (proposals u.program)) (definedIds u.program),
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
  refine ⟨?_,?_,?_,?_⟩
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
