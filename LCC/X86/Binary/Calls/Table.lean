/- Build the table of all internal functions of a program from the object
   and the linked image, with addresses, bytes and a certificate each, and
   the table of its variables. -/
import LCC.X86.Binary.Calls.Infer
import LCC.X86.Binary.Calls.Start
import LCC.X86.Binary.Site

namespace LCC.Binary.Calls

open Asm Elf

/-! ## Positions

The offset of every instruction, derived from the encoding of the whole
prefix in both files as in `LoopTrace.Indexed`. An instruction without
bytes need not be a directive. -/

inductive Placed (u : Input) (s : Location) (ms : Markers) :
    Nat → Asm.code → List Nat → Block → Prop
  | nil {pc} : Placed u s ms pc [] [] empty
  | cons {pc i f code pcs out} (encoded : Encoded u s ms pc i f)
      (tail : Placed u s ms (pc + f.obj.length) code pcs out) :
      Placed u s ms pc (i :: code) (pc :: pcs) (prepend pc i f out)

theorem Placed.stream {u s ms pc c pcs b} (h : Placed u s ms pc c pcs b) : Stream u s ms pc c b := by
  induction h with
  | nil => exact .nil
  | cons he _ ih => exact .cons he ih

theorem Placed.cut {u s ms pc c pcs b} {k p : Nat} (h : Placed u s ms pc c pcs b)
    (hr : pcs[k]? = some p) :
    ∃ left i right pre f, ∃ post : Block,
      c = left ++ i :: right ∧ left.length = k ∧
      Stream u s ms pc left pre ∧ pc + pre.obj.length = p ∧ Encoded u s ms p i f ∧
      b.obj = pre.obj ++ f.obj ++ post.obj ∧ b.exe = pre.exe ++ f.exe ++ post.exe ∧
      b.rels = pre.rels ++ f.rels ++ post.rels := by
  induction h generalizing k with
  | nil => simp at hr
  | @cons pos i f c pcs out he _ ih =>
    cases k with
    | zero =>
      cases hr
      exact ⟨[],i,c,empty,f,out,rfl,rfl,.nil,rfl,he,rfl,rfl,rfl⟩
    | succ k =>
      obtain ⟨left,j,right,pre,g,post,hc,hlen,hpre,hp,hg,ho,hx,hrels⟩ := ih hr
      refine ⟨i::left,j,right,prepend pos i f pre,g,post,?_,?_,.cons he hpre,?_,hg,?_,?_,?_⟩
      · simp [hc]
      · simp [hlen]
      · simpa [prepend,Nat.add_assoc] using hp
      · simp [prepend,ho,List.append_assoc]
      · simp [prepend,hx,List.append_assoc]
      · simp [prepend,hrels,List.append_assoc]

def Layout (u : Input) (s : Location) (c : Asm.code) (pcs : List Nat) : Prop :=
  ∃ ms rs, (ms.map Prod.fst).Nodup ∧ Relocations u.obj s.obj rs ∧
    Placed u s ms 0 c pcs ⟨⟨s.obj.bytes u.obj, s.exe.bytes u.exe, rs⟩,ms⟩

theorem Layout.body {u s c pcs} (h : Layout u s c pcs) : Body u s c := by
  obtain ⟨ms, rs, hn, hr, hi⟩ := h
  exact ⟨ms,rs,hn,hr,hi.stream⟩

/-- The k-th instruction, its bytes in both files and its relocations. -/
theorem Layout.site {u s c pcs} {k p : Nat} (h : Layout u s c pcs) (hr : pcs[k]? = some p) :
    ∃ left i right f, c = left ++ i :: right ∧ left.length = k ∧ Site u s left i p f := by
  obtain ⟨ms,rs,_,hrel,hi⟩ := h
  obtain ⟨left,i,right,pre,f,post,hc,hlen,hpre,hp,he,ho,hx,hr'⟩ := hi.cut hr
  obtain ⟨ob,obytes⟩ := slice_middle ho
  obtain ⟨eb,ebytes⟩ := slice_middle hx
  rw [← hpre.length_eq] at eb ebytes
  rw [Nat.zero_add] at hp
  rw [hp] at ob obytes eb ebytes
  refine ⟨left,i,right,f,hc,hlen,⟨ms,pre,hpre,hp,he⟩,ob,eb,obytes,ebytes,?_⟩
  intro r hmem
  apply ((hrel.2.2.2 r).mp ?_).1
  change rs = _ at hr'
  rw [hr']
  exact List.mem_append_left _ (List.mem_append_right _ hmem)

def place (u : Input) (s : Location) (ms : Markers) :
    (pc : Nat) → (c : Asm.code) → Option {p : List Nat × Block // Placed u s ms pc c p.1 p.2}
  | _, [] => some ⟨([],empty),.nil⟩
  | pc, i :: rest => do
    let ⟨f,he⟩ ← encodeAt u s ms pc i
    let ⟨(pcs,b),ht⟩ ← place u s ms (pc+f.obj.length) rest
    return ⟨(pc :: pcs, prepend pc i f b),.cons he ht⟩

def positions (u : Input) (s : Location) (c : Asm.code) : Option {pcs // Layout u s c pcs} := do
  let ms := propose u.obj (s.obj.off u.obj) 0 c
  let ⟨(pcs,b),hi⟩ ← place u s ms 0 c
  if h : (ms.map Prod.fst).Nodup ∧ checkRelocations u.obj s.obj b.rels = true ∧
      b.marks = ms ∧ b.obj = s.obj.bytes u.obj ∧ b.exe = s.exe.bytes u.exe then
    return ⟨pcs, by
      obtain ⟨hn,hr,hm,ho,he⟩ := h
      refine ⟨ms,b.rels,hn,checkRelocations_sound hr,?_⟩
      have eq : b = ⟨⟨s.obj.bytes u.obj, s.exe.bytes u.exe, b.rels⟩,ms⟩ := by
        rw [← ho, ← he, ← hm]
      change Placed u s ms 0 c pcs b at hi
      rw [← eq]
      exact hi⟩
  else none

/-! ## The table -/

/-- One table entry describes one function of the program, at the block of
    the global environment and with the symbol found in both files. -/
structure Describes (u : Input) (f : Fn) (s : Location) (fn : Asm.Function) : Prop where
  symbol : Genv.find_symbol (Genv.globalenv u.program) f.id = some f.block
  code : Genv.find_funct_ptr (Genv.globalenv u.program) f.block = some (.Internal fn)
  lines : fn.fn_code = f.code
  located : Located u f.id s
  addr : f.addr = s.exe.addr
  bytes : f.body = s.exe.bytes u.exe
  layout : Layout u s fn.fn_code (f.lines.map Line.pc)
  /-- The object leaves no address in the code. -/
  free : f.fixed = false
  /-- Only the validator of the image alone supports calls to them. -/
  closed : f.imports = []
  /-- The same holds for constants outside of the variables. -/
  empty : f.pool = []

/-- Offsets of the machine instructions of one line. -/
def emitted (bytes : Bytes) (pc next : Nat) (i : Asm.Instruction) : List Nat :=
  if next = pc then [] else
    let f : Fn := ⟨.xH,.xH,0,bytes,0,[],{},[],false,[],[],[],[]⟩
    match lower i with
    | some ops => ((f.follows ops pc).map Prod.fst).getD [pc]
    | none => [pc]

def makeLines (bytes : Bytes) (code : Asm.code) (pcs : List Nat) (facts : List (Option Abs)) :
    List Line :=
  match code, pcs, facts with
  | i::code, pc::pcs, a::facts =>
    ⟨i,a,pc,emitted bytes pc (pcs.headD bytes.length) i,needs false a i,false⟩ :: makeLines bytes code pcs facts
  | _, _, _ => []

def describe (u : Input) (ps : List Proposal) (id : Ident) :
    Option {f : Fn // f.id = id ∧ ∃ s fn, Describes u f s fn} :=
  match hs : Genv.find_symbol (Genv.globalenv u.program) id with
  | none => none
  | some b =>
    match hf : Genv.find_funct_ptr (Genv.globalenv u.program) b, locate u id,
        ps.find? fun p => decide (p.id = id) with
    | some (.Internal fn), some ⟨s,hl⟩, some p =>
      match positions u s fn.fn_code with
      | none => none
      | some ⟨pcs,hp⟩ =>
        let bytes := s.exe.bytes u.exe
        let ls := makeLines bytes fn.fn_code pcs p.facts
        if h : fn.fn_code = ls.map Line.instr ∧ ls.map Line.pc = pcs then
          some ⟨⟨id,b,s.exe.addr,bytes,argumentBytes fn.fn_code p.facts,p.given,p.result,ls,false,[],[],p.brief,p.wide⟩,rfl,s,fn,
            hs,hf,h.1,hl,rfl,rfl,by rw [h.2]; exact hp,rfl,rfl,rfl⟩
        else none
    | _, _, _ => none

/-- All internal functions, including unused ones. -/
def tabulate (u : Input) (ps : List Proposal) : (ids : List Ident) →
    Option {T : List Fn // T.map Fn.id = ids ∧ ∀ f ∈ T, ∃ s fn, Describes u f s fn}
  | [] => some ⟨[],rfl,by simp⟩
  | id :: ids =>
    match describe u ps id, tabulate u ps ids with
    | some f, some T => some ⟨f.val :: T.val, by rw [List.map_cons, f.property.1, T.property.1], by
        intro g hg
        rcases List.mem_cons.mp hg with rfl | hg
        · exact f.property.2
        · exact T.property.2 g hg⟩
    | _, _ => none

/-! ## Variables -/

/-- The symbol found in both files, and the bytes of the image. -/
structure Var.Names (v : Var) (u : Input) (s : Location) : Prop where
  located : DataAt u v.id s
  addr : v.addr = s.exe.addr
  bytes : v.pieces = plain (s.exe.bytes u.exe)

def allocate (u : Input) (id : Ident) :
    Option {v : Var // v.id = id ∧ v.Holds u.program ∧ ∃ s, v.Names u s} :=
  match hs : Genv.find_symbol (Genv.globalenv u.program) id with
  | none => none
  | some b =>
    match hg : Genv.find_var_info (Genv.globalenv u.program) b, locateData u id with
    | some g, some ⟨s,hl⟩ =>
      if h : g.gvar_volatile = false then
        some ⟨⟨id,b,s.exe.addr,g.gvar_init,plain (s.exe.bytes u.exe),false⟩,rfl,⟨hs,g,hg,h,rfl⟩,s,hl,rfl,rfl⟩
      else none
    | _, _ => none

def allocateAll (u : Input) : (ids : List Ident) →
    Option {V : List Var // V.map Var.id = ids ∧ ∀ v ∈ V, v.Holds u.program ∧ ∃ s, v.Names u s}
  | [] => some ⟨[],rfl,by simp⟩
  | id :: ids =>
    match allocate u id, allocateAll u ids with
    | some v, some V => some ⟨v.val :: V.val, by rw [List.map_cons, v.property.1, V.property.1], by
        intro g hg
        rcases List.mem_cons.mp hg with rfl | hg
        · exact v.property.2
        · exact V.property.2 g hg⟩
    | _, _ => none

end LCC.Binary.Calls
