/-
  The Asm PC counts instructions, whereas a linked AMD64 instruction
  occupies a variable number of bytes. Construct the correspondence while
  checking the actual encodings, marking only labels and CFI as zero-width.
-/
import LCC.X86.Binary.Site

namespace LCC.Binary.LoopTrace

open Asm Elf

/-- Relative to the beginning of the main symbol. -/
structure Row where
  pc : Nat
  width : Nat
deriving DecidableEq, Repr

def directive : Instruction → Bool
  | .Plabel .. | .Pcfi_adjust .. => true
  | _ => false

/-- A stream with a retained index-to-byte map. The width used for linked
    PCs is checked on both files, including assembler-relaxed branches. -/
inductive Indexed (u : Input) (s : Location) (ms : Markers) :
    Nat → Asm.code → List Row → Block → Prop
  | nil {pc} : Indexed u s ms pc [] [] empty
  | cons {pc i f code rows out}
      (encoded : Encoded u s ms pc i f)
      (empty_iff : f.exe.length = 0 ↔ directive i = true)
      (tail : Indexed u s ms (pc + f.obj.length) code rows out) :
      Indexed u s ms pc (i :: code) (⟨pc,f.exe.length⟩ :: rows) (prepend pc i f out)

theorem Indexed.stream {u s ms pc c rows b} (h : Indexed u s ms pc c rows b) :
    Stream u s ms pc c b := by
  induction h with
  | nil => exact .nil
  | cons he _ _ ih => exact .cons he ih

/-- Simultaneously locate the instruction in Asm and in both files. -/
theorem Indexed.cut {u s ms pc c rows b} {k : Nat} {row : Row} (h : Indexed u s ms pc c rows b)
    (hr : rows[k]? = some row) :
    ∃ left i right pre f, ∃ post : Block,
      c = left ++ i :: right ∧ left.length = k ∧
      Stream u s ms pc left pre ∧ pc + pre.obj.length = row.pc ∧
      Encoded u s ms row.pc i f ∧ f.exe.length = row.width ∧
      (row.width = 0 ↔ directive i = true) ∧
      b.obj = pre.obj ++ f.obj ++ post.obj ∧
      b.exe = pre.exe ++ f.exe ++ post.exe ∧
      b.rels = pre.rels ++ f.rels ++ post.rels := by
  induction h generalizing k with
  | nil => simp at hr
  | @cons pos i f c rows out he hz _ ih =>
    cases k with
    | zero =>
      cases hr
      exact ⟨[], i, c, empty, f, out, rfl, rfl, .nil, rfl, he, rfl, hz, rfl, rfl, rfl⟩
    | succ k =>
      obtain ⟨left,j,right,pre,g,post,hc,hlen,hpre,hp,hg,hw,hz',ho,hx,hrels⟩ := ih hr
      refine ⟨i::left,j,right,prepend pos i f pre,g,post,?_,?_,.cons he hpre,
        ?_,hg,hw,hz',?_,?_,?_⟩
      · simp [hc]
      · simp [hlen]
      · simpa [prepend,Nat.add_assoc] using hp
      · simp [prepend,ho,List.append_assoc]
      · simp [prepend,hx,List.append_assoc]
      · simp [prepend,hrels,List.append_assoc]

/-- Marker consistency, actual relocation records, exact bytes and the
    mapping of all instruction indices in one body. -/
def Layout (u : Input) (s : Location) (c : Asm.code) (rows : List Row) : Prop :=
  ∃ ms rs, (ms.map Prod.fst).Nodup ∧ Relocations u.obj s.obj rs ∧
    Indexed u s ms 0 c rows ⟨⟨s.obj.bytes u.obj, s.exe.bytes u.exe, rs⟩,ms⟩

theorem Layout.body {u s c rows} (h : Layout u s c rows) : Body u s c := by
  obtain ⟨ms, rs, hn, hr, hi⟩ := h
  exact ⟨ms,rs,hn,hr,hi.stream⟩

private theorem find_after (left : Asm.code) (i : Instruction) (right : Asm.code) :
    find_instr left.length (left ++ i :: right) = some i := by
  induction left with
  | nil => rfl
  | cons j left ih =>
    rw [List.length_cons, List.cons_append, find_instr]
    rw [if_neg (by omega), show (↑(left.length + 1) : Int) - 1 = ↑left.length by omega]
    exact ih

/-- Every dynamic lookup of a recorded row identifies the actual fetched
    Asm instruction, its encoded bytes in both artifacts, and the matching
    relocation records. The relative PC is backed by a whole prefix. -/
theorem Layout.site {u s c rows} {k : Nat} {row : Row} (h : Layout u s c rows)
    (hr : rows[k]? = some row) :
    ∃ left i right f, c = left ++ i :: right ∧ left.length = k ∧
      find_instr k c = some i ∧
      Site u s left i row.pc f ∧ f.exe.length = row.width ∧
      (row.width = 0 ↔ directive i = true) := by
  obtain ⟨ms,rs,_,hrel,hi⟩ := h
  obtain ⟨left,i,right,pre,f,post,hc,hlen,hpre,hp,he,hw,hz,ho,hx,hr'⟩ := hi.cut hr
  obtain ⟨ob,obytes⟩ := slice_middle ho
  obtain ⟨eb,ebytes⟩ := slice_middle hx
  rw [← hpre.length_eq] at eb ebytes
  rw [Nat.zero_add] at hp
  rw [hp] at ob obytes eb ebytes
  refine ⟨left,i,right,f,hc,hlen,?_,⟨⟨ms,pre,hpre,hp,he⟩,ob,eb,obytes,ebytes,?_⟩,hw,hz⟩
  · rw [hc, ← hlen]
    exact find_after left i right
  · intro r hmem
    apply ((hrel.2.2.2 r).mp ?_).1
    change rs = _ at hr'
    rw [hr']
    exact List.mem_append_left _ (List.mem_append_right _ hmem)

def build (u : Input) (s : Location) (ms : Markers) :
    (pc : Nat) → (c : Asm.code) →
    Option {p : List Row × Block // Indexed u s ms pc c p.1 p.2}
  | _, [] => some ⟨([],empty),.nil⟩
  | pc, i :: rest => do
    let ⟨f,he⟩ ← encodeAt u s ms pc i
    if hz : f.exe.length = 0 ↔ directive i = true then
      let ⟨(rows,b),ht⟩ ← build u s ms (pc+f.obj.length) rest
      return ⟨(⟨pc,f.exe.length⟩ :: rows, prepend pc i f b),.cons he hz ht⟩
    else none

def index (u : Input) (s : Location) (c : Asm.code) :
    Option {rows // Layout u s c rows} := do
  let ms := propose u.obj (s.obj.off u.obj) 0 c
  let ⟨(rows,b),hi⟩ ← build u s ms 0 c
  if h : (ms.map Prod.fst).Nodup ∧ checkRelocations u.obj s.obj b.rels = true ∧
      b.marks = ms ∧ b.obj = s.obj.bytes u.obj ∧ b.exe = s.exe.bytes u.exe then
    return ⟨rows, by
      obtain ⟨hn,hr,hm,ho,he⟩ := h
      refine ⟨ms,b.rels,hn,checkRelocations_sound hr,?_⟩
      have eq : b = ⟨⟨s.obj.bytes u.obj, s.exe.bytes u.exe, b.rels⟩,ms⟩ := by
        rw [← ho, ← he, ← hm]
      change Indexed u s ms 0 c rows b at hi
      rw [← eq]
      exact hi⟩
  else none

end LCC.Binary.LoopTrace
