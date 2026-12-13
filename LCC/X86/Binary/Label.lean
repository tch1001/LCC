/- Connect assembler-relaxed local jumps to the source label search. -/
import LCC.X86.Binary.Site

namespace LCC.Binary
open Asm Elf

theorem mark_mem {pc i l dest} (h : (l,dest) ∈ mark pc i) :
    i = .Plabel l ∧ dest = pc := by
  unfold mark at h
  split at h
  next k =>
    simp only [List.mem_singleton, Prod.mk.injEq] at h
    rw [h.1, h.2]
    exact ⟨rfl,rfl⟩
  next => contradiction

/-- Byte offset of a marker is determined by an actual encoded prefix.
    Asm's instruction-index lookup picks that same label. -/
theorem Stream.label {u s ms start c b l dest}
    (h : Stream u s ms start c b)
    (nd : (b.marks.map Prod.fst).Nodup)
    (mem : (l,dest) ∈ b.marks) :
    ∃ left right pre,
      c = left ++ .Plabel l :: right ∧
      Stream u s ms start left pre ∧
      start + pre.obj.length = dest ∧
      ∀ k, label_pos l k c = some (k + left.length + 1) := by
  induction h with
  | nil => contradiction
  | @cons pc i f rest b hd tl ih =>
    change (l,dest) ∈ mark pc i ++ b.marks at mem
    change ((mark pc i ++ b.marks).map Prod.fst).Nodup at nd
    rw [List.map_append] at nd
    rcases List.mem_append.mp mem with hm | hm
    · obtain ⟨rfl,rfl⟩ := mark_mem hm
      refine ⟨[],rest,empty,rfl,.nil,rfl,?_⟩
      intro k
      simp [label_pos, is_label]
    · have ne : is_label l i = false := by
        cases he : is_label l i with
        | false => rfl
        | true =>
          have hl := is_label_correct l i
          rw [he] at hl
          change i = .Plabel l at hl
          subst i
          have hin : l ∈ b.marks.map Prod.fst := List.mem_map.mpr ⟨_,hm,rfl⟩
          simp [mark,hin] at nd
      obtain ⟨left,right,pre,eq,hp,he,hpos⟩ := ih (List.pairwise_append.mp nd).2.1 hm
      refine ⟨i::left,right,prepend pc i f pre,?_,.cons hd hp,?_,?_⟩
      · simp [eq]
      · simpa [prepend,Nat.add_assoc] using he
      · intro k
        simp only [label_pos,ne,Bool.false_eq_true,if_false,hpos,List.length_cons]
        congr 1
        omega

/-- Index and offset refer to the position *following* the zero-width
    label. This does not assert that the following code is nonempty. -/
def LabelAt (u : Input) (s : Location) (c : Asm.code) (l : label) (dest : Nat) : Prop :=
  ∃ left right pre ms,
    c = left ++ .Plabel l :: right ∧
    Stream u s ms 0 left pre ∧ pre.obj.length = dest ∧
    label_pos l 0 c = some ((left.length : Int) + 1)

inductive Local (l : label) : Instruction → Prop
  | jump : Local l (.Pjmp_l l)
  | cond {c} : Local l (.Pjcc c l)

structure JumpSite (u : Input) (s : Location) (before after : Asm.code)
    (i : Instruction) (l : label) (pc dest : Nat) (op d : Bytes) : Prop where
  instruction : Site u s before i pc ⟨op ++ d,op ++ d,[]⟩
  form : Branch i l op d.length
  target : LabelAt u s (before ++ i :: after) l dest
  reaches : (pc : Int) + op.length + d.length + signed d = dest

theorem Encoded.local_form {u s marks pc i f l}
    (h : Encoded u s marks pc i f) (hl : Local l i) :
    ∃ op d dest, Branch i l op d.length ∧
      f = ⟨op++d,op++d,[]⟩ ∧ (l,dest) ∈ marks ∧
      (pc : Int) + op.length + d.length + signed d = dest := by
  cases h with
  | plain hp => cases hl <;> cases hp
  | global form | rip form => cases hl <;> cases form
  | resolved => cases hl
  | @branch _ k op n dest d form target width reach =>
    have eq : k = l := by cases form <;> cases hl <;> rfl
    subst k
    subst n
    exact ⟨op,d,dest,form,rfl,target,reach⟩

theorem Body.jump {u s before i after l} (h : Body u s (before ++ i :: after))
    (hl : Local l i) :
    ∃ pc dest op d, JumpSite u s before after i l pc dest op d := by
  obtain ⟨ms,rs,hn,_,hs⟩ := h
  obtain ⟨pre,f,post,hp,hf,ho,he,_,_⟩ := hs.cut
  rw [Nat.zero_add] at hf
  obtain ⟨op,d,dest,hform,rfl,hm,reach⟩ := hf.local_form hl
  obtain ⟨left,right,target,eq,ht,hpos,hidx⟩ := hs.label hn hm
  rw [Nat.zero_add] at hpos
  obtain ⟨ob,obytes⟩ := slice_middle ho
  obtain ⟨eb,ebytes⟩ := slice_middle he
  rw [← hp.length_eq] at eb ebytes
  exact ⟨pre.obj.length,dest,op,d,
    ⟨⟨ms,pre,hp,rfl,hf⟩,ob,eb,obytes,ebytes,by simp⟩,
    hform,⟨left,right,target,ms,eq,ht,hpos,by simpa using hidx 0⟩,reach⟩

end LCC.Binary
