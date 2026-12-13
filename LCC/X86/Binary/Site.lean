/- Project a checked instruction at any source position to exact ranges
   in both artifacts. In particular, a validated direct call leads to an
   internal function whose body was also checked. -/
import LCC.X86.Binary.Validate

namespace LCC.Binary
open Elf

/-- Position of a byte sequence inside a whole-symbol file comparison. -/
theorem slice_middle {b off n xs ys zs} (h : slice b off n = xs ++ ys ++ zs) :
    xs.length + ys.length ≤ n ∧ slice b (off + xs.length) ys.length = ys := by
  have len := congrArg List.length h
  simp only [slice_length, List.length_append] at len
  subst n
  rw [slice_add, slice_add] at h
  have mid := List.append_inj_left h (by simp)
  exact ⟨Nat.le_add_right .., List.append_inj_right mid (by simp)⟩

/-- Decompose the derivation at a given Asm instruction, retaining the
    prefix derivation as a certificate of the byte offset. -/
theorem Stream.cut {u s ms start before i after b}
    (h : Stream u s ms start (before ++ i :: after) b) :
    ∃ (pre : Block) (f : Fragment) (post : Block),
      Stream u s ms start before pre ∧
      Encoded u s ms (start + pre.obj.length) i f ∧
      b.obj = pre.obj ++ f.obj ++ post.obj ∧
      b.exe = pre.exe ++ f.exe ++ post.exe ∧
      b.rels = pre.rels ++ f.rels ++ post.rels ∧
      Stream u s ms (start + pre.obj.length + f.obj.length) after post := by
  induction before generalizing start b with
  | nil =>
    cases h with
    | cons hd tl =>
      rename_i f rest
      exact ⟨empty, f, rest, .nil, hd, rfl, rfl, rfl, tl⟩
  | cons j before ih =>
    cases h with
    | cons hd tl =>
      rename_i g rest
      obtain ⟨pre,f,post,hp,hf,ho,he,hr,hs⟩ := ih tl
      refine ⟨prepend start j g pre,f,post,.cons hd hp,?_,?_,?_,?_,?_⟩
      · simpa [prepend, Nat.add_assoc] using hf
      · simp [prepend, ho, List.append_assoc]
      · simp [prepend, he, List.append_assoc]
      · simp [prepend, hr, List.append_assoc]
      · simpa [prepend, Nat.add_assoc] using hs

/-- A file location and instruction derivation, indexed by the actual
    preceding source code, with exact ranges and actual relocation rows. -/
structure Site (u : Input) (s : Location) (before : Asm.code)
    (i : Asm.Instruction) (pc : Nat) (f : Fragment) : Prop where
  position : ∃ ms pre, Stream u s ms 0 before pre ∧ pre.obj.length = pc ∧
    Encoded u s ms pc i f
  objectBound : pc + f.obj.length ≤ s.obj.size
  linkedBound : pc + f.exe.length ≤ s.exe.size
  objectBytes : slice u.obj (s.obj.off u.obj+pc) f.obj.length = f.obj
  linkedBytes : slice u.exe (s.exe.off u.exe+pc) f.exe.length = f.exe
  raw : ∀ r ∈ f.rels, RawRow u.obj s.obj r

theorem Body.site {u s before i after} (h : Body u s (before ++ i :: after)) :
    ∃ pc f, Site u s before i pc f := by
  obtain ⟨ms,rs,_,hr,hs⟩ := h
  obtain ⟨pre,f,post,hp,hf,ho,he,hrels,_⟩ := hs.cut
  obtain ⟨ob,obytes⟩ := slice_middle ho
  obtain ⟨eb,ebytes⟩ := slice_middle he
  rw [← hp.length_eq] at eb ebytes
  rw [Nat.zero_add] at hf
  refine ⟨pre.obj.length,f,⟨ms,pre,hp,rfl,hf⟩,ob,eb,obytes,ebytes,?_⟩
  intro r hmem
  apply ((hr.2.2.2 r).mp ?_).1
  change rs = _ at hrels
  rw [hrels]
  exact List.mem_append_left _ (List.mem_append_right _ hmem)

/-- Object relocation and linked instruction facts at the same source
    position. The call's 32-bit operand is specified by its signed decode. -/
structure CallSite (u : Input) (s t : Location) (before : Asm.code)
    (id : Ident) (sg : Signature) (pc : Nat) (d : Bytes) : Prop where
  instruction : Site u s before (.Pcall_s id sg) pc
    ⟨[0xe8,0,0,0,0], 0xe8 :: d, [direct (s.obj.addr+pc+1) t.obj.index]⟩
  target : Located u id t
  sameTable : s.obj.table = t.obj.table
  width : d.length = 4
  reaches : (s.exe.addr : Int) + pc + 5 + signed d = t.exe.addr

theorem Body.call {u s before id sg after}
    (h : Body u s (before ++ .Pcall_s id sg :: after)) :
    ∃ t pc d, CallSite u s t before id sg pc d := by
  obtain ⟨pc,f,hf⟩ := h.site
  obtain ⟨ms,_,_,_,he⟩ := hf.position
  cases he with
  | plain hp => cases hp
  | branch form | rip form => cases form
  | global form ht tab width reach =>
    cases form
    exact ⟨_,pc,_,hf,ht,tab,width,reach⟩

/-- Exact ELF S + A - P equation. Here P is the virtual address of the
    disp32 field and the required addend is -4. For this profile PLT32 is
    resolved directly to the definition. -/
theorem CallSite.relocated {u s t before id sg pc d}
    (h : CallSite u s t before id sg pc d) :
    RawRow u.obj s.obj (direct (s.obj.addr+pc+1) t.obj.index) ∧
    ∀ bias : Int, signed d =
      (bias + t.exe.addr) - 4 - (bias + s.exe.addr + pc + 1) := by
  refine ⟨h.instruction.raw _ (by simp),?_⟩
  intro bias
  have := h.reaches
  omega

theorem Valid.definition {name p obj exe id} {fn : Asm.Function}
    (h : Valid name p obj exe)
    (hd : (id, Globdef.Gfun (.Internal fn)) ∈ p.prog_defs) :
    ∃ s, Located ⟨name,p,obj,exe⟩ id s ∧ Body ⟨name,p,obj,exe⟩ s fn.fn_code := by
  rcases h.covers _ hd with ⟨_,he⟩ | ⟨_,_,he,_⟩ | ⟨f,s,he,hl,hb,_⟩
  · cases he
  · cases he
  injection he with h'
  injection h' with h''
  subst f
  exact ⟨s,hl,hb⟩

theorem Valid.located_body {name p obj exe id s} (h : Valid name p obj exe)
    (hl : Located ⟨name,p,obj,exe⟩ id s) :
    ∃ fn : Asm.Function, (id, Globdef.Gfun (.Internal fn)) ∈ p.prog_defs ∧
      Body ⟨name,p,obj,exe⟩ s fn.fn_code := by
  obtain ⟨⟨i,g⟩,hi,he⟩ := List.mem_map.mp hl.1
  change i = id at he
  subst i
  obtain ⟨hd,hw⟩ := List.mem_filter.mp hi
  cases g with
  | Gvar => contradiction
  | Gfun f =>
    cases f with
    | External => contradiction
    | Internal fn =>
      obtain ⟨t,ht,hb⟩ := h.definition hd
      rw [ht.unique hl] at hb
      exact ⟨fn,hd,hb⟩

/-- The caller can be anywhere in the program and the call anywhere in
    its code, including recursion. Both sides have validated whole bodies. -/
theorem Valid.call {name p obj exe caller before id sg after} {fn : Asm.Function}
    (h : Valid name p obj exe)
    (hd : (caller, Globdef.Gfun (.Internal fn)) ∈ p.prog_defs)
    (hc : fn.fn_code = before ++ .Pcall_s id sg :: after) :
    ∃ s t pc d, ∃ target : Asm.Function,
      Located ⟨name,p,obj,exe⟩ caller s ∧
      CallSite ⟨name,p,obj,exe⟩ s t before id sg pc d ∧
      (id, Globdef.Gfun (.Internal target)) ∈ p.prog_defs ∧
      Body ⟨name,p,obj,exe⟩ t target.fn_code := by
  obtain ⟨s,hl,hb⟩ := h.definition hd
  rw [hc] at hb
  obtain ⟨t,pc,d,site⟩ := hb.call
  obtain ⟨target,ht,hbody⟩ := h.located_body site.target
  exact ⟨s,t,pc,d,target,hl,site,ht,hbody⟩

end LCC.Binary
