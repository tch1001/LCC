/- PC32 references into public, file-backed integer objects. -/
import LCC.X86.Binary.Call

namespace LCC.Binary
open Elf Machine

theorem DataAt.variable {u id s} (h : DataAt u id s) :
    ∃ v, (id, Globdef.Gvar v) ∈ u.program.prog_defs := by
  obtain ⟨⟨j,g⟩,hg,he⟩ := List.mem_map.mp h.1
  change j = id at he
  subst j
  obtain ⟨hd,hw⟩ := List.mem_filter.mp hg
  cases g with
  | Gfun => contradiction
  | Gvar v => exact ⟨v,hd⟩

theorem Valid.data {name p obj exe id s} (v : Valid name p obj exe)
    (h : DataAt ⟨name,p,obj,exe⟩ id s) :
    ∃ g, (id, Globdef.Gvar g) ∈ p.prog_defs ∧ Initialized ⟨name,p,obj,exe⟩ g s := by
  obtain ⟨g,hg⟩ := h.variable
  obtain ⟨s',hs,hi⟩ := v.variable hg
  rw [hs.unique h] at hi
  exact ⟨g,hg,hi⟩

theorem Initialized.size {u v s} (h : Initialized u v s) :
    init_data_list_size v.gvar_init = (s.obj.size : Int) ∧ s.obj.size = s.exe.size := by
  have a := h.2.2.1.size
  have b := congrArg List.length h.2.2.2
  simp only [Symbol.bytes,slice_length] at a b
  exact ⟨a,b⟩

theorem Initialized.bytes {u v s id} (h : Initialized u v s) (hd : DataAt u id s)
    (i : Nat) (hi : i < s.obj.size) :
    ∃ (o : s.obj.off u.obj+i < u.obj.size) (e : s.exe.off u.exe+i < u.exe.size),
      u.obj[s.obj.off u.obj+i]'o = u.exe[s.exe.off u.exe+i]'e := by
  obtain ⟨_,_,ho,he,_,_⟩ := hd
  have hobj := ho.2.2.2.2.2.2.2.2
  have hexe := he.2.2.2.2.2.2.2.2
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,ofit⟩ := hobj
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,efit⟩ := hexe
  have hlen : i < (s.obj.bytes u.obj).length := by simpa [Symbol.bytes] using hi
  obtain ⟨o,oeq⟩ := slice_get ofit (show slice u.obj _ _ = s.obj.bytes u.obj from rfl) i hlen
  obtain ⟨e,eeq⟩ := slice_get efit h.2.2.2.symm i hlen
  exact ⟨o,e,UInt8.toNat_inj.mp (oeq.trans eeq.symm)⟩

structure RipSite (u : Input) (s t : Location) (before : Asm.code)
    (i : Asm.Instruction) (id : Ident) (offset size pc : Nat) (op d : Bytes) : Prop where
  instruction : Site u s before i pc
    ⟨op ++ [0,0,0,0],op ++ d,[dataReloc (s.obj.addr+pc+op.length) t.obj.index offset]⟩
  target : DataAt u id t
  table : s.obj.table = t.obj.table
  range : offset + size ≤ t.exe.size
  width : d.length = 4
  reach : (s.exe.addr : Int) + pc + op.length + 4 + signed d = (t.exe.addr : Int) + offset

theorem Body.rip {u s before i after id offset size op}
    (h : Body u s (before ++ i :: after)) (r : Rip i id offset size op) :
    ∃ t pc d, RipSite u s t before i id offset size pc op d := by
  obtain ⟨pc,f,hf⟩ := h.site
  obtain ⟨_,_,_,_,he⟩ := hf.position
  cases he with
  | plain hp => cases r <;> cases hp <;> rename_i hm <;> cases hm
  | branch form | global form => cases r <;> cases form
  | resolved => cases r
  | rip form target table range width reach =>
    cases form <;> cases r <;> exact ⟨_,pc,_,hf,target,table,range,width,reach⟩

/-- A successful reference has both a PC32 object row and a decoded
    effective address inside the checked linked object (or a one-past
    address for LEA, whose access size is zero). -/
theorem RipSite.address {u s t before i id offset size pc op d}
    (site : RipSite u s t before i id offset size pc op d) :
    RawRow u.obj s.obj (dataReloc (s.obj.addr+pc+op.length) t.obj.index offset) ∧
    ∀ bias m, Loaded u.exe s.exe bias m →
      let P := bias+s.exe.addr+pc+op.length
      (P : Int) + 4 + signed (fetch m P 4) = (bias : Int) + t.exe.addr + offset := by
  refine ⟨site.instruction.raw _ (by simp),?_⟩
  intro bias m hm
  have hd := (site.instruction.loaded hm).split.2
  unfold Holds at hd
  rw [site.width] at hd
  have reach := site.reach
  dsimp only
  rw [hd]
  omega

theorem Valid.rip {name p obj exe caller before i after id offset size op} {fn : Asm.Function}
    (h : Valid name p obj exe)
    (hd : (caller, Globdef.Gfun (.Internal fn)) ∈ p.prog_defs)
    (hc : fn.fn_code = before ++ i :: after) (r : Rip i id offset size op) :
    ∃ s t pc d v, Located ⟨name,p,obj,exe⟩ caller s ∧
      RipSite ⟨name,p,obj,exe⟩ s t before i id offset size pc op d ∧
      (id, Globdef.Gvar v) ∈ p.prog_defs ∧ Initialized ⟨name,p,obj,exe⟩ v t := by
  obtain ⟨s,hl,hb⟩ := h.definition hd
  rw [hc] at hb
  obtain ⟨t,pc,d,site⟩ := hb.rip r
  obtain ⟨v,hg,hi⟩ := h.data site.target
  exact ⟨s,t,pc,d,v,hl,site,hg,hi⟩

end LCC.Binary
