/- Both forms of direct tail jumps used by x86-64 ELF assemblers.
   Validate the displacement in both files for a resolved jump, or check
   the actual PLT32 row if relocation is deferred to the linker. -/
import LCC.X86.Binary.Jump

namespace LCC.Binary
open Machine Elf

structure TailSite (u : Input) (s t : Location) (before : Asm.code)
    (id : Ident) (sg : Signature) (pc op : Nat) (d : Bytes) : Prop where
  target : Located u id t
  form : TailForm op d.length
  reaches : (s.exe.addr : Int) + pc + 1 + d.length + signed d = t.exe.addr
  object :
    (op = 0xe9 ∧ s.obj.table = t.obj.table ∧
      Site u s before (.Pjmp_s id sg) pc
        ⟨[op,0,0,0,0],op :: d,[direct (s.obj.addr+pc+1) t.obj.index]⟩) ∨
    (s.obj.sec = t.obj.sec ∧
      (s.obj.addr : Int) + pc + 1 + d.length + signed d = t.obj.addr ∧
      Site u s before (.Pjmp_s id sg) pc ⟨op :: d,op :: d,[]⟩)

theorem Body.tail {u s before id sg after}
    (h : Body u s (before ++ .Pjmp_s id sg :: after)) :
    ∃ t pc op d, TailSite u s t before id sg pc op d := by
  obtain ⟨pc,f,hf⟩ := h.site
  obtain ⟨ms,_,_,_,he⟩ := hf.position
  cases he with
  | plain hp => cases hp
  | branch form | rip form => cases form
  | global form ht tab width reach =>
    cases form
    exact ⟨_,pc,0xe9,_,ht,.inr ⟨rfl,width⟩,by omega,.inl ⟨rfl,tab,hf⟩⟩
  | resolved form ht sec obj linked =>
    exact ⟨_,pc,_,_,ht,form,linked,.inr ⟨sec,obj,hf⟩⟩

/-- A direct tail jump has the same opcode and signed displacement
    semantics as a local JMP. No flags are read and no return is pushed. -/
theorem TailSite.next {u s t before id sg pc op d m bias}
    (h : TailSite u s t before id sg pc op d)
    (loaded : Loaded u.exe s.exe bias m) (flags : Flags) :
    jumpPC m (bias+s.exe.addr+pc) flags = some ((bias+t.exe.addr : Nat) : Int) := by
  have code : Holds m (bias+s.exe.addr+pc) ([op] ++ d) := by
    rcases h.object with ⟨_,_,site⟩ | ⟨_,_,site⟩ <;> exact site.loaded loaded
  have form : Branch (.Pjmp_l id) id [op] d.length := by
    rcases h.form with ⟨rfl,hw⟩ | ⟨rfl,hw⟩
    · rw [hw]; exact .j8
    · rw [hw]; exact .j32
  let rs : Asm.regset := fun r => match r with
    | .CR f => .Vint (flagValue (flags f))
    | _ => .Vundef
  have corr : Correspond flags rs := fun _ => rfl
  obtain ⟨b,hb,he⟩ := decode_jump form rfl code corr
  change some true = some b at hb
  cases hb
  rw [he]
  have reach := h.reaches
  simp only [if_true,List.length_cons,List.length_nil]
  congr 1
  omega

theorem Valid.tail {name p obj exe caller before id sg after} {fn : Asm.Function}
    (h : Valid name p obj exe)
    (hd : (caller, Globdef.Gfun (.Internal fn)) ∈ p.prog_defs)
    (hc : fn.fn_code = before ++ .Pjmp_s id sg :: after) :
    ∃ s t pc op d, ∃ target : Asm.Function,
      Located ⟨name,p,obj,exe⟩ caller s ∧
      TailSite ⟨name,p,obj,exe⟩ s t before id sg pc op d ∧
      (id, Globdef.Gfun (.Internal target)) ∈ p.prog_defs ∧
      Body ⟨name,p,obj,exe⟩ t target.fn_code ∧
      ∀ bias m flags, Loaded exe s.exe bias m →
        jumpPC m (bias+s.exe.addr+pc) flags = some ((bias+t.exe.addr : Nat) : Int) := by
  obtain ⟨s,hl,hb⟩ := h.definition hd
  rw [hc] at hb
  obtain ⟨t,pc,op,d,site⟩ := hb.tail
  obtain ⟨target,ht,hbody⟩ := h.located_body site.target
  exact ⟨s,t,pc,op,d,target,hl,site,ht,hbody,fun _ _ fl hmem => site.next hmem fl⟩

end LCC.Binary
