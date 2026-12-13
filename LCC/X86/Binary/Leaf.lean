/- Inverting an accepted code stream for the ordinary LCC constant-return
   frame. This theorem is parametric in the result and both ELF files. -/
import LCC.X86.Binary.Validate

namespace LCC.Binary
open Asm Elf

def constantMain (n : LCC.Int32) : Asm.code :=
  [.Psubq_ri .RSP 8, .Pcfi_adjust 8, .Pleaq .RAX (.Addrmode (some .RSP) none (.inl 16)),
   .Pmovq_mr (.Addrmode (some .RSP) none (.inl 0)) .RAX, .Pmovl_ri .RAX n,
   .Paddq_ri .RSP 8, .Pret]

/-- Exact bytes of the body, including the 32-bit little-endian immediate. -/
def leafBytes (n : LCC.Int32) : Bytes :=
  [0x48,0x83,0xec,8] ++ [0x48,0x8d,0x44,0x24,16] ++ [0x48,0x89,0x04,0x24] ++
  [0xb8] ++ digits 4 n.toNat ++ [0x48,0x83,0xc4,8] ++ [0xc3]

@[simp] theorem leafBytes_length (n) : (leafBytes n).length = 23 := by
  simp [leafBytes]

/-- No alternative bytes can satisfy the encoding relation for this list. -/
inductive Exact : Asm.code → Bytes → Prop
  | nil : Exact [] []
  | cons {i c xs ys}
      (head : ∀ {u s marks pc f}, Encoded u s marks pc i f → f = ⟨xs,xs,[]⟩)
      (tail : Exact c ys) : Exact (i::c) (xs++ys)

theorem Exact.bytes {u s marks c xs pc b}
    (code : Exact c xs) (h : Stream u s marks pc c b) :
    b.obj = xs ∧ b.exe = xs ∧ b.rels = [] := by
  induction code generalizing pc b with
  | nil => cases h; exact ⟨rfl,rfl,rfl⟩
  | cons hd _ ih =>
    cases h with
    | cons hf hb =>
      obtain ⟨ho,he,hr⟩ := ih hb
      simp [prepend, hd hf, ho, he, hr]

theorem constantMain_exact (n : LCC.Int32) : Exact (constantMain n) (leafBytes n) := by
  unfold constantMain leafBytes
  refine .cons (xs := [0x48,0x83,0xec,8]) ?_
    (.cons (xs := []) ?_
    (.cons (xs := [0x48,0x8d,0x44,0x24,16]) ?_
    (.cons (xs := [0x48,0x89,0x04,0x24]) ?_
    (.cons (xs := [0xb8] ++ digits 4 n.toNat) ?_
    (.cons (xs := [0x48,0x83,0xc4,8]) ?_ (.cons (xs := [0xc3]) ?_ .nil))))))
  all_goals
    intro _ _ _ _ _ h
    cases h with
    | plain hp => cases hp <;> first | rfl | (rename_i hm; cases hm; rfl)
    | branch form | global form | rip form => cases form

theorem Body.constant_bytes {u s n}
    (h : Body u s (constantMain n)) :
    s.obj.bytes u.obj = leafBytes n ∧ s.exe.bytes u.exe = leafBytes n ∧
    Relocations u.obj s.obj [] := by
  obtain ⟨_,rs,_,hr,hs⟩ := h
  obtain ⟨ho,he,hz⟩ := (constantMain_exact n).bytes hs
  change rs = [] at hz
  exact ⟨ho,he,hz ▸ hr⟩

theorem Valid.constant {name p obj exe n} {fn : Asm.Function}
    (h : Valid name p obj exe)
    (hd : (p.prog_main, Globdef.Gfun (.Internal fn)) ∈ p.prog_defs)
    (hc : fn.fn_code = constantMain n) :
    ∃ s, Located ⟨name,p,obj,exe⟩ p.prog_main s ∧
      s.obj.bytes obj = leafBytes n ∧ s.exe.bytes exe = leafBytes n ∧
      Relocations obj s.obj [] := by
  rcases h.covers _ hd with ⟨_,he⟩ | ⟨_,_,he,_⟩ | ⟨f,s,he,hl,hb,_⟩
  · cases he
  · cases he
  · injection he with h'
    injection h' with h''
    subst f
    rw [hc] at hb
    exact ⟨s,hl,hb.constant_bytes⟩

theorem Valid.constant_symbol {name p obj exe n b} {fn : Asm.Function}
    (h : Valid name p obj exe)
    (hs : Genv.find_symbol (Genv.globalenv p) p.prog_main = some b)
    (hf : Genv.find_funct_ptr (Genv.globalenv p) b = some (.Internal fn))
    (hc : fn.fn_code = constantMain n) :
    ∃ s, Located ⟨name,p,obj,exe⟩ p.prog_main s ∧
      s.obj.bytes obj = leafBytes n ∧ s.exe.bytes exe = leafBytes n ∧
      Relocations obj s.obj [] :=
  h.constant (in_prog_defmap ((Genv.find_def_symbol p).mpr
    ⟨b,hs,Genv.find_funct_ptr_iff.mp hf⟩)) hc

end LCC.Binary
