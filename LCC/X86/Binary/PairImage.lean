/- Non-vacuity of the two-symbol entry model. Construct the actual memory
   from both file ranges and the caller slot, under ordinary layout bounds. -/
import LCC.X86.Binary.Caller

namespace LCC.Binary

theorem Valid.separated {name p obj exe i j s t}
    (v : Valid name p obj exe)
    (hs : Located ⟨name,p,obj,exe⟩ i s) (ht : Located ⟨name,p,obj,exe⟩ j t)
    (ne : i ≠ j) : Separated ⟨name,p,obj,exe⟩ s t := by
  obtain ⟨fn,hd,_⟩ := v.located_body hs
  rcases v.covers _ hd with ⟨_,he⟩ | ⟨_,_,he,_⟩ | ⟨_,a,_,ha,_,sep⟩
  · cases he
  · cases he
  rw [← ha.unique hs]
  exact sep j t ht (Ne.symm ne)

namespace Machine

def pairImage (exe : ByteArray) (s t : Elf.Symbol) (bias sp ra : Nat) : Mem :=
  fun a =>
    if bias+t.addr ≤ a ∧ a < bias+t.addr+t.size then
      byte exe (t.off exe+(a-(bias+t.addr)))
    else image exe s bias sp ra a

theorem pairImage_entry {exe} {s t : Elf.Symbol} {bias sp ra : Nat}
    (symbols : Apart s.addr s.size t.addr t.size)
    (codeRange : bias+s.addr+s.size ≤ 2^64)
    (targetRange : bias+t.addr+t.size ≤ 2^64)
    (lo : 24 ≤ sp) (hi : sp+8 < 2^64) (addr : ra < 2^64)
    (sc : Apart (sp-24) 32 (bias+s.addr) s.size)
    (st : Apart (sp-24) 32 (bias+t.addr) t.size) :
    CallerEntry exe s t bias sp ra (pairImage exe s t bias sp ra) := by
  have old := image_entry (exe := exe) codeRange (by omega) hi addr
    (by unfold Apart at *; omega)
  refine ⟨⟨?_,?_,codeRange,?_,old.scratch,hi,addr,?_⟩,?_,targetRange,lo,sc,st⟩
  · intro a
    unfold pairImage
    split
    · unfold byte
      split
      · exact UInt8.toNat_lt _
      · decide
    · exact old.bytes a
  · intro i h
    have no : ¬(bias+t.addr ≤ bias+s.addr+i ∧ bias+s.addr+i < bias+t.addr+t.size) :=
      by unfold Apart at symbols; omega
    simpa only [pairImage,if_neg no] using old.loaded i h
  · unfold Holds
    refine Eq.trans ?_ old.returnSlot
    apply List.map_congr_left
    intro i h
    have bound := List.mem_range.mp h
    rw [digits_length] at bound
    have no : ¬(bias+t.addr ≤ sp+i ∧ sp+i < bias+t.addr+t.size) :=
      by unfold Apart at st; omega
    simp only [pairImage,if_neg no]
  · unfold Apart at *; omega
  · intro i h
    simp [pairImage,h]

/-- The stronger two-function scope needs only numeric layout conditions
    when run in the constructed file-backed memory. -/
def PairReturns (exe : ByteArray) (s t : Elf.Symbol) (n : LCC.Int32) : Prop :=
  ∀ (bias sp ra a : Nat),
    bias+s.addr+s.size ≤ 2^64 → bias+t.addr+t.size ≤ 2^64 →
    24 ≤ sp → sp+8 < 2^64 → ra < 2^64 →
    Apart (sp-24) 32 (bias+s.addr) s.size →
    Apart (sp-24) 32 (bias+t.addr) t.size →
    let m := pairImage exe s t bias sp ra
    run 13 ⟨bias+s.addr,sp,a,m⟩ = some ⟨ra,sp+8,n.toNat,afterCall m sp (bias+s.addr+18)⟩

end Machine
end LCC.Binary
