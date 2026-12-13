/- A byte-execution consequence of the ELF validation theorem. -/
import LCC.X86.Binary.Machine

namespace LCC.Binary.Machine

private theorem run_cons {s t : State} (h : step s = some t) (n : Nat) :
    run (n+1) s = run n t := by rw [run,h]; rfl

/-- Execution includes the actual stack scratch write. In particular the
    final memory is not required to equal the incoming memory. -/
theorem run_leaf {m p sp ra} {n : LCC.Int32}
    (code : Holds m p (leafBytes n)) (stk : Holds m sp (digits 8 ra))
    (lo : 8 ≤ sp) (hi : sp+8 < 2^64) (addr : ra < 2^64)
    (sep : Apart (sp-8) 8 p 23) (a : Nat) :
    run 6 ⟨p,sp,a,m⟩ = some ⟨ra,sp+8,n.toNat,store m (sp-8) (sp+8)⟩ := by
  let m' := store m (sp-8) (sp+8)
  have code' : Holds m' p (leafBytes n) := code.disjoint (by simpa using sep)
  have stk' : Holds m' sp (digits 8 ra) := stk.disjoint (.inl (by omega))
  obtain ⟨first, _⟩ := code.split
  obtain ⟨first, _⟩ := first.split
  obtain ⟨first, _⟩ := first.split
  obtain ⟨first, _⟩ := first.split
  obtain ⟨first, sto⟩ := first.split
  obtain ⟨sub,lea⟩ := first.split
  obtain ⟨last, re⟩ := code'.split
  obtain ⟨last, add⟩ := last.split
  rw [List.append_assoc] at last
  obtain ⟨_, mov⟩ := last.split
  simp only [List.length_append, List.length_cons, List.length_nil, digits_length,
    Nat.reduceAdd] at lea sto mov add re
  have hl := lea_rax (sp := sp-8) (a := a) lea (by omega)
  rw [show sp - 8 + 16 = sp + 8 by omega] at hl
  have ha := add_rsp (sp := sp-8) (a := n.toNat) add (by omega)
  rw [show sp - 8 + 8 = sp by omega] at ha
  rw [run_cons (sub_rsp (a := a) sub lo (by omega)) 5, run_cons hl 4,
      run_cons (store_rax (sp := sp-8) (a := sp+8) sto) 3,
      run_cons (mov_eax (sp := sp-8) (a := sp+8) mov) 2,
      run_cons ha 1, run_cons (ret (a := n.toNat) re stk' hi addr) 0]
  rfl

/-- External entry contract. The memory at the function reflects the file,
    including any common PIE load bias. The caller has installed a valid
    return slot and provided scratch space disjoint from the function.
    There is no premise about successful execution or the result. -/
structure Entry (exe : ByteArray) (s : Elf.Symbol) (bias sp ra : Nat) (m : Mem) : Prop where
  bytes : ∀ a, m a < 256
  loaded : ∀ i < s.size, m (bias+s.addr+i) = byte exe (s.off exe+i)
  codeRange : bias+s.addr+s.size ≤ 2^64
  returnSlot : Holds m sp (digits 8 ra)
  scratch : 8 ≤ sp
  stackRange : sp+8 < 2^64
  address : ra < 2^64
  separate : Apart (sp-8) 16 (bias+s.addr) s.size

theorem Entry.holds {exe s bias sp ra m} (h : Entry exe s bias sp ra m) :
    Holds m (bias+s.addr) (s.bytes exe) := by
  unfold Holds Elf.Symbol.bytes
  rw [slice_length]
  apply List.map_congr_left
  exact fun i hi => h.loaded i (List.mem_range.mp hi)

/-- From acceptance and the ordinary global-environment lookup premises
    used by Asm semantics to a byte-level return in six instructions. -/
theorem validated_return {name p obj exe n b} {fn : Asm.Function}
    (ok : validate name p obj exe = true)
    (hs : Genv.find_symbol (Genv.globalenv p) p.prog_main = some b)
    (hf : Genv.find_funct_ptr (Genv.globalenv p) b = some (.Internal fn))
    (hc : fn.fn_code = constantMain n) :
    ∃ s, Located ⟨name,p,obj,exe⟩ p.prog_main s ∧
      Elf.Relocations obj s.obj [] ∧ s.obj.bytes obj = leafBytes n ∧
      s.exe.bytes exe = leafBytes n ∧
      ∀ bias sp ra m a, Entry exe s.exe bias sp ra m →
        run 6 ⟨bias+s.exe.addr,sp,a,m⟩ =
          some ⟨ra,sp+8,n.toNat,store m (sp-8) (sp+8)⟩ := by
  obtain ⟨s,hl,ho,he,hr⟩ := (validate_sound ok).constant_symbol hs hf hc
  refine ⟨s,hl,hr,ho,he,?_⟩
  intro bias sp ra m a entry
  have body := entry.holds
  rw [he] at body
  have size := congrArg List.length he
  simp only [Elf.Symbol.bytes, slice_length, leafBytes_length] at size
  have sep := entry.separate
  rw [size] at sep
  exact run_leaf body entry.returnSlot entry.scratch entry.stackRange entry.address
    (by unfold Apart at *; omega) a

/-- Materialize just the selected file extent plus a caller return slot.
    This is a witness for the entry contract, not an ELF process loader. -/
def image (exe : ByteArray) (s : Elf.Symbol) (bias sp ra : Nat) : Mem :=
  store (fun a =>
    if bias+s.addr ≤ a ∧ a < bias+s.addr+s.size then
      byte exe (s.off exe + (a - (bias+s.addr)))
    else 0) sp ra

private theorem digits_bound {k v x : Nat} (h : x ∈ digits k v) : x < 256 := by
  induction k generalizing v with
  | zero => simp [digits] at h
  | succ k ih =>
    rw [digits, List.mem_cons] at h
    rcases h with rfl | h
    · omega
    exact ih h

theorem image_entry {exe} {s : Elf.Symbol} {bias sp ra : Nat}
    (codeRange : bias + s.addr + s.size ≤ 2^64)
    (lo : 8 ≤ sp) (hi : sp+8 < 2^64) (addr : ra < 2^64)
    (sep : Apart (sp-8) 16 (bias+s.addr) s.size) :
    Entry exe s bias sp ra (image exe s bias sp ra) := by
  refine ⟨?_,?_,codeRange,store_read ..,lo,hi,addr,sep⟩
  · intro a
    unfold image store
    split
    · cases he : (digits 8 ra)[a-sp]? with
      | none => decide
      | some x => exact digits_bound (List.mem_iff_getElem?.mpr ⟨_,he⟩)
    · dsimp only
      split
      · unfold byte
        split
        · exact UInt8.toNat_lt _
        · decide
      · decide
  · intro i hi
    have no : ¬ (sp ≤ bias+s.addr+i ∧ bias+s.addr+i < sp+8) := by
      unfold Apart at sep; omega
    simp [image, store, no, hi]

end LCC.Binary.Machine
