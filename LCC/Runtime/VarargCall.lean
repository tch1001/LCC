/-
  Compose register saving, the emitted va_start code and the first va_arg.
  The argument is supplied at the caller's backend-assigned location.
-/
import LCC.Runtime.SaveRegs
import LCC.Runtime.VarargStart

namespace LCC.Runtime.X86.Vararg

open Asm Asmexpand Asmexpandaux

def Position.slot (p : Position) (t : Typ) (reg : mreg) : Slot :=
  ⟨if floating t then 48 + p.fp * 16 else p.gp * 8, preg_of reg, floating t⟩

private theorem gp_map : ∀ i : Fin 6,
    (list_nth_z int_param_regs_elf64 i.val).map
      (fun r => Slot.mk ((i.val : Int) * 8) (preg_of r) false) ∈ gpSlots.map some := by
  decide +kernel

private theorem fp_map : ∀ i : Fin 8,
    (list_nth_z float_param_regs_elf64 i.val).map
      (fun r => Slot.mk (48 + (i.val : Int) * 16) (preg_of r) true) ∈ fpSlots.map some := by
  decide +kernel

theorem Position.fp_mono (p : Position) (ts : List Typ) : p.fp ≤ (p.consume ts).fp := by
  induction ts generalizing p with
  | nil => exact Int.le_refl _
  | cons t ts ih =>
    apply Int.le_trans _ (ih (p.advance t))
    unfold advance
    split <;> split <;> simp only <;> omega

/-- The AL count describes the entire call, while the cursor is computed
    from its fixed prefix. A floating-point argument passed in a register
    forces the SIMD bank to be saved even if the prefix has no such argument. -/
theorem assigned_slot {p : Position} (hp : p.Valid) (t : Typ) (rest : List Typ) (reg : mreg)
    (hreg : p.reg t = some reg) :
    p.slot t reg ∈ slots ((p.consume (t::rest)).fp != 0) := by
  cases hf : floating t
  · simp only [Position.reg, hf, Bool.false_eq_true, if_false] at hreg
    have hlt : p.gp < 6 := (list_nth_z_range hreg).2
    have h0 := hp.1
    have hm := gp_map ⟨p.gp.toNat, by omega⟩
    simp only [Int.toNat_of_nonneg h0, hreg, Option.map_some, List.mem_map,
      Option.some.injEq, exists_eq_right] at hm
    simp only [Position.slot, hf, Bool.false_eq_true, if_false, slots]
    split
    · exact List.mem_append_left _ hm
    · exact hm
  · simp only [Position.reg, hf, if_true] at hreg
    have hlt : p.fp < 8 := (list_nth_z_range hreg).2
    have h0 := hp.2.2.1
    have hm := fp_map ⟨p.fp.toNat, by omega⟩
    simp only [Int.toNat_of_nonneg h0, hreg, Option.map_some, List.mem_map,
      Option.some.injEq, exists_eq_right] at hm
    have hn : (p.consume (t::rest)).fp ≠ 0 := by
      change ((p.advance t).consume rest).fp ≠ 0
      have h := (p.advance t).fp_mono rest
      have h' : (p.advance t).fp = p.fp+1 := by simp [Position.advance, hf, hlt]
      omega
    simp only [Position.slot, hf, if_true, slots, bne_iff_ne, if_pos hn]
    exact List.mem_append_right _ hm

/-- Every byte of the first interval lies outside the second. -/
def Apart (a : Address) (n : Int) (b : Address) (size : Int) : Prop :=
  a.b ≠ b.b ∨ a.off + n ≤ b.off ∨ b.off + size ≤ a.off

theorem Apart.swap {a b : Address} {n size : Int} (h : Apart a n b size) :
    Apart b size a n := by
  rcases h with h | h | h
  · exact .inl (Ne.symm h)
  · exact .inr (.inr h)
  · exact .inr (.inl h)

theorem Apart.out {a b : Address} {n size i : Int} (h : Apart a n b size)
    (lo : a.off ≤ i) (hi : i < a.off+n) : b.outside size a.b i := by
  rcases h with h | h | h
  · exact .inl h
  · exact .inr (.inl (by omega))
  · exact .inr (.inr (by omega))

private theorem outside_saved {a : Address} {m m' : Mem} {vectors : Bool}
    (h : Mem.unchanged_on (untouched (slots vectors) a) m m') :
    Mem.unchanged_on (a.outside 176) m m' := by
  refine Mem.unchanged_on_implies _ _ _ _ h ?_
  intro b i hi _ s hs
  obtain ⟨hlo,hhi,_⟩ := (slots_valid vectors).1 s hs
  rcases hi with hi | hi | hi
  · exact .inl hi
  · exact .inr (.inl (by omega))
  · exact .inr (.inr (by omega))

private theorem available_after {ap save : Address} {m m' : Mem}
    (h : Available ap m) (hs : Apart ap 24 save 176)
    (hu : Mem.unchanged_on (save.outside 176) m m') : Available ap m' := by
  have keep (c : MemoryChunk) (i : Int) (lo : 0 ≤ i) (hi : i + size_chunk c ≤ 24)
      (hv : Mem.valid_access m c ap.b (ap.off+i) .Writable) :
      Mem.valid_access m' c ap.b (ap.off+i) .Writable := by
    refine ⟨?_,hv.2⟩
    intro j hj
    exact Mem.perm_unchanged_on hu (hs.out (by omega) (by omega)) (hv.1 _ hj)
  exact ⟨h.fit,⟨keep _ 0 (by decide) (by decide) h.write.1,
    keep _ 4 (by decide) (by decide) h.write.2.1,
    keep _ 8 (by decide) (by decide) h.write.2.2⟩,
    keep _ 16 (by decide) (by decide) h.last⟩

/-- Scalar register values in LCC's typed register representation. -/
def Compatible : Kind → Val → Prop
  | .int32, .Vint _ | .int64, .Vlong _ | .int64, .Vptr .. | .float64, .Vfloat _
  | .composite, .Vptr .. => True
  | _, _ => False

def Position.stackArg (p : Position) (a : Areas) : Address :=
  ⟨a.stack.b, a.stack.off + p.words * 4⟩

/-- The caller supplies a value of the declared scalar kind in its register
    or stack slot. A spilled slot must survive the callee's two write areas. -/
def Incoming (a : Areas) (p : Position) (k : Kind) (r : regset) (m : Mem) (v : Val) : Prop :=
  Compatible k v ∧
  match p.reg k.ty with
  | some reg => r (preg_of reg) = v
  | none =>
    (p.stackArg a).fits 8 ∧ Apart (p.stackArg a) 8 a.ap 24 ∧
    Apart (p.stackArg a) 8 a.save 176 ∧
    Mem.loadv k.chunk m (a.stack.ptr (p.words * 4)) = some v ∧
    (k = .int32 → ∃ w, Mem.loadv .Mint64 m (a.stack.ptr (p.words * 4)) = some w)

private theorem stack_kept {a : Areas} {p : Position} {m m' : Mem} {other : Address}
    {n : Int} (hf : (p.stackArg a).fits 8) (ha : Apart (p.stackArg a) 8 other n)
    (hu : Mem.unchanged_on (other.outside n) m m')
    (c : MemoryChunk) (v : Val)
    (h : Mem.loadv c m (a.stack.ptr (p.words * 4)) = some v) :
    Mem.loadv c m' (a.stack.ptr (p.words * 4)) = some v := by
  have hsize : 0 + size_chunk c ≤ 8 := by cases c <;> decide
  have he : a.stack.ptr (p.words * 4) = (p.stackArg a).ptr 0 := by
    simp [Address.ptr,Position.stackArg]
  rw [he,Address.load hf _ _ _ (by decide) hsize] at h ⊢
  exact Mem.load_unchanged_on hu (fun _ lo hi => ha.out (by omega) (by omega)) h

theorem argument_after_start {a : Areas} {p : Position} {r : regset} {k : Kind} {v : Val}
    {m m₁ m₂ : Mem} (hp : p.Valid) (rest : List Typ) (ha : Incoming a p k r m v)
    (hd : Apart a.ap 24 a.save 176)
    (hs : SaveArea a.save m₁)
    (hr : ∀ s ∈ slots ((p.consume (k.ty::rest)).fp != 0), s.recorded a.save r m₁)
    (hu : Mem.unchanged_on (a.save.outside 176) m m₁)
    (hc : Mem.unchanged_on (a.ap.outside 24) m₁ m₂) :
    Argument a p k m₂ v := by
  obtain ⟨ht,harg⟩ := ha
  unfold Argument
  cases he : p.reg k.ty with
  | some reg =>
    rw [he] at harg
    let s := p.slot k.ty reg
    have hval : r s.reg = v := harg
    have heq : s.chunk r = k.chunk := by
      unfold Slot.chunk
      rw [hval]
      cases k <;> cases v <;> first | rfl | contradiction
    have hin := assigned_slot hp k.ty rest reg he
    have hrec := hr _ hin
    change Mem.load (s.chunk r) m₁ a.save.b (a.save.off + s.off) = some (r s.reg) at hrec
    rw [heq,hval] at hrec
    have hpos : s.placed := (slots_valid _).1 _ hin
    have hsize : s.off + size_chunk k.chunk ≤ 176 := by
      rw [← heq]
      have := hpos.2.1
      have := s.size r
      omega
    have hlo := hpos.1
    change Mem.loadv k.chunk m₂ (a.save.ptr s.off) = some v
    rw [Address.load hs.fit _ _ _ hlo hsize]
    exact Mem.load_unchanged_on hc (fun _ lo hi => hd.swap.out (by omega) (by omega)) hrec
  | none =>
    rw [he] at harg
    obtain ⟨hfit,hap,hsv,hload,hwide⟩ := harg
    refine ⟨stack_kept hfit hap hc _ _ (stack_kept hfit hsv hu _ _ hload),?_⟩
    intro hi
    obtain ⟨w,hw⟩ := hwide hi
    exact ⟨w,stack_kept hfit hap hc _ _ (stack_kept hfit hsv hu _ _ hw)⟩

/-- Local composition for the first variadic argument. The two register
    maps are the values at the save helper and at the later va_start site.
    Both share the memory threaded through the three executable fragments.
    No hypothesis about saved contents or an initialized cursor is needed. -/
theorem first_fetch (ge : Asm.genv) (s : Emitter) (m : Mem) (r rs : regset)
    (ap sp : Address) (a : Areas) (p : Position) (k : Kind) (rest : List Typ) (v : Val)
    (ha : a = areas ap sp s.current_function_stacksize)
    (hp : p = start.consume (proj_sig_args s.current_function.fn_sig))
    (hvar : s.current_function.fn_sig.sig_cc.cc_vararg.isSome = true)
    (h1 : offset_in_range (overflowDisp p s.current_function_stacksize) = true)
    (h2 : offset_in_range (saveDisp s.current_function_stacksize) = true)
    (h10 : r (.IR .R10) = a.save.ptr 0)
    (hal : r (.IR .RAX) = .Vint (I32.repr (p.consume (k.ty::rest)).fp))
    (hrdx : rs (.IR .RDX) = ap.ptr 0) (hrsp : rs (.IR .RSP) = sp.ptr 0)
    (hs : SaveArea a.save m) (hw : Available ap m) (hd : Apart a.ap 24 a.save 176)
    (hin : Incoming a p k r m v) :
    ∃ m₁ m₂ m₃ code rs',
      saveRegs r m = some m₁ ∧
      (expand_builtin_va_start_elf64 .RDX).run s = .ok ((), { s with
        current_code := code.reverse ++ s.current_code }) ∧
      straight ge s.current_function code rs m₁ = .Next rs' m₂ ∧
      fetch k (ap.ptr 0) m₂ = some (v,m₃) ∧
      Updated a (p.advance k.ty) m₂ m₃ ∧
      Mem.unchanged_on (fun b i => a.ap.outside 24 b i ∧ a.save.outside 176 b i) m m₃ := by
  have hpv : p.Valid := by rw [hp]; exact start_valid.consume _
  have hcount := hpv.consume (k.ty::rest)
  obtain ⟨m₁,hsave,hs₁,hslots,hu⟩ := save_correct _ r m _ hs h10 hal
    ⟨hcount.2.2.1,hcount.2.2.2.1⟩
  have hu₁ := outside_saved hu
  subst a
  have hw₁ := available_after hw hd hu₁
  obtain ⟨code,rs',m₂,hcode,hrun,_,⟨hcursor,hu₂⟩,_⟩ :=
    expanded_start_correct ge s rs m₁ ap sp p hp hvar h1 h2 hw₁ hrdx hrsp
  have harg := argument_after_start hpv rest hin hd hs₁ hslots hu₁ hu₂
  obtain ⟨m₃,hfetch,hupdated⟩ := fetch_correct hpv hcursor k v harg
  refine ⟨m₁,m₂,m₃,code,rs',hsave,hcode,hrun,hfetch,hupdated,?_⟩
  exact Mem.unchanged_on_trans
    (Mem.unchanged_on_implies _ _ _ _ hu₁ (fun _ _ h _ => h.2))
    (Mem.unchanged_on_implies _ _ _ _ (Mem.unchanged_on_trans hu₂ hupdated.2)
      (fun _ _ h _ => h.1))

end LCC.Runtime.X86.Vararg
