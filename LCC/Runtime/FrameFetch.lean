/-
  Mixed variadic arguments, starting at the function entry stack pointer
  and actual scalar arguments. The caller grants one writable stack range.
-/
import LCC.Runtime.SaveFrame
import LCC.Runtime.Sequence

namespace LCC.Runtime.X86.Vararg

open Asm Asmexpand Asmexpandaux

/-- A va_list local in the original frame, disjoint from the link slot. -/
structure LocalCursor (ap sp : Address) (sz : Int) (link : Ptrofs) : Prop where
  block : ap.b = sp.b
  low : sp.off ≤ ap.off
  high : ap.off + 24 ≤ sp.off + (sz - 8)
  aligned : ap.off % 8 = 0
  link_disjoint : Apart ap 24 (linkAddress sp link) 8

def frameOutside (sp : Address) (sz : Int) (link : Ptrofs) (b : Block) (i : Int) : Prop :=
  preserved sp sz b i ∧ (linkAddress sp link).outside 8 b i

theorem local_available {ap sp : Address} {sz : Int} {link : Ptrofs} {m m₁ : Mem}
    (hd : DirectFrame sz) (hs : StackReady sp sz m) (hl : LocalCursor ap sp sz link)
    (hu : Mem.unchanged_on (frameOutside sp sz link) m m₁) :
    Available ap m₁ ∧ Apart ap 24 (saveAddress sp sz) 176 := by
  have hf := hs.fit
  simp only [Address.fits,slotBelow,fullSize] at hf
  have hb := (save_bounds hd).2.1
  obtain ⟨hblk,hlo,hhi,ha,hlink⟩ := hl
  have hsave : Apart ap 24 (saveAddress sp sz) 176 :=
    .inr (.inl (by simp only [saveAddress]; omega))
  have hslot : Apart ap 24 (slotBelow sp) 8 :=
    .inr (.inr (by simp only [slotBelow]; omega))
  have hw : Mem.range_perm m₁ ap.b ap.off (ap.off+24) .Cur .Writable := by
    intro i hi
    apply Mem.perm_unchanged_on hu
    · exact ⟨⟨hslot.out hi.1 hi.2,hsave.out hi.1 hi.2⟩,hlink.out hi.1 hi.2⟩
    · rw [hblk]
      apply hs.writable
      unfold fullSize
      omega
  refine ⟨⟨by unfold Address.fits; omega,⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨?_,?_⟩⟩,hsave⟩
  all_goals first
    | (intro i hi; apply hw; simp only [size_chunk] at hi; omega)
    | (simp only [align_chunk,Archi.align_int64]; omega)

private theorem outside_frame {sp : Address} {sz : Int} {link : Ptrofs} {m m₁ : Mem}
    (hd : DirectFrame sz) (hl : LinkFits sz link)
    (hu : Mem.unchanged_on (frameOutside sp sz link) m m₁) :
    Mem.unchanged_on ((slotBelow sp).outside (fullSize sz)) m m₁ := by
  have h₀ : 0 ≤ POfs.unsigned link := (I64.unsigned_range link).1
  have hbound := (save_bounds hd).2.1
  have hlo := (save_bounds hd).1
  have hhi := hl.1
  refine Mem.unchanged_on_implies _ _ _ _ hu ?_
  intro b i h _
  simp only [frameOutside,preserved,Address.outside,linkAddress,slotBelow,saveAddress,
    fullSize] at h ⊢
  rcases h with h | h | h
  · simp [h]
  · exact ⟨⟨.inr (.inl h),.inr (.inl (by omega))⟩,.inr (.inl (by omega))⟩
  · exact ⟨⟨.inr (.inr (by omega)),.inr (.inr (by omega))⟩,.inr (.inr (by omega))⟩

theorem incoming_after_frame {sp ap : Address} {sz : Int} {m m₁ : Mem} {p : Position}
    {k : Kind} {r : regset} {v : Val}
    (hp : p.Valid)
    (hu : Mem.unchanged_on ((slotBelow sp).outside (fullSize sz)) m m₁)
    (hi : Incoming (areas ap sp (fullSize sz)) p k r m v) :
    Incoming (areas ap sp (fullSize sz)) p k r m₁ v := by
  let a := areas ap sp (fullSize sz)
  have hw := hp.2.2.2.2.1
  have ha : Apart (p.stackArg a) 8 (slotBelow sp) (fullSize sz) :=
    .inr (.inr (by simp only [Position.stackArg,a,areas,slotBelow]; omega))
  obtain ⟨ht,harg⟩ := hi
  refine ⟨ht,?_⟩
  cases he : p.reg k.ty with
  | some reg => rw [he] at harg; exact harg
  | none =>
    rw [he] at harg
    obtain ⟨hf,hap,hsv,hload,hwide⟩ := harg
    refine ⟨hf,hap,hsv,stack_kept hf ha hu _ _ hload,?_⟩
    intro hi
    obtain ⟨w,hw⟩ := hwide hi
    exact ⟨w,stack_kept hf ha hu _ _ hw⟩

private theorem small_disp (x : Int) (h₀ : 0 ≤ x) (hi : x ≤ I32.max_signed) :
    offset_in_range (I64.unsigned (I64.repr x)) = true := by
  rw [I64.unsigned_repr _ h₀ (by unfold I32.max_signed at hi; unfold I64.max_unsigned; omega)]
  simp [offset_in_range,hi,I32.min_signed]
  omega

theorem frame_disps {sz : Int} {p : Position} (hd : DirectFrame sz) (hp : p.Valid)
    (h : fullSize sz + p.words * 4 ≤ I32.max_signed) :
    offset_in_range (overflowDisp p (fullSize sz)) = true ∧
    offset_in_range (saveDisp (fullSize sz)) = true := by
  have h₀ := (save_bounds hd).1
  have hw := hp.2.2.2.2.1
  constructor
  · unfold overflowDisp
    rw [show I64.add (I64.repr (fullSize sz)) (I64.repr (p.words * 4)) =
        I64.repr (fullSize sz + p.words * 4) by
      unfold I64.add I64.repr
      rw [BitVec.ofInt_add]]
    exact small_disp _ (by unfold fullSize; omega) h
  · unfold saveDisp
    rw [show I64.sub (I64.repr (fullSize sz)) (I64.repr 192) = I64.repr (saveBase sz) by
      unfold fullSize I64.sub I64.repr
      rw [BitVec.ofInt_add,BitVec.add_sub_cancel]]
    exact small_disp _ h₀ (by unfold fullSize at h; omega)

def afterFrame (s : Emitter) (sz : Int) (code : List Instruction) : Emitter :=
  { s with current_code := code.reverse ++ s.current_code
           current_function_stacksize := fullSize sz }

theorem inputs_after_frame {sp ap : Address} {sz : Int} {m m₁ : Mem} {p : Position}
    {ks : List Kind} {r : regset} {vs : List Val}
    (hp : p.Valid)
    (hu : Mem.unchanged_on ((slotBelow sp).outside (fullSize sz)) m m₁)
    (hi : Inputs (areas ap sp (fullSize sz)) r m p ks vs) :
    Inputs (areas ap sp (fullSize sz)) r m₁ p ks vs := by
  induction hi with
  | nil => exact .nil _
  | cons head _ ih =>
    exact .cons (incoming_after_frame hp hu head) (ih (hp.advance _))

/-- Compose the emitted frame, checked save helper, emitted va_start and
    checked retrievals. At the va_start site RDX is assigned the address of
    the local cursor. This is the only explicit intervening register move.
    Each retrieval uses this same cursor pointer. -/
theorem frame_fetches [InternStringOracle] (s : Emitter) (ge : Asm.genv)
    (r : regset) (m : Mem) (sz : Int) (ra link : Ptrofs) (sp ap : Address)
    (b : Block) (pc : Ptrofs) (p : Position) (ks : List Kind) (rest : List Typ) (vs : List Val)
    (save : Image) (images : Kind → Image) (i64 : Image)
    (hcheck : checkSave save = true) (hfetch : ∀ k ∈ ks, checkFetch k (images k) i64 = true)
    (hp : p = start.consume (proj_sig_args s.current_function.fn_sig))
    (hv : s.current_function.fn_sig.sig_cc.cc_vararg.isSome = true)
    (hd : DirectFrame sz) (hl : LinkFits sz link) (hdisp : fullSize sz + p.words * 4 ≤ I32.max_signed)
    (hs : StackReady sp sz m) (hlocal : LocalCursor ap sp sz link)
    (hr : r (.IR .RSP) = sp.ptr (fullSize sz - 8)) (hpc : r .PC = .Vptr b pc)
    (hal : r (.IR .RAX) = .Vint (I32.repr (p.consume (ks.map Kind.ty ++ rest)).fp))
    (hin : Inputs (areas ap sp (fullSize sz)) r m p ks vs) :
    ∃ code₁ rs m₁ code₂ rs' m₂ m₃,
      (expand_instruction (.Pallocframe sz ra link)).run s = .ok ((),afterFrame s sz code₁) ∧
      runFrame save ge s.current_function r m code₁ = .Next rs m₁ ∧
      (expand_builtin_va_start_elf64 .RDX).run (afterFrame s sz code₁) =
        .ok ((),{ afterFrame s sz code₁ with
          current_code := code₂.reverse ++ (afterFrame s sz code₁).current_code }) ∧
      straight ge s.current_function code₂ (Pregmap.set (.IR .RDX) (ap.ptr 0) rs) m₁ = .Next rs' m₂ ∧
      runMany images i64 (ap.ptr 0) ks m₂ = some (vs,m₃) ∧
      Updated (areas ap sp (fullSize sz)) (p.consume (ks.map Kind.ty)) m₂ m₃ ∧
      Mem.unchanged_on ((slotBelow sp).outside (fullSize sz)) m m₃ := by
  have hpv : p.Valid := by rw [hp]; exact start_valid.consume _
  have hcount := hpv.consume (ks.map Kind.ty ++ rest)
  obtain ⟨code₁,rs,m₁,hem₁,hrun₁,hrsp,_,_,hslots,hu⟩ :=
    prologue_correct s save ge r m sz ra link sp _ b pc hv hcheck hd hl hs hr hal
      ⟨hcount.2.2.1,hcount.2.2.2.1⟩ hpc
  obtain ⟨hw,hapart⟩ := local_available hd hs hlocal hu
  have hu₁ := outside_frame hd hl hu
  have hi := inputs_after_frame hpv hu₁ hin
  obtain ⟨h₁,h₂⟩ := frame_disps hd hpv hdisp
  obtain ⟨code₂,rs',m₂,hem₂,hrun₂,_,⟨hcursor,hu₂⟩,_⟩ :=
    expanded_start_correct ge (afterFrame s sz code₁) (Pregmap.set (.IR .RDX) (ap.ptr 0) rs)
      m₁ ap sp p hp hv h₁ h₂ hw rfl hrsp
  have hfits := (stack_layout hd hs).2.1.fit
  rw [saveAddress_eq ap] at hslots hapart hfits
  obtain ⟨m₃,hex,hup⟩ := sequence_correct images i64 rest hi hfetch hpv hapart hfits hslots
    ⟨hcursor,hu₂⟩
  refine ⟨code₁,rs,m₁,code₂,rs',m₂,m₃,hem₁,hrun₁,hem₂,hrun₂,hex,hup,?_⟩
  apply Mem.unchanged_on_trans hu₁
  refine Mem.unchanged_on_implies _ _ _ _ (Mem.unchanged_on_trans hu₂ hup.2) ?_
  intro b i ho _
  change ap.outside 24 b i
  obtain ⟨hblk,hlo,hhi,_,_⟩ := hlocal
  have hb := (save_bounds hd).2.1
  simp only [Address.outside,slotBelow,fullSize,hblk] at ho ⊢
  rcases ho with ho | ho | ho
  · exact .inl ho
  · exact .inr (.inl (by omega))
  · exact .inr (.inr (by omega))

/-- A first retrieval, allowing arbitrary unused argument types after it. -/
theorem frame_first_fetch [InternStringOracle] (s : Emitter) (ge : Asm.genv)
    (r : regset) (m : Mem) (sz : Int) (ra link : Ptrofs) (sp ap : Address)
    (b : Block) (pc : Ptrofs) (p : Position) (k : Kind) (rest : List Typ) (v : Val)
    (save fetchImage i64 : Image)
    (hcheck : checkSave save = true) (hfetch : checkFetch k fetchImage i64 = true)
    (hp : p = start.consume (proj_sig_args s.current_function.fn_sig))
    (hv : s.current_function.fn_sig.sig_cc.cc_vararg.isSome = true)
    (hd : DirectFrame sz) (hl : LinkFits sz link) (hdisp : fullSize sz + p.words * 4 ≤ I32.max_signed)
    (hs : StackReady sp sz m) (hlocal : LocalCursor ap sp sz link)
    (hr : r (.IR .RSP) = sp.ptr (fullSize sz - 8)) (hpc : r .PC = .Vptr b pc)
    (hal : r (.IR .RAX) = .Vint (I32.repr (p.consume (k.ty::rest)).fp))
    (hin : Incoming (areas ap sp (fullSize sz)) p k r m v) :
    ∃ code₁ rs m₁ code₂ rs' m₂ m₃,
      (expand_instruction (.Pallocframe sz ra link)).run s = .ok ((),afterFrame s sz code₁) ∧
      runFrame save ge s.current_function r m code₁ = .Next rs m₁ ∧
      (expand_builtin_va_start_elf64 .RDX).run (afterFrame s sz code₁) =
        .ok ((),{ afterFrame s sz code₁ with
          current_code := code₂.reverse ++ (afterFrame s sz code₁).current_code }) ∧
      straight ge s.current_function code₂ (Pregmap.set (.IR .RDX) (ap.ptr 0) rs) m₁ = .Next rs' m₂ ∧
      runFetch k fetchImage i64 (ap.ptr 0) m₂ = some (v,m₃) ∧
      Updated (areas ap sp (fullSize sz)) (p.advance k.ty) m₂ m₃ ∧
      Mem.unchanged_on ((slotBelow sp).outside (fullSize sz)) m m₃ := by
  obtain ⟨code₁,rs,m₁,code₂,rs',m₂,m₃,hem₁,hrun₁,hem₂,hrun₂,hex,hup,hframe⟩ :=
    frame_fetches s ge r m sz ra link sp ap b pc p [k] rest [v] save (fun _ => fetchImage)
      i64 hcheck (by simpa using hfetch) hp hv hd hl hdisp hs hlocal hr hpc hal
      (.cons hin (.nil _))
  exact ⟨code₁,rs,m₁,code₂,rs',m₂,m₃,hem₁,hrun₁,hem₂,hrun₂,
    (runMany_singleton _ _ _ _ _ _ _).mp hex,hup,hframe⟩

end LCC.Runtime.X86.Vararg
