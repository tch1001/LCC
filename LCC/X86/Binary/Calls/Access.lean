/- Lines which load from or store to the stack: spilled registers, the
   back link, registers saved for the caller, and stack arguments. -/
import LCC.X86.Binary.Calls.Straight

namespace LCC.Binary.Calls

open Asm AsmexpandProof

/-- The three memory chunks of the fragment. -/
def Chunk (ch : MemoryChunk) : Prop := ch = .Mint32 ∨ ch = .Mint64 ∨ ch = .Many64

theorem Chunk.stored {ch} (h : Chunk ch) : Stored ch (width ch) := by
  rcases h with rfl | rfl | rfl
  · exact .inl ⟨rfl,rfl⟩
  · exact .inr (.inl ⟨rfl,rfl⟩)
  · exact .inr (.inr ⟨rfl,rfl⟩)

theorem access_load {i d ch a} (h : access i = some (.load d ch,a)) :
    Chunk ch ∧ ∀ ge f rs m, exec ge f i rs m = exec_load ge ch m a rs (.IR d) := by
  cases i
  case Pmovl_rm => cases h; exact ⟨.inl rfl,fun _ _ _ _ => rfl⟩
  case Pmovq_rm => cases h; exact ⟨.inr (.inl rfl),fun _ _ _ _ => rfl⟩
  case Pmov_rm_a => cases h; exact ⟨.inr (.inr rfl),fun _ _ _ _ => rfl⟩
  case Pmovl_mr | Pmovq_mr | Pmov_mr_a => cases h
  all_goals exact nomatch h

theorem access_store {i r ch a} (h : access i = some (.store r ch,a)) :
    Chunk ch ∧ ∀ ge f rs m, exec ge f i rs m = exec_store ge ch m a rs (.IR r) [] := by
  cases i
  case Pmovl_mr => cases h; exact ⟨.inl rfl,fun _ _ _ _ => rfl⟩
  case Pmovq_mr => cases h; exact ⟨.inr (.inl rfl),fun _ _ _ _ => rfl⟩
  case Pmov_mr_a => cases h; exact ⟨.inr (.inr rfl),fun _ _ _ _ => rfl⟩
  case Pmovl_rm | Pmovq_rm | Pmov_rm_a => cases h
  all_goals exact nomatch h

theorem exec_load_inv {ge ch m a rs d rs' m'} (h : exec_load ge ch m a rs (.IR d) = .Next rs' m') :
    ∃ v, Mem.loadv ch m (eval_addrmode64 ge a rs) = some v ∧
      rs' = nextinstr_nf (Pregmap.set (.IR d) v rs) ∧ m' = m := by
  unfold exec_load at h
  split at h
  · next v hv => cases h; exact ⟨v,hv,rfl,rfl⟩
  · contradiction

theorem exec_store_inv {ge ch m a rs r rs' m'} (h : exec_store ge ch m a rs (.IR r) [] = .Next rs' m') :
    Mem.storev ch m (eval_addrmode64 ge a rs) (rs (.IR r)) = some m' ∧ rs' = nextinstr_nf rs := by
  unfold exec_store at h
  split at h
  · next v hv => cases h; exact ⟨hv,rfl⟩
  · contradiction

/-- A base register and displacement name the same stack position. -/
theorem machine_address {w : World} {rs regs} (hr : RegRel w rs regs) {b : Ireg} {j : Int} {o : Nat}
    (hb : rs (.IR b) = .Vptr w.stk (ofs j)) :
    (Address.mk (some (num b)) none o).eval regs = BitVec.ofInt 64 (w.top - (j - o)) := by
  have := hr b
  rw [hb, Rel.stack, slot_ofs] at this
  change regs (num b) + (0 + BitVec.ofInt 64 (o : Int)) = _
  rw [this, show (0 : Word) + BitVec.ofInt 64 (o : Int) = BitVec.ofInt 64 (o : Int) from BitVec.zero_add _,
    ← BitVec.ofInt_add]
  congr 1
  omega

theorem position_toNat {w : World} (hw : w.Fits) {j : Nat} (h : j ≤ w.depth) :
    (BitVec.ofInt 64 ((w.top : Int) - (j : Int))).toNat = w.top - j := by
  have := hw.room
  have := hw.high
  rw [word_toNat (by omega) (by omega)]
  omega

/-- The hypothesis on depth available at each step. -/
def Env.Deep (E : Env) (st : Asm.State) : Prop := (E.w.depth : Int) = outer ∨ Shallow E.w.depth st

/-- A store of Asm at a position of the frame stays in the backed stack. -/
theorem Facts.backed {E : Env} {ge : genv} (good : E.Good ge) {rs m s f k pc A e cs}
    (h : Facts E rs m s f k pc A e cs) (formed : A.Formed) (deep : E.Deep (.State rs m))
    {ch v m'} {j : Nat} (hj : j ≤ e + A.frame)
    (hs : Mem.storev ch m (.Vptr E.w.stk (ofs (j : Int))) v = some m') : j ≤ E.w.depth := by
  have hsmall := h.small good formed
  rcases deep with hd | hd
  · have := h.bounded.coordinate (storev_inv hs).1 (by omega) (by omega)
    omega
  · have := shallow_ofs (hd _ _ h.sp) (by omega)
    omega

/-! ## Loads -/

private theorem Facts.fetch_load {E : Env} {ge : genv} (good : E.Good ge) {rs m s f k A e cs}
    {pc size : Nat} {d b : Ireg} {ch v} {j o : Nat} (h : Facts E rs m s f k pc A e cs)
    (formed : A.Formed) (hc : Chunk ch)
    (code : f.fetch pc = some ⟨size,.load (decide (ch ≠ .Mint32)) (num d) ⟨some (num b),none,(o : Nat)⟩⟩)
    (hb : rs (.IR b) = .Vptr E.w.stk (ofs (((j + o : Nat) : Int)))) (lo : width ch ≤ j) (hi : j < 2^62)
    (hl : Mem.loadv ch m (.Vptr E.w.stk (ofs (j : Int))) = some v) (choices : Nat → Flags) :
    ∃ t, Steps E.Stop choices s ([pc].map fun p : Nat => E.at f p) t ∧ t.rip = E.at f (pc+size) ∧
      t.mem = s.mem ∧ RegRel E.w (nextinstr_nf (Pregmap.set (.IR d) v rs)) t.regs ∧
      (∀ r ≠ num d, t.regs r = s.regs r) ∧
      (ch ≠ .Mint32 → j ≤ E.w.depth → t.regs (num d) = BitVec.ofNat 64 (read s.mem (E.w.top - j) 8)) := by
  have hsmall : e + A.frame < 2^63 := Nat.lt_of_lt_of_le (h.small good formed) (by decide)
  have ha : (Address.mk (some (num b)) none o).eval s.regs = BitVec.ofInt 64 ((E.w.top : Int) - (j : Int)) := by
    rw [machine_address h.regs hb]
    congr 1
    omega
  have hv := h.mem.stack_load good.fits h.bounded hc.stored (k := j) (by omega) (by omega) hl
  have go := fun {t} => run_one (t := t) good h.table hsmall (choices := choices) code h.outside h.rip h.rsp_eq
  rcases hc with rfl | hc
  · refine ⟨_,go rfl,rfl,rfl,?_,?_,?_⟩
    · refine regs_nf (h.regs.set (x := (BitVec.ofNat 32 (read s.mem
        ((Address.mk (some (num b)) none o).eval s.regs).toNat 4)).setWidth 64) ?_)
      rw [ha]
      exact hv
    · intro r hr; exact set_other hr
    · intro hn; exact (hn rfl).elim
  · have hw : width ch = 8 := by rcases hc with rfl | rfl <;> rfl
    have hn : decide (ch ≠ .Mint32) = true := by rcases hc with rfl | rfl <;> rfl
    rw [hw, if_neg (by decide)] at hv
    rw [hn] at go
    refine ⟨_,go rfl,rfl,rfl,?_,?_,?_⟩
    · refine regs_nf (h.regs.set (x := BitVec.ofNat 64 (read s.mem
        ((Address.mk (some (num b)) none o).eval s.regs).toNat 8)) ?_)
      rw [ha]
      exact hv
    · intro r hr; exact set_other hr
    · intro _ hd
      refine (if_pos rfl).trans ?_
      rw [ha, position_toNat good.fits hd]

private theorem set_ne {rs : regset} {d r : Ireg} {v : Val} (h : r ≠ d) :
    nextinstr_nf (Pregmap.set (.IR d) v rs) (.IR r) = rs (.IR r) := by
  change Pregmap.set (.IR d) v rs (.IR r) = _
  simp [Pregmap.set, h]

theorem Facts.own_step {E : Env} {ge : genv} (good : E.Good ge) {rs m s f k A e cs fn}
    {pc size : Nat} {i d ch rs' m'} {o : Nat} (h : Facts E rs m s f k pc A e cs) (formed : A.Formed)
    (form : access i = some (.load d ch,.Addrmode (some .RSP) none (.inl (o : Nat))))
    (code : f.fetch pc = some ⟨size,.load (decide (ch ≠ .Mint32)) (num d) ⟨some rsp,none,(o : Nat)⟩⟩)
    (inside : o + width ch ≤ A.frame) (sp : d ≠ .RSP)
    (next : f.Reaches (k+1) (A.loaded ch d (some o)) (pc+size))
    (hx : exec ge fn i rs m = .Next rs' m') (choices : Nat → Flags) :
    ∃ t, Steps E.Stop choices s ([pc].map fun p : Nat => E.at f p) t ∧ Match E (.State rs' m') t := by
  obtain ⟨hc,hex⟩ := access_load form
  rw [hex] at hx
  obtain ⟨v,hl,rfl,rfl⟩ := exec_load_inv hx
  rw [stack_address ge h.sp,
    show ((e + A.frame : Nat) : Int) - (o : Int) = ((e + A.frame - o : Nat) : Int) by omega] at hl
  have hsmall := h.small good formed
  obtain ⟨t,ht,hrip,hmem,hregs,hsame,hval⟩ := h.fetch_load good formed hc (b := .RSP) (o := o) code
    (j := e + A.frame - o)
    (by rw [h.sp]; congr 2; omega) (by omega) (by omega) hl choices
  refine ⟨t,ht,Facts.arrive (e := e) (cs := cs) ?_ next⟩
  refine ⟨h.table,?_,?_,hrip,hregs,clear_flags,?_,h.bounded,?_,?_,h.low,?_,?_,?_,?_⟩
  · change Val.offset_ptr (rs .PC) _ = _
    rw [h.pc, next_index]
  · rw [set_ne (Ne.symm sp)]; exact h.sp
  · rw [hmem]; exact h.mem
  · rw [hmem]; exact h.outside
  · rw [hmem]; exact h.stack
  · rw [hmem]; exact ⟨h.frame.saved,h.frame.slot⟩
  · intro r hr
    change r ∈ (if _ then _ else _) at hr
    split at hr
    · next hs =>
      by_cases e : r = num d
      · subst e
        obtain ⟨hd,hr⟩ := h.frame.saved _ _ hs.2
        rw [hval hs.1 hd, hr]
      · rw [hsame r e]
        exact h.kept r ((List.mem_cons.mp hr).resolve_left e)
    · obtain ⟨hr,hn⟩ := List.mem_filter.mp hr
      rw [hsame r (of_decide_eq_true hn)]
      exact h.kept r hr
  · intro hk
    change (if d = .RAX then _ else A.link) = true at hk
    split at hk
    · next hd =>
      subst hd
      obtain ⟨rfl,ho⟩ := of_decide_eq_true hk
      have := h.frame.slot o ho
      rw [hl] at this
      change Pregmap.set (.IR .RAX) v rs (.IR .RAX) = _
      exact (if_pos rfl).trans (Option.some.inj this)
    · next hd =>
      rw [set_ne (Ne.symm hd)]
      exact h.link hk
  · intro r hr
    obtain ⟨hr,hn⟩ := List.mem_filter.mp hr
    rw [set_ne fun e => of_decide_eq_true hn (congrArg num e)]
    exact h.plain r hr

theorem Facts.argument_step {E : Env} {ge : genv} (good : E.Good ge) {rs m s f k A e cs fn}
    {pc size : Nat} {i d ch rs' m'} {o : Nat} (h : Facts E rs m s f k pc A e cs) (formed : A.Formed)
    (form : access i = some (.load d ch,.Addrmode (some .RAX) none (.inl (o : Nat))))
    (code : f.fetch pc = some ⟨size,.load (decide (ch ≠ .Mint32)) (num d) ⟨some 0,none,(o : Nat)⟩⟩)
    (linked : A.link = true) (inside : o + width ch ≤ f.args) (sp : d ≠ .RSP)
    (next : f.Reaches (k+1) (A.loaded ch d none) (pc+size))
    (hx : exec ge fn i rs m = .Next rs' m') (choices : Nat → Flags) :
    ∃ t, Steps E.Stop choices s ([pc].map fun p : Nat => E.at f p) t ∧ Match E (.State rs' m') t := by
  obtain ⟨hc,hex⟩ := access_load form
  rw [hex] at hx
  obtain ⟨v,hl,rfl,rfl⟩ := exec_load_inv hx
  have hw : 4 ≤ width ch := by unfold width; split <;> omega
  have harg := h.stack.arguments (by omega)
  have hsmall := h.small good formed
  rw [stack_address ge (h.link linked),
    show (e : Int) - 8 - (o : Int) = ((e - 8 - o : Nat) : Int) by omega] at hl
  obtain ⟨t,ht,hrip,hmem,hregs,hsame,_⟩ := h.fetch_load good formed hc (b := .RAX) (o := o) code
    (j := e - 8 - o)
    (by rw [h.link linked]; congr 2; omega) (by omega) (by omega) hl choices
  refine ⟨t,ht,Facts.arrive (e := e) (cs := cs) ?_ next⟩
  refine ⟨h.table,?_,?_,hrip,hregs,clear_flags,?_,h.bounded,?_,?_,h.low,?_,?_,?_,?_⟩
  · change Val.offset_ptr (rs .PC) _ = _
    rw [h.pc, next_index]
  · rw [set_ne (Ne.symm sp)]; exact h.sp
  · rw [hmem]; exact h.mem
  · rw [hmem]; exact h.outside
  · rw [hmem]; exact h.stack
  · rw [hmem]; exact ⟨h.frame.saved,h.frame.slot⟩
  · intro r hr
    obtain ⟨hr,hn⟩ := List.mem_filter.mp hr
    rw [hsame r (of_decide_eq_true hn)]
    exact h.kept r hr
  · intro hk
    obtain ⟨hk,hn⟩ := Bool.and_eq_true_iff.mp hk
    rw [set_ne (Ne.symm (of_decide_eq_true hn))]
    exact h.link hk
  · intro r hr
    obtain ⟨hr,hn⟩ := List.mem_filter.mp hr
    rw [set_ne fun e => of_decide_eq_true hn (congrArg num e)]
    exact h.plain r hr

end LCC.Binary.Calls
