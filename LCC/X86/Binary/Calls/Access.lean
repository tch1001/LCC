/- Lines which load from or store to the stack: spilled registers, the
   back link, registers saved for the caller, and stack arguments. Then
   accesses to variables, through registers or relative to RIP. -/
import LCC.X86.Binary.Calls.Straight

namespace LCC.Binary.Calls

open Asm AsmexpandProof

theorem access_load {i d ch a} (h : access i = some (.load d ch,a)) :
    Chunk ch ∧ ∀ ge f rs m, exec ge f i rs m = exec_load ge ch m a rs (.IR d) := by
  cases i
  case Pmovl_rm => cases h; exact ⟨.inl rfl,fun _ _ _ _ => rfl⟩
  case Pmovq_rm => cases h; exact ⟨.inr (.inl rfl),fun _ _ _ _ => rfl⟩
  case Pmov_rm_a => cases h; exact ⟨.inr (.inr (.inl rfl)),fun _ _ _ _ => rfl⟩
  case Pmovzb_rm => cases h; exact ⟨by simp [Chunk],fun _ _ _ _ => rfl⟩
  case Pmovsb_rm => cases h; exact ⟨by simp [Chunk],fun _ _ _ _ => rfl⟩
  case Pmovzw_rm => cases h; exact ⟨by simp [Chunk],fun _ _ _ _ => rfl⟩
  case Pmovsw_rm => cases h; exact ⟨by simp [Chunk],fun _ _ _ _ => rfl⟩
  case Pmovl_mr | Pmovq_mr | Pmov_mr_a | Pmovb_mr | Pmovw_mr => cases h
  all_goals exact nomatch h

theorem access_store {i r ch a} (h : access i = some (.store r ch,a)) :
    Chunk ch ∧ ∀ ge f rs m, exec ge f i rs m = exec_store ge ch m a rs (.IR r) [] := by
  cases i
  case Pmovl_mr => cases h; exact ⟨.inl rfl,fun _ _ _ _ => rfl⟩
  case Pmovq_mr => cases h; exact ⟨.inr (.inl rfl),fun _ _ _ _ => rfl⟩
  case Pmov_mr_a => cases h; exact ⟨.inr (.inr (.inl rfl)),fun _ _ _ _ => rfl⟩
  case Pmovb_mr => cases h; exact ⟨by simp [Chunk],fun _ _ _ _ => rfl⟩
  case Pmovw_mr => cases h; exact ⟨by simp [Chunk],fun _ _ _ _ => rfl⟩
  case Pmovl_rm | Pmovq_rm | Pmov_rm_a | Pmovzb_rm | Pmovsb_rm | Pmovzw_rm | Pmovsw_rm => cases h
  all_goals exact nomatch h

/-- The machine effect of the two access forms. -/
theorem loadOp_exec {ch} (hc : Chunk ch) {d x next choice s} : (loadOp ch d x).exec next choice s =
    some { s with rip := next, regs := set s.regs d (got ch s.mem (x.eval s.regs).toNat) } := by
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem storeOp_exec {ch} (hc : Chunk ch) {r x next choice s} : (storeOp ch x r).exec next choice s =
    some { s with rip := next, mem := write s.mem (x.eval s.regs).toNat (digits (width ch) (s.regs r).toNat) } := by
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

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

private theorem set_ne {rs : regset} {d r : Ireg} {v : Val} (h : r ≠ d) :
    nextinstr_nf (Pregmap.set (.IR d) v rs) (.IR r) = rs (.IR r) := by
  change Pregmap.set (.IR d) v rs (.IR r) = _
  simp [Pregmap.set, h]

private theorem set_eq {rs : regset} {d : Ireg} {v : Val} :
    nextinstr_nf (Pregmap.set (.IR d) v rs) (.IR d) = v := if_pos rfl

/-- The ranges which an assignment to `d` leaves. -/
theorem Wide.assign {E : Env} {rs m A B e} {d : Ireg} {v : Val} (h : Wide E rs m A e) (hf : B.frame = A.frame)
    (ha : B.area = A.area) (hw : ∀ x ∈ B.wide, x ∈ A.wide ∧ x.1 ≠ num d) :
    Wide E (nextinstr_nf (Pregmap.set (.IR d) v rs)) m B e :=
  h.move hf ha fun x hx => ⟨(hw x hx).1,fun r hr => set_ne fun e => (hw x hx).2 (by rw [← hr, e])⟩

/-- All facts after a load which is matched in the destination. -/
theorem Facts.assign {E : Env} {rs m s f k A e cs}
    {pc : Nat} {pc' : Int} {d : Ireg} {v : Val} {x : Word} {B : Abs} (h : Facts E rs m s f k pc A e cs)
    (sp : d ≠ .RSP) (hv : Rel E.w v x)
    (hB : B.frame = A.frame ∧ B.saved = A.saved ∧ B.slot = A.slot ∧ B.spill = A.spill)
    (kept : ∀ r ∈ B.kept, (r ≠ num d ∧ r ∈ A.kept) ∨ (r = num d ∧ x = cs.word (num d) ∧ v = cs.val d))
    (link : B.link = true → (d ≠ .RAX ∧ A.link = true) ∨ (d = .RAX ∧ v = .Vptr E.w.stk (ofs ((e : Int) - 8))))
    (plain : ∀ r ∈ B.plain, (r ≠ num d ∧ r ∈ A.plain) ∨ (r = num d ∧ Scalar v))
    (clean : ∀ r ∈ B.clean, (r ≠ num d ∧ r ∈ A.clean) ∨ (r = num d ∧ Clean E.w v x))
    (short : ∀ r ∈ B.short, (r ≠ num d ∧ r ∈ A.short) ∨ (r = num d ∧ x.toNat < 2^32)) :
    Facts E (nextinstr_nf (Pregmap.set (.IR d) v rs)) m
      { s with rip := E.at f pc', regs := set s.regs (num d) x } f (k+1) pc' B e cs := by
  obtain ⟨b1,b2,b3,b4⟩ := hB
  refine ⟨h.table,?_,?_,rfl,regs_nf (h.regs.set hv),fun _ => clear_flags,fun r => h.floats r,h.mem,h.bounded,h.data,h.outside,
    h.stack,h.low,⟨?_,?_,?_,?_⟩,⟨?_,?_⟩,?_,?_,?_,?_⟩
  · change Val.offset_ptr (rs .PC) _ = _
    rw [h.pc, next_index]
  · rw [set_ne (Ne.symm sp), b1]; exact h.sp
  · rw [b1, b2]; exact h.frame.saved
  · rw [b1, b2]; exact h.frame.value
  · rw [b1, b3]; exact h.frame.slot
  · rw [b1, b4]; exact h.frame.spill
  · intro r hr
    rcases kept r hr with ⟨hn,hr⟩ | ⟨rfl,hx,_⟩
    · exact (set_other hn).trans (h.kept.1 r hr)
    · exact (if_pos rfl).trans hx
  · intro r hr
    rcases kept _ hr with ⟨hn,hr⟩ | ⟨he,_,hv⟩
    · exact (set_ne fun e => hn (congrArg num e)).trans (h.kept.2 r hr)
    · obtain rfl := num_inj he
      exact set_eq.trans hv
  · intro hl
    rcases link hl with ⟨hd,hl⟩ | ⟨rfl,hv⟩
    · rw [set_ne (Ne.symm hd)]; exact h.link hl
    · exact set_eq.trans hv
  · intro r hr
    rcases plain _ hr with ⟨hn,hr⟩ | ⟨he,hv⟩
    · rw [set_ne fun e => hn (congrArg num e)]; exact h.plain r hr
    · obtain rfl := num_inj he
      rw [set_eq]; exact hv
  · intro r hr
    dsimp only
    rcases clean _ hr with ⟨hn,hr⟩ | ⟨he,hv⟩
    · rw [set_ne fun e => hn (congrArg num e), set_other hn]; exact h.clean r hr
    · obtain rfl := num_inj he
      rw [set_eq, show set s.regs (num r) x (num r) = x from if_pos rfl]; exact hv
  · intro r hr hn
    rcases short _ hr with ⟨hd,hr⟩ | ⟨rfl,hx⟩
    · dsimp only
      rw [set_other hd]
      exact h.short r hr hn
    · dsimp only
      rw [show set s.regs (num d) x (num d) = x from if_pos rfl]
      exact hx

theorem got_short {ch : MemoryChunk} {m p} (h : (piece ch).1 ≠ .b8) : (got ch m p).toNat < 2^32 := extend_short h

/-- Registers with small contents after a load. -/
theorem loaded_short {ch : MemoryChunk} {d r : Reg} {S : List Reg} {x : Word} (small : (piece ch).1 ≠ .b8 → x.toNat < 2^32)
    (hr : r ∈ (if (piece ch).1 ≠ .b8 then [d] else []) ++ S.filter (· ≠ d)) :
    (r ≠ d ∧ r ∈ S) ∨ (r = d ∧ x.toNat < 2^32) := by
  rcases List.mem_append.mp hr with hr | hr
  · split at hr
    · next hs => exact .inr ⟨List.mem_singleton.mp hr,small hs⟩
    · exact nomatch hr
  · obtain ⟨hr,hn⟩ := List.mem_filter.mp hr
    exact .inl ⟨of_decide_eq_true hn,hr⟩

theorem small_scalar {m : LCC.Mem} {b : LCC.Block} {o : Ptrofs} {ch v} (hc : Chunk ch) (hs : small ch = true)
    (hl : Mem.loadv ch m (.Vptr b o) = some v) : Scalar v := by
  rw [(loadv_inv hl).2]
  exact small_value hc hs

theorem other_mem {d r : Reg} {rs : List Reg} (h : r ∈ rs.filter (· ≠ d)) : r ≠ d ∧ r ∈ rs :=
  let ⟨h,hn⟩ := List.mem_filter.mp h
  ⟨of_decide_eq_true hn,h⟩

theorem extra_mem {d r : Reg} {c : Prop} [Decidable c] {rs : List Reg}
    (h : r ∈ (if c then [d] else []) ++ rs) : r ∈ rs ∨ (r = d ∧ c) := by
  rcases List.mem_append.mp h with h | h
  · split at h
    · next hc => exact .inr ⟨List.mem_singleton.mp h,hc⟩
    · exact nomatch h
  · exact .inl h

theorem got_wide {m p} : got .Many64 m p = BitVec.ofNat 64 (read m p 8) := rfl

/-- The value loaded from a stack position. -/
theorem Facts.stack_value {E : Env} {ge : genv} (good : E.Good ge) {rs m s f k A e cs}
    {pc : Int} {b : Ireg} {ch v} {j o : Nat} (h : Facts E rs m s f k pc A e cs) (hc : Chunk ch)
    (hb : rs (.IR b) = .Vptr E.w.stk (ofs (((j + o : Nat) : Int)))) (lo : width ch ≤ j) (hi : j < 2^62)
    (hl : Mem.loadv ch m (.Vptr E.w.stk (ofs (j : Int))) = some v) :
    (Address.mk (some (num b)) none o).eval s.regs = BitVec.ofInt 64 ((E.w.top : Int) - (j : Int)) ∧
      Rel E.w v (got ch s.mem ((Address.mk (some (num b)) none o).eval s.regs).toNat) := by
  have ha : (Address.mk (some (num b)) none o).eval s.regs = BitVec.ofInt 64 ((E.w.top : Int) - (j : Int)) := by
    rw [machine_address h.regs hb]
    congr 1
    omega
  refine ⟨ha,?_⟩
  rw [ha]
  exact h.mem.stack_load good.fits h.bounded hc (k := j) (by omega) (by omega) hl

theorem Facts.own_step {E : Env} {ge : genv} (good : E.Good ge) {rs m s f k A e cs fn}
    {pc size : Nat} {i d ch rs' m'} {o : Nat} (h : Facts E rs m s f k pc A e cs) (formed : A.Formed)
    (form : access i = some (.load d ch,.Addrmode (some .RSP) none (.inl (o : Nat))))
    (code : f.fetch pc = some ⟨size,loadOp ch (num d) ⟨some rsp,none,(o : Nat)⟩⟩)
    (inside : o + width ch ≤ A.frame) (sp : d ≠ .RSP) (wide : Wide E rs m A e)
    (next : f.Flows (k+1) (A.loaded ch d (some o)) (pc+size))
    (hx : exec ge fn i rs m = .Next rs' m') (choices : Nat → Flags) :
    ∃ t, Steps E.Stop choices s ([pc].map fun p : Nat => E.at f p) t ∧ Match E (.State rs' m') t := by
  obtain ⟨hc,hex⟩ := access_load form
  rw [hex] at hx
  obtain ⟨v,hl,rfl,rfl⟩ := exec_load_inv hx
  rw [stack_address ge h.sp,
    show ((e + A.frame : Nat) : Int) - (o : Int) = ((e + A.frame - o : Nat) : Int) by omega] at hl
  have hsmall := h.small good formed
  obtain ⟨ha,hv⟩ := h.stack_value good hc (b := .RSP) (o := o) (j := e + A.frame - o)
    (by rw [h.sp]; congr 2; omega) (by omega) (by omega) hl
  have hsmall : e + A.frame < 2^63 := by omega
  refine ⟨_,run_one (choices := choices) good h.table hsmall code h.outside h.rip h.rsp_eq (loadOp_exec hc),
    (h.assign (B := A.loaded ch d (some o)) sp hv ⟨rfl,rfl,rfl,rfl⟩ ?_ ?_ ?_ ?_ fun r hr => loaded_short got_short hr).flow
      (wide.assign rfl rfl fun x hx => ⟨(List.mem_filter.mp hx).1,of_decide_eq_true (List.mem_filter.mp hx).2⟩) next⟩
  · intro r hr
    change r ∈ (if _ then _ else _) at hr
    split at hr
    · next hs =>
      obtain ⟨rfl,⟨q,p⟩,hp,hq,he⟩ := hs
      have hq : q = num d := hq
      have he : p = o := Option.some.inj he
      rw [hq, he] at hp
      by_cases e' : r = num d
      · obtain ⟨hd,hr⟩ := h.frame.saved _ _ hp
        have := h.frame.value _ _ hp
        rw [hl] at this
        refine .inr ⟨e',?_,Option.some.inj this⟩
        rw [ha, position_toNat good.fits hd, got_wide]
        exact hr
      · exact .inl ⟨e',(List.mem_cons.mp hr).resolve_left e'⟩
    · exact .inl (other_mem hr)
  · intro hk
    change (if d = .RAX then _ else A.link) = true at hk
    split at hk
    · next hd =>
      obtain ⟨rfl,_,ho⟩ := of_decide_eq_true hk
      have := h.frame.slot o ho
      rw [hl] at this
      exact .inr ⟨hd,Option.some.inj this⟩
    · next hd => exact .inl ⟨hd,hk⟩
  · intro r hr
    rcases extra_mem hr with hr | ⟨rfl,hs⟩
    · exact .inl (other_mem hr)
    · exact .inr ⟨rfl,small_scalar hc hs hl⟩
  · intro r hr
    rcases extra_mem hr with hr | ⟨rfl,hs⟩
    · exact .inl (other_mem hr)
    · refine .inr ⟨rfl,?_⟩
      rcases hs with hs | ⟨p,hp,he⟩
      · exact (small_scalar hc hs hl).clean hv
      cases he
      obtain ⟨hd,hc'⟩ := h.frame.spill o hp
      rw [ha, position_toNat good.fits hd, (loadv_inv hl).2]
      refine clean_value hc (by rw [Mem.getN_length, hc.size]) ?_
      intro i c hi
      have hlen := (List.getElem?_eq_some_iff.mp hi).1
      rw [Mem.getN_length] at hlen
      rw [getN_get hlen] at hi
      cases hi
      have := (h.bounded.coordinate (loadv_inv hl).1 (by omega) (by omega)).1
      rw [ofs_unsigned (by omega) (by omega)]
      rw [hc.size] at hlen
      have := hc.width.2
      exact hc' i (by omega)

theorem Facts.argument_step {E : Env} {ge : genv} (good : E.Good ge) {rs m s f k A e cs fn}
    {pc size : Nat} {i d ch rs' m'} {o : Nat} (h : Facts E rs m s f k pc A e cs) (formed : A.Formed)
    (form : access i = some (.load d ch,.Addrmode (some .RAX) none (.inl (o : Nat))))
    (code : f.fetch pc = some ⟨size,loadOp ch (num d) ⟨some 0,none,(o : Nat)⟩⟩)
    (linked : A.link = true) (inside : o + width ch ≤ f.args) (sp : d ≠ .RSP)
    (wide : Wide E rs m A e) (next : f.Flows (k+1) (A.loaded ch d none) (pc+size))
    (hx : exec ge fn i rs m = .Next rs' m') (choices : Nat → Flags) :
    ∃ t, Steps E.Stop choices s ([pc].map fun p : Nat => E.at f p) t ∧ Match E (.State rs' m') t := by
  obtain ⟨hc,hex⟩ := access_load form
  rw [hex] at hx
  obtain ⟨v,hl,rfl,rfl⟩ := exec_load_inv hx
  have hw := hc.width.1
  have harg := h.stack.arguments (by omega)
  have hsmall := h.small good formed
  rw [stack_address ge (h.link linked),
    show (e : Int) - 8 - (o : Int) = ((e - 8 - o : Nat) : Int) by omega] at hl
  obtain ⟨_,hv⟩ := h.stack_value good hc (b := .RAX) (o := o) (j := e - 8 - o)
    (by rw [h.link linked]; congr 2; omega) (by omega) (by omega) hl
  have hsmall : e + A.frame < 2^63 := by omega
  refine ⟨_,run_one (choices := choices) good h.table hsmall code h.outside h.rip h.rsp_eq (loadOp_exec hc),
    (h.assign (B := A.loaded ch d none) sp hv ⟨rfl,rfl,rfl,rfl⟩ ?_ ?_ ?_ ?_ fun r hr => loaded_short got_short hr).flow
      (wide.assign rfl rfl fun x hx => ⟨(List.mem_filter.mp hx).1,of_decide_eq_true (List.mem_filter.mp hx).2⟩) next⟩
  · intro r hr
    change r ∈ (if _ then _ else _) at hr
    split at hr
    · next hs => obtain ⟨_,_,_,_,he⟩ := hs; exact nomatch he
    · exact .inl (other_mem hr)
  · intro hk
    change (if d = .RAX then _ else A.link) = true at hk
    split at hk
    · obtain ⟨_,he,_⟩ := of_decide_eq_true hk; exact nomatch he
    · next hd => exact .inl ⟨hd,hk⟩
  · intro r hr
    rcases extra_mem hr with hr | ⟨rfl,hs⟩
    · exact .inl (other_mem hr)
    · exact .inr ⟨rfl,small_scalar hc hs hl⟩
  · intro r hr
    rcases extra_mem hr with hr | ⟨rfl,hs⟩
    · exact .inl (other_mem hr)
    · rcases hs with hs | ⟨_,_,he⟩
      · exact .inr ⟨rfl,(small_scalar hc hs hl).clean hv⟩
      · exact nomatch he

/-! ## Stores -/

/-- Corresponding cells and bytes at one backed position. -/
theorem written_put {E : Env} {ge : genv} (good : E.Good ge) {m m' : LCC.Mem} {mm cs ys} {j : Nat}
    (mem : MemRel E.w m mm) (bounded : Bounded m E.w.stk) (data : Data E.w m mm) (outside : E.Outside mm)
    (le : cs.length ≤ j) (hd : j ≤ E.w.depth) (hv : Matched (MRel E.w) cs ys)
    (hst : Put m E.w.stk (POfs.unsigned (ofs (j : Int))) cs m') :
    MemRel E.w m' (write mm (E.w.top - j) ys) ∧ Bounded m' E.w.stk ∧
      Data E.w m' (write mm (E.w.top - j) ys) ∧ E.Outside (write mm (E.w.top - j) ys) ∧
      ∀ e, e + cs.length ≤ j → Above E m m' mm (write mm (E.w.top - j) ys) e := by
  have := good.fits.room
  have len := hv.1
  have ha := stack_addr good.fits (k := (j : Int)) (n := cs.length) (by omega) (by omega)
  rw [show ((E.w.top : Int) - (j : Int)).toNat = E.w.top - j by omega] at ha
  refine ⟨mem.put good.fits data.single good.fits.solid hst hv ha,bounded.put hst,
    data.put good.fits good.fits.solid hst len ha (.inr good.fits.own),?_,
    fun e he => .put good.fits hst rfl len.symm hd he⟩
  intro a ha hf
  rw [write_other (by omega)]
  exact outside a ha hf

/-- Corresponding stores at one backed position. -/
theorem written {E : Env} {ge : genv} (good : E.Good ge) {m m' : LCC.Mem} {mm ch v x} {j : Nat}
    (mem : MemRel E.w m mm) (bounded : Bounded m E.w.stk) (data : Data E.w m mm) (outside : E.Outside mm)
    (hc : Chunk ch) (le : width ch ≤ j) (hd : j ≤ E.w.depth) (hv : Rel E.w v x)
    (hst : Mem.storev ch m (.Vptr E.w.stk (ofs (j : Int))) v = some m') :
    MemRel E.w m' (write mm (E.w.top - j) (digits (width ch) x.toNat)) ∧ Bounded m' E.w.stk ∧
      Data E.w m' (write mm (E.w.top - j) (digits (width ch) x.toNat)) ∧ E.Outside (write mm (E.w.top - j) (digits (width ch) x.toNat)) ∧
      ∀ e, e + width ch ≤ j → Above E m m' mm (write mm (E.w.top - j) (digits (width ch) x.toNat)) e := by
  have len : (encode_val ch v).length = width ch := by rw [encode_val_length, hc.size]
  have := written_put good mem bounded data outside (by rw [len]; exact le) hd (encoded_cells hc hv) (storev_put hst)
  rwa [len] at this

/-- A pointer stored with a 64-bit chunk is read back. -/
theorem reload {m m' : LCC.Mem} {b b' : LCC.Block} {o o' : Ptrofs}
    (h : Mem.storev .Mint64 m (.Vptr b o) (.Vptr b' o') = some m') :
    Mem.loadv .Mint64 m' (.Vptr b o) = some (.Vptr b' o') := by
  have hs := Mem.storev_store _ _ _ _ _ _ h
  have hl := Mem.load_store_same _ _ _ _ _ _ hs
  have hr : Val.load_result .Mint64 (.Vptr b' o') = .Vptr b' o' := by
    simp only [Val.load_result, Archi.ptr64, if_true]
  rw [hr] at hl
  simp only [Mem.storev] at h
  simp only [Mem.loadv]
  split at h
  · next hb =>
    have hb' : POfs.unsigned o + size_chunk .Mint64 ≤ I64.modulus := hb
    rw [if_pos hb']
    exact hl
  · contradiction

/-- A 64-bit store of any value is read back. -/
theorem reload_any {m m' : LCC.Mem} {b : LCC.Block} {o : Ptrofs} {v : Val}
    (h : Mem.storev .Many64 m (.Vptr b o) v = some m') : Mem.loadv .Many64 m' (.Vptr b o) = some v := by
  have hs := Mem.storev_store _ _ _ _ _ _ h
  have hl := Mem.load_store_same _ _ _ _ _ _ hs
  rw [show Val.load_result .Many64 v = v by cases v <;> rfl] at hl
  simp only [Mem.storev] at h
  simp only [Mem.loadv]
  split at h
  · next hb =>
    have hb' : POfs.unsigned o + size_chunk .Many64 ≤ I64.modulus := hb
    rw [if_pos hb']
    exact hl
  · contradiction

/-- A store of any value in the frame. B are the facts afterwards. -/
theorem Facts.stack_store {E : Env} {ge : genv} (good : E.Good ge)
    (len : ∀ f ∈ E.table, f.lines.length < 2^64) {rs m s f k A B e cs}
    {pc size : Nat} {op : Op} {ch v x m'} {o : Nat} (h : Facts E rs m s f k pc A e cs) (formed : A.Formed)
    (deep : E.Deep (.State rs m)) (hc : Chunk ch) (code : f.fetch pc = some ⟨size,op⟩) (choices : Nat → Flags)
    (hop : op.exec (E.at f (pc+size)) (choices 0) s = some { s with
      rip := E.at f (pc+size)
      mem := write s.mem ((Address.mk (some rsp) none (o : Nat)).eval s.regs).toNat (digits (width ch) x.toNat) })
    (hv : Rel E.w v x) (clear : A.Clear o (width ch))
    (hst : Mem.storev ch m (eval_addrmode64 ge (.Addrmode (some .RSP) none (.inl (o : Nat))) rs) v = some m')
    (hB : B.frame = A.frame ∧ B.kept = A.kept ∧ B.link = A.link ∧ B.plain = A.plain ∧ B.clean = A.clean ∧
      B.short = A.short)
    (saved : ∀ q p, (q,p) ∈ B.saved → (q,p) ∈ A.saved ∨
      (p = o ∧ ch = .Many64 ∧ x = cs.word q ∧ ∀ r, num r = q → v = cs.val r))
    (slot : ∀ p, B.slot = some p → A.slot = some p ∨
      (p = o ∧ ch = .Mint64 ∧ v = .Vptr E.w.stk (ofs ((e : Int) - 8))))
    (spill : ∀ p ∈ B.spill, (p = o ∧ width ch = 8 ∧ Clean E.w v x) ∨
      (p ∈ A.spill ∧ (o + width ch ≤ p ∨ p + 8 ≤ o ∨ Calls.small ch = true ∨ Clean E.w v x)))
    (wide : Wide E rs m A e) (ranges : B.area = A.area ∧ ∀ x ∈ B.wide, x ∈ A.wide)
    (next : f.Flows (k+1) B (pc+size)) :
    ∃ t, Steps E.Stop choices s ([pc].map fun p : Nat => E.at f p) t ∧ Match E (.State (nextinstr_nf rs) m') t := by
  obtain ⟨inside,csaved,cslot⟩ := clear
  have hj : ((e + A.frame : Nat) : Int) - (o : Int) = ((e + A.frame - o : Nat) : Int) := by omega
  rw [stack_address ge h.sp, hj] at hst
  have hsmall : e + A.frame < 2^63 := Nat.lt_of_lt_of_le (h.small good formed) (by decide)
  have hd := h.backed good formed deep (by omega) hst
  have hw := hc.width
  have ha : ((Address.mk (some rsp) none o).eval s.regs).toNat = E.w.top - (e + A.frame - o) := by
    have := machine_address h.regs (b := .RSP) (o := o) h.sp
    change (Address.mk (some rsp) none o).eval s.regs = _ at this
    rw [this, hj, position_toNat good.fits hd]
  obtain ⟨w1,w2,w3,w4,w5⟩ := written good h.mem h.bounded h.data h.outside hc (by omega) hd hv hst
  have hAbove := w5 e (by omega)
  have go := run_one (choices := choices) good h.table hsmall code h.outside h.rip h.rsp_eq hop
  simp only [ha] at go
  have room := good.fits.room
  have lim := good.fits.limit
  have hz := hc.chunk
  obtain ⟨b1,b2,b3,b4,b5,b6⟩ := hB
  have hwide : Wide E (nextinstr_nf rs) m' B e :=
    wide.above good len h.stack hAbove b1 ranges.1 fun x hx => ⟨ranges.2 x hx,fun _ _ => rfl⟩
  refine ⟨_,go,Facts.flow (e := e) (cs := cs) ?_ hwide next⟩
  refine ⟨h.table,?_,by rw [b1]; exact h.sp,rfl,regs_nf h.regs,fun _ => clear_flags,floats_nf h.floats,w1,w2,w3,w4,
    h.stack.above good hAbove h.low,h.low,⟨?_,?_,?_,?_⟩,b2 ▸ h.kept,b3 ▸ h.link,b4 ▸ h.plain,b5 ▸ h.clean,
    b6 ▸ h.short⟩
  · change Val.offset_ptr (rs .PC) _ = _
    rw [h.pc, next_index]
  · intro q p hq
    rw [b1]
    rcases saved q p hq with hq | ⟨rfl,rfl,hx,_⟩
    · obtain ⟨hd',hv⟩ := h.frame.saved q p hq
      have := csaved _ hq
      have := formed.1 _ hq
      refine ⟨hd',?_⟩
      rw [read_other (by rw [digits_length]; dsimp only at *; omega), hv]
    · refine ⟨hd,?_⟩
      change BitVec.ofNat 64 (read (write s.mem _ (digits 8 x.toNat)) _ 8) = _
      rw [read_write, hx]
  · intro q p hq
    rw [b1]
    rcases saved _ p hq with hq | ⟨rfl,rfl,_,hx⟩
    · have := csaved _ hq
      have := formed.1 _ hq
      dsimp only at *
      have hl := h.frame.value q p hq
      have := (h.bounded.coordinate (loadv_inv hl).1 (by omega) (by omega)).1
      have := many64_size
      exact slot_other hst (by omega) (by omega) (by omega) (by omega) (by omega) hl
    · rw [← hx q rfl]
      exact reload_any hst
  · intro p hp
    rw [b1]
    rcases slot p hp with hp | ⟨rfl,rfl,rfl⟩
    · have := cslot p hp
      have := formed.2.1 p hp
      have := mint64_size
      have := (h.bounded.coordinate (loadv_inv (h.frame.slot p hp)).1 (by omega) (by omega)).1
      exact slot_other hst (by omega) (by omega) (by omega) (by omega) (by omega) (h.frame.slot p hp)
    · exact reload hst
  · obtain ⟨_,new,cold,_⟩ := storev_inv hst
    have hc' := (h.bounded.coordinate (storev_inv hst).1 (by omega) (by omega)).1
    have hu : POfs.unsigned (ofs ((e + A.frame - o : Nat) : Int)) = outer - ((e + A.frame - o : Nat) : Int) :=
      ofs_unsigned hc' (by omega)
    rw [hu] at new cold
    have len : (encode_val ch v).length = width ch := by rw [encode_val_length, hc.size]
    -- A cell is either written now, with a clean one, or it was clean before.
    have cell' : ∀ p, p + 8 ≤ A.frame → e + A.frame - p ≤ E.w.depth → (∀ i : Nat, i < 8 →
          CleanCell E.w (cell m E.w.stk (outer - ((e + A.frame - p : Nat) : Int) + i))
            (s.mem (E.w.top - (e + A.frame - p) + i)) ∨ (p = o ∧ width ch = 8)) →
        (o + width ch ≤ p ∨ p + 8 ≤ o ∨ Calls.small ch = true ∨ Clean E.w v x) →
        e + A.frame - p ≤ E.w.depth ∧
        ∀ i : Nat, i < 8 → CleanCell E.w (cell m' E.w.stk (outer - ((e + A.frame - p : Nat) : Int) + i))
          (write s.mem (E.w.top - (e + A.frame - o)) (digits (width ch) x.toNat)
            (E.w.top - (e + A.frame - p) + i)) := by
      intro p hp hdp hclean hcase
      refine ⟨hdp,fun i hi => ?_⟩
      by_cases hin : o ≤ p + i ∧ p + i < o + width ch
      · have hk := List.getElem?_eq_getElem (l := encode_val ch v) (i := p + i - o) (by omega)
        have := new (p+i-o) _ hk
        rw [show outer - ((e + A.frame - p : Nat) : Int) + (i : Int) =
          outer - ((e + A.frame - o : Nat) : Int) + ((p + i - o : Nat) : Int) by omega, this,
          show E.w.top - (e + A.frame - p) + i = E.w.top - (e + A.frame - o) + (p + i - o) by omega,
          write_get (by rw [digits_length]; omega)]
        have hd' := List.getElem?_eq_getElem (l := digits (width ch) x.toNat) (i := p + i - o)
          (by rw [digits_length]; omega)
        rw [digits_get (by omega)] at hd'
        rw [← Option.some.inj hd']
        refine clean_cells hc hv ?_ hk
        rcases hcase with hx | hx | hx
        · omega
        · omega
        · exact hx
      · rw [cold _ _ (.inr (by rw [hz]; omega)), write_other (by rw [digits_length]; omega)]
        rcases hclean i hi with hx | ⟨rfl,hx⟩
        · exact hx
        · omega
    intro p hp
    rw [b1]
    rcases spill p hp with ⟨rfl,hw8,hx⟩ | ⟨hp,hx⟩
    · exact cell' p (by omega) hd (fun i _ => .inr ⟨rfl,hw8⟩) (.inr (.inr (.inr hx)))
    · exact cell' p (formed.2.2.2.2.1 p hp) (h.frame.spill p hp).1 (fun i hi => .inl ((h.frame.spill p hp).2 i hi)) hx

theorem Facts.store_step {E : Env} {ge : genv} (good : E.Good ge)
    (len : ∀ f ∈ E.table, f.lines.length < 2^64) {rs m s f k A e cs fn}
    {pc size : Nat} {i r ch rs' m'} {o : Nat} (h : Facts E rs m s f k pc A e cs) (formed : A.Formed)
    (deep : E.Deep (.State rs m))
    (form : access i = some (.store r ch,.Addrmode (some .RSP) none (.inl (o : Nat))))
    (code : f.fetch pc = some ⟨size,storeOp ch ⟨some rsp,none,(o : Nat)⟩ (num r)⟩)
    (clear : A.Clear o (width ch)) (wide : Wide E rs m A e)
    (next : f.Flows (k+1) (A.stored ch r o) (pc+size))
    (hx : exec ge fn i rs m = .Next rs' m') (choices : Nat → Flags) :
    ∃ t, Steps E.Stop choices s ([pc].map fun p : Nat => E.at f p) t ∧ Match E (.State rs' m') t := by
  obtain ⟨hc,hex⟩ := access_store form
  rw [hex] at hx
  obtain ⟨hst,rfl⟩ := exec_store_inv hx
  refine h.stack_store (B := A.stored ch r o) good len formed deep hc code choices (storeOp_exec hc) (h.regs r) clear hst
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ ?_ ?_ ?_ wide ⟨rfl,fun _ hx => hx⟩ next
  · intro q p hq
    change (q,p) ∈ (if _ then _ else _) at hq
    split at hq
    · next hs =>
      rcases List.mem_cons.mp hq with e' | hq
      · cases e'
        exact .inr ⟨rfl,hs.1,h.kept.1 _ hs.2,fun r' e => by rw [num_inj e]; exact h.kept.2 _ hs.2⟩
      · exact .inl hq
    · exact .inl hq
  · intro p hp
    change (if _ then _ else _) = some p at hp
    split at hp
    · next hs =>
      cases hp
      obtain ⟨rfl,rfl,hl,_⟩ := hs
      exact .inr ⟨rfl,rfl,h.link hl⟩
    · exact .inl hp
  · intro p hp
    change p ∈ (if _ then _ else if _ then _ else _) at hp
    split at hp
    · next hs => exact .inr ⟨hp,.inr (.inr (.inl hs))⟩
    · next hs =>
      split at hp
      · next hr =>
        have hv := h.clean r hr
        rcases List.mem_cons.mp hp with rfl | hp
        · refine .inl ⟨rfl,?_,hv⟩
          rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | exact absurd rfl hs
        · exact .inr ⟨hp,.inr (.inr (.inr hv))⟩
      · obtain ⟨hp,hn⟩ := List.mem_filter.mp hp
        have hn := of_decide_eq_true hn
        exact .inr ⟨hp,by have := hc.width; omega⟩

/-! ## Variables -/

/-- Destination facts after an access to a variable. -/
theorem Facts.fetched {E : Env} {rs m s f k A e cs}
    {pc size : Nat} {d : Ireg} {ch : MemoryChunk} {v : Val} {x : Word} (h : Facts E rs m s f k pc A e cs)
    (sp : d ≠ .RSP) (hv : Rel E.w v x) (scalar : Calls.small ch = true → Scalar v)
    (clean : Clean E.w v x) (tiny : (piece ch).1 ≠ .b8 → x.toNat < 2^32) : Facts E (nextinstr_nf (Pregmap.set (.IR d) v rs)) m
      { s with rip := E.at f (pc+size), regs := set s.regs (num d) x } f (k+1) (pc+size)
      (A.fetched ch d) e cs := by
  refine h.assign (B := A.fetched ch d) sp hv ⟨rfl,rfl,rfl,rfl⟩ ?_ ?_ ?_ ?_ fun r hr => loaded_short tiny hr
  · exact fun r hr => .inl (other_mem hr)
  · intro hk
    obtain ⟨hk,hn⟩ := Bool.and_eq_true_iff.mp hk
    exact .inl ⟨of_decide_eq_true hn,hk⟩
  · intro r hr
    rcases extra_mem hr with hr | ⟨rfl,hs⟩
    · exact .inl (other_mem hr)
    · exact .inr ⟨rfl,scalar hs⟩
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact .inr ⟨rfl,clean⟩
    · exact .inl (other_mem hr)

/-- A successful access through a known address is one to a variable. -/
theorem known_pointer {w : World} {ch m mm v u} (data : Data w m mm) (h : Known w v)
    (hl : Mem.loadv ch m v = some u) : ∃ b o, v = .Vptr b o ∧ (w.place b).isSome = true := by
  cases v with
  | Vptr b o => exact ⟨b,o,rfl,data.placed h (loadv_inv hl).1 (by constructor)⟩
  | _ => exact nomatch hl

theorem known_target {w : World} {ch m mm v u m'} (data : Data w m mm) (h : Known w v)
    (hl : Mem.storev ch m v u = some m') : ∃ b o, v = .Vptr b o ∧ (w.place b).isSome = true := by
  cases v with
  | Vptr b o => exact ⟨b,o,rfl,data.placed h (storev_inv hl).1 (by constructor)⟩
  | _ => exact nomatch hl

/-- A load through a clean address, however the machine computes it. -/
theorem Facts.data_load {E : Env} {ge : genv} (good : E.Good ge) {rs m s f k A e cs}
    {pc size : Nat} {d : Ireg} {ch : MemoryChunk} {a v : Val} {x : Word} {op : Op}
    (h : Facts E rs m s f k pc A e cs) (formed : A.Formed) (hc : Chunk ch) (sp : d ≠ .RSP)
    (code : f.fetch pc = some ⟨size,op⟩) (choices : Nat → Flags)
    (hop : op.exec (E.at f (pc+size)) (choices 0) s =
      some { s with rip := E.at f (pc+size), regs := set s.regs (num d) (got ch s.mem x.toNat) })
    (ha : Rel E.w a x) (hcl : Known E.w a) (hl : Mem.loadv ch m a = some v)
    (wide : Wide E rs m A e) (next : f.Flows (k+1) (A.fetched ch d) (pc+size)) :
    ∃ t, Steps E.Stop choices s ([pc].map fun p : Nat => E.at f p) t ∧
      Match E (.State (nextinstr_nf (Pregmap.set (.IR d) v rs)) m) t := by
  obtain ⟨b,o,rfl,hp⟩ := known_pointer h.data hcl hl
  have hclean := h.data.load good.fits hc hp ha hl
  have hsmall : e + A.frame < 2^63 := Nat.lt_of_lt_of_le (h.small good formed) (by decide)
  exact ⟨_,run_one (choices := choices) good h.table hsmall code h.outside h.rip h.rsp_eq hop,
    (h.fetched sp hclean.rel (fun hs => small_scalar hc hs hl) hclean got_short).flow
      (wide.assign rfl rfl fun x hx => ⟨(List.mem_filter.mp hx).1,of_decide_eq_true (List.mem_filter.mp hx).2⟩) next⟩

/-- A store through a clean address. -/
theorem Facts.data_store {E : Env} {ge : genv} (good : E.Good ge)
    (len : ∀ f ∈ E.table, f.lines.length < 2^64) {rs m s f k A e cs}
    {pc size : Nat} {ch : MemoryChunk} {a v : Val} {x y : Word} {op : Op} {m' : LCC.Mem}
    (h : Facts E rs m s f k pc A e cs) (formed : A.Formed) (hc : Chunk ch)
    (code : f.fetch pc = some ⟨size,op⟩) (choices : Nat → Flags)
    (hop : op.exec (E.at f (pc+size)) (choices 0) s = some { s with
      rip := E.at f (pc+size)
      mem := write s.mem x.toNat (digits (width ch) y.toNat) })
    (ha : Rel E.w a x) (hcl : Known E.w a) (hv : Rel E.w v y) (hst : Mem.storev ch m a v = some m')
    (source : Calls.small ch = true ∨ Clean E.w v y) (wide : Wide E rs m A e)
    (next : f.Flows (k+1) A.fresh (pc+size)) :
    ∃ t, Steps E.Stop choices s ([pc].map fun p : Nat => E.at f p) t ∧
      Match E (.State (nextinstr_nf rs) m') t := by
  obtain ⟨b,o,rfl,hp⟩ := known_target h.data hcl hst
  obtain ⟨w1,w2,hb,a,n,hpl,lo,hi⟩ := h.data.write good.fits h.mem hc hp ha hv source hst
  have hsmall : e + A.frame < 2^63 := Nat.lt_of_lt_of_le (h.small good formed) (by decide)
  obtain ⟨above,fr⟩ := Above.data (mm := s.mem) (xs := digits (width ch) y.toNat) good.fits (storev_put hst) hb hpl
    lo hi (digits_length ..)
  have hwide : Wide E (nextinstr_nf rs) m' A.fresh e :=
    wide.above good len h.stack (above e h.low) rfl rfl fun _ hx => ⟨hx,fun _ _ => rfl⟩
  refine ⟨_,run_one (choices := choices) good h.table hsmall code h.outside h.rip h.rsp_eq hop,
    (Facts.fresh (A := A) (e := e) (cs := cs) ?_ clear_flags).flow hwide next⟩
  refine ⟨h.table,?_,h.sp,rfl,regs_nf h.regs,fun _ => clear_flags,floats_nf h.floats,w1,h.bounded.store hst,w2,?_,
    h.stack.above good (above e h.low) h.low,h.low,fr formed h.frame,h.kept,h.link,h.plain,h.clean,
    h.short⟩
  · change Val.offset_ptr (rs .PC) _ = _
    rw [h.pc, next_index]
  · intro y hy hf
    have := hf _ _ _ hpl
    refine (write_other ?_).trans (h.outside y hy hf)
    rw [digits_length]
    omega

end LCC.Binary.Calls
