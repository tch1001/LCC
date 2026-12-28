/- Lines which load, store or modify vector registers through memory. What
   they leave in a vector register is never relied upon, except that it
   corresponds to the value in Asm. So the facts of a line do not change,
   other than by a store to a slot of the frame. -/
import LCC.X86.Binary.Calls.Pointer

namespace LCC.Binary.Calls

open Asm AsmexpandProof

theorem accessV_load {i d ch a} (h : accessV i = some (true,d,ch,a)) :
    Chunk ch ∧ (piece ch).2 = false ∧ ∀ ge f rs m, exec ge f i rs m = exec_load ge ch m a rs (.FR d) := by
  cases i
  case Pmovsd_fm | Pmovss_fm | Pmovsd_fm_a =>
    cases h; exact ⟨by simp [Chunk],rfl,fun _ _ _ _ => rfl⟩
  all_goals exact nomatch h

theorem accessV_store {i r ch a} (h : accessV i = some (false,r,ch,a)) :
    Chunk ch ∧ ∀ ge f rs m, exec ge f i rs m = exec_store ge ch m a rs (.FR r) [] := by
  cases i
  case Pmovsd_mf | Pmovss_mf | Pmovsd_mf_a =>
    cases h; exact ⟨by simp [Chunk],fun _ _ _ _ => rfl⟩
  all_goals exact nomatch h

theorem accessV_access {i x} (h : accessV i = some x) : access i = none := by
  cases i <;> first | rfl | exact nomatch h

theorem exec_loadV_inv {ge ch m a rs d rs' m'} (h : exec_load ge ch m a rs (.FR d) = .Next rs' m') :
    ∃ v, Mem.loadv ch m (eval_addrmode64 ge a rs) = some v ∧
      rs' = nextinstr_nf (Pregmap.set (.FR d) v rs) ∧ m' = m := by
  unfold exec_load at h
  split at h
  · next v hv => cases h; exact ⟨v,hv,rfl,rfl⟩
  · contradiction

theorem exec_storeV_inv {ge ch m a rs r rs' m'} (h : exec_store ge ch m a rs (.FR r) [] = .Next rs' m') :
    Mem.storev ch m (eval_addrmode64 ge a rs) (rs (.FR r)) = some m' ∧ rs' = nextinstr_nf rs := by
  unfold exec_store at h
  split at h
  · next v hv => cases h; exact ⟨hv,rfl⟩
  · contradiction

/-- All facts after an instruction which changes one vector register. -/
theorem Facts.assignV {E : Env} {rs rs' m s f k A e cs} {pc : Nat} {pc' : Int} {d : Freg} {v : Val} {x : Word}
    (h : Facts E rs m s f k pc A e cs) (hv : Rel E.w v x) (hd : rs' (.FR d) = v)
    (other : ∀ r, r ≠ d → rs' (.FR r) = rs (.FR r)) (ints : ∀ r, rs' (.IR r) = rs (.IR r))
    (hp : rs' .PC = Val.offset_ptr (rs .PC) POfs.one) (flags : A.stale = false → FlagRel rs' s.flags) :
    Facts E rs' m { s with rip := E.at f pc', xmm := set s.xmm (fnum d) x } f (k+1) pc' A e cs := by
  refine ⟨h.table,?_,by rw [ints]; exact h.sp,rfl,fun r => by rw [ints]; exact h.regs r,flags,?_,h.mem,h.bounded,
    h.data,h.outside,h.stack,h.low,h.frame,⟨h.kept.1,fun r hr => (ints r).trans (h.kept.2 r hr)⟩,
    fun hl => (ints _).trans (h.link hl),fun r hr => by rw [ints]; exact h.plain r hr,
    fun r hr => by rw [ints]; exact h.clean r hr,h.short⟩
  · rw [hp, h.pc, next_index]
  · intro r
    dsimp only
    by_cases hr : r = d
    · subst r
      rw [hd, show set s.xmm (fnum d) x (fnum d) = x from if_pos rfl]
      exact hv
    · rw [other r hr, show set s.xmm (fnum d) x (fnum r) = s.xmm (fnum r) from set_other fun e => hr (fnum_inj e)]
      exact h.floats r

theorem Facts.loadedV {E : Env} {rs m s f k A e cs} {pc : Nat} {pc' : Int} {d : Freg} {v : Val} {x : Word}
    (h : Facts E rs m s f k pc A e cs) (hv : Rel E.w v x) :
    Facts E (nextinstr_nf (Pregmap.set (.FR d) v rs)) m { s with rip := E.at f pc', xmm := set s.xmm (fnum d) x }
      f (k+1) pc' A.fresh e cs :=
  (h.assignV (rs' := nextinstr_nf (Pregmap.set (.FR d) v rs)) hv (if_pos rfl) (fun _ hr => if_neg fun e => hr (Preg.FR.inj e)) (fun _ => rfl) rfl
    fun _ => clear_flags).fresh clear_flags

/-- An assignment to a vector register leaves the ranges. -/
theorem Wide.setV {E : Env} {rs rs' : regset} {m A B e} {d : Freg} {v : Val} (h : Wide E rs m A e)
    (hr : ∀ r : Ireg, rs' (.IR r) = Pregmap.set (.FR d) v rs (.IR r)) (hf : B.frame = A.frame)
    (ha : B.area = A.area) (hw : B.wide = A.wide) : Wide E rs' m B e :=
  h.move hf ha fun _ hx => ⟨hw ▸ hx,fun r _ => (hr r).trans (if_neg nofun)⟩

/-! ## Addresses -/

/-- The machine address of an operand in a variable. -/
theorem Global.found {E : Env} {ge : genv} (good : E.Good ge) {rs m s f k A e cs} {pc size : Nat} {mv a op}
    (p : Global E.table E.vars f A (pc+size) mv a op) (h : Facts E rs m s f k pc A e cs) (choice : Flags) :
    ∃ x : Word, op.exec (E.at f (pc+size)) choice s = some (mv.exec x { s with rip := E.at f (pc+size) }) ∧
      Rel E.w (eval_addrmode64 ge a rs) x ∧ Known E.w (eval_addrmode64 ge a rs) := by
  cases p with
  | data place clean =>
    exact ⟨_,rfl,address_eval ge place h.regs,address_known place fun r hr => (h.clean r (clean r hr)).1⟩
  | symbol place =>
    have hcl := symbol_place good place rs
    exact ⟨_,rfl,hcl.rel,hcl.1⟩

/-- The machine loads the value of Asm. -/
theorem Local.value {E : Env} {ge : genv} (good : E.Good ge) {rs m s f k A e cs} {pc size : Nat} {mv ch a op v}
    (p : Local E.table E.vars f A (pc+size) (width ch) mv a op) (h : Facts E rs m s f k pc A e cs)
    (formed : A.Formed) (hc : Chunk ch) (hl : Mem.loadv ch m (eval_addrmode64 ge a rs) = some v) (choice : Flags) :
    ∃ x : Word, op.exec (E.at f (pc+size)) choice s = some (mv.exec x { s with rip := E.at f (pc+size) }) ∧
      Rel E.w v (got ch s.mem x.toNat) := by
  have hsmall := h.small good formed
  cases p with
  | own inside =>
    next o =>
    rw [stack_address ge h.sp,
      show ((e + A.frame : Nat) : Int) - (o : Int) = ((e + A.frame - o : Nat) : Int) by omega] at hl
    exact ⟨_,rfl,(h.stack_value good hc (b := .RSP) (o := o) (j := e + A.frame - o)
      (by rw [h.sp]; congr 2; omega) (by omega) (by omega) hl).2⟩
  | argument linked inside =>
    next o =>
    have hw := hc.width.1
    have harg := h.stack.arguments (by omega)
    rw [stack_address ge (h.link linked),
      show (e : Int) - 8 - (o : Int) = ((e - 8 - o : Nat) : Int) by omega] at hl
    exact ⟨_,rfl,(h.stack_value good hc (b := .RAX) (o := o) (j := e - 8 - o)
      (by rw [h.link linked]; congr 2; omega) (by omega) (by omega) hl).2⟩
  | global p =>
    obtain ⟨x,hx,hr,hk⟩ := p.found good h choice
    refine ⟨x,hx,?_⟩
    generalize eval_addrmode64 ge a rs = u at hl hr hk
    obtain ⟨b,o,rfl,hp⟩ := known_pointer h.data hk hl
    exact (h.data.load good.fits hc hp hr hl).rel

/-! ## Steps -/

theorem moveV_load {ch d p s} (h : (piece ch).2 = false) :
    (moveV true ch d).exec p s = { s with xmm := set s.xmm (fnum d) (got ch s.mem p.toNat) } := by
  unfold got
  rw [h]
  rfl

theorem Facts.loadV_step {E : Env} {ge : genv} (good : E.Good ge) {rs m s f k A e cs fn}
    {pc size : Nat} {i d ch a op rs' m'} (h : Facts E rs m s f k pc A e cs) (formed : A.Formed)
    (form : accessV i = some (true,d,ch,a)) (code : f.fetch pc = some ⟨size,op⟩)
    (place : Local E.table E.vars f A (pc+size) (width ch) (moveV true ch d) a op)
    (wide : Wide E rs m A e) (next : f.Flows (k+1) A.fresh (pc+size))
    (hx : exec ge fn i rs m = .Next rs' m') (choices : Nat → Flags) :
    ∃ t, Steps E.Stop choices s ([pc].map fun p : Nat => E.at f p) t ∧ Match E (.State rs' m') t := by
  obtain ⟨hc,hs,hex⟩ := accessV_load form
  rw [hex] at hx
  obtain ⟨v,hl,rfl,rfl⟩ := exec_loadV_inv hx
  obtain ⟨x,hop,hv⟩ := place.value good h formed hc hl (choices 0)
  rw [moveV_load hs] at hop
  have hsmall : e + A.frame < 2^63 := Nat.lt_of_lt_of_le (h.small good formed) (by decide)
  exact ⟨_,run_one (choices := choices) good h.table hsmall code h.outside h.rip h.rsp_eq hop,
    (h.loadedV hv).flow (wide.setV (d := d) (v := v) (fun _ => rfl) rfl rfl rfl) next⟩

theorem Facts.storeV_step {E : Env} {ge : genv} (good : E.Good ge)
    (len : ∀ f ∈ E.table, f.lines.length < 2^64) {rs m s f k A e cs fn}
    {pc size : Nat} {i r ch a op rs' m'} (h : Facts E rs m s f k pc A e cs) (formed : A.Formed)
    (form : accessV i = some (false,r,ch,a)) (code : f.fetch pc = some ⟨size,op⟩)
    (place : Global E.table E.vars f A (pc+size) (moveV false ch r) a op) (source : Calls.small ch = true)
    (wide : Wide E rs m A e) (next : f.Flows (k+1) A.fresh (pc+size))
    (hx : exec ge fn i rs m = .Next rs' m') (choices : Nat → Flags) :
    ∃ t, Steps E.Stop choices s ([pc].map fun p : Nat => E.at f p) t ∧ Match E (.State rs' m') t := by
  obtain ⟨hc,hex⟩ := accessV_store form
  rw [hex] at hx
  obtain ⟨hst,rfl⟩ := exec_storeV_inv hx
  obtain ⟨x,hop,ha,hk⟩ := place.found good h (choices 0)
  exact h.data_store good len formed hc code choices hop ha hk (h.floats r) hst (.inl source) wide next

theorem Facts.spillV_step {E : Env} {ge : genv} (good : E.Good ge)
    (len : ∀ f ∈ E.table, f.lines.length < 2^64) {rs m s f k A e cs fn}
    {pc size : Nat} {i r ch rs' m'} {o : Nat} (h : Facts E rs m s f k pc A e cs) (formed : A.Formed)
    (deep : E.Deep (.State rs m))
    (form : accessV i = some (false,r,ch,.Addrmode (some .RSP) none (.inl (o : Nat))))
    (code : f.fetch pc = some ⟨size,.move (moveV false ch r) ⟨some rsp,none,(o : Nat)⟩⟩)
    (clear : A.Clear o (width ch)) (wide : Wide E rs m A e) (next : f.Flows (k+1) (A.spilled ch o) (pc+size))
    (hx : exec ge fn i rs m = .Next rs' m') (choices : Nat → Flags) :
    ∃ t, Steps E.Stop choices s ([pc].map fun p : Nat => E.at f p) t ∧ Match E (.State rs' m') t := by
  obtain ⟨hc,hex⟩ := accessV_store form
  rw [hex] at hx
  obtain ⟨hst,rfl⟩ := exec_storeV_inv hx
  refine h.stack_store (B := A.spilled ch o) good len formed deep hc code choices rfl (h.floats r) clear hst
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ (fun _ _ h => .inl h) (fun _ h => .inl h) ?_ wide ⟨rfl,fun _ hx => hx⟩ next
  intro p hp
  change p ∈ (if _ then _ else _) at hp
  split at hp
  · next hs => exact .inr ⟨hp,.inr (.inr (.inl hs))⟩
  · obtain ⟨hp,hn⟩ := List.mem_filter.mp hp
    have hn := of_decide_eq_true hn
    exact .inr ⟨hp,by have := hc.width; omega⟩

theorem Facts.anyV_step {E : Env} {ge : genv} (good : E.Good ge)
    (len : ∀ f ∈ E.table, f.lines.length < 2^64) {rs m s f k A e cs fn}
    {pc size : Nat} {i load r ch a x rs' m'} (h : Facts E rs m s f k pc A e cs) (formed : A.Formed)
    (deep : E.Deep (.State rs m)) (fair' : Fair E.table E.vars ge rs m A i ∨ A.Aimed (width ch) a)
    (form : accessV i = some (load,r,ch,a)) (place : address a = some x)
    (code : f.fetch pc = some ⟨size,.move (moveV load ch r) x⟩) (wide : Wide E rs m A e)
    (next : f.Flows (k+1) A.fresh (pc+size))
    (hx : exec ge fn i rs m = .Next rs' m') (choices : Nat → Flags) :
    ∃ t, Steps E.Stop choices s ([pc].map fun p : Nat => E.at f p) t ∧ Match E (.State rs' m') t := by
  have fair : Fair E.table E.vars ge rs m A i → if load then Readable E.vars rs m (width ch) (eval_addrmode64 ge a rs)
      else Writable E.table E.vars rs m A ch (rs (.FR r)) (eval_addrmode64 ge a rs) := fun fair => by
    unfold Fair at fair
    rw [accessV_access form] at fair
    exact fair.2.2.2.2.1 _ _ _ _ form
  have ha := address_eval ge place h.regs
  cases load with
  | true =>
    obtain ⟨hc,hs,hex⟩ := accessV_load form
    rw [hex] at hx
    obtain ⟨v,hl,rfl,rfl⟩ := exec_loadV_inv hx
    have fair := fair'.elim fair fun aim => h.aimed_readable good len formed wide hc aim hl
    have hsmall : e + A.frame < 2^63 := Nat.lt_of_lt_of_le (h.small good formed) (by decide)
    have hv := h.readable_value good hc fair ha hl
    have hop : Op.exec (.move (moveV true ch r) x) (E.at f (pc+size)) (choices 0) s = some { s with
      rip := E.at f (pc+size), xmm := set s.xmm (fnum r) (got ch s.mem (x.eval s.regs).toNat) } :=
        congrArg some (moveV_load hs)
    exact ⟨_,run_one (choices := choices) good h.table hsmall code h.outside h.rip h.rsp_eq hop,
      (h.loadedV hv).flow (wide.setV (d := r) (v := v) (fun _ => rfl) rfl rfl rfl) next⟩
  | false =>
    obtain ⟨hc,hex⟩ := accessV_store form
    rw [hex] at hx
    obtain ⟨hst,rfl⟩ := exec_storeV_inv hx
    refine h.any_store good len formed deep hc ?_ code choices rfl ha (h.floats r) hst wide next
    rcases fair' with fair' | aim
    · exact .inl (fair fair')
    · obtain ⟨i,lo,hi,he,act,l1,l2,_,_⟩ := h.aimed good len formed wide hc.width.1 aim
      exact .inr ⟨i,lo,hi,he,act,l1,l2⟩

/-! ## Constants -/

theorem unsigned_append (xs ys : Bytes) : unsigned (xs ++ ys) = unsigned xs + 256^xs.length * unsigned ys := by
  induction xs with
  | nil => simp [unsigned]
  | cons x xs ih =>
    rw [List.cons_append, unsigned, ih, unsigned, List.length_cons, Nat.pow_succ, Nat.mul_add,
      Nat.mul_comm (256^xs.length) 256, Nat.mul_assoc]
    omega

theorem low_xor (x y : Word) : low (x ^^^ y) = low x ^^^ low y := by
  simp only [low, BitVec.setWidth_xor]

theorem low_and (x y : Word) : low (x &&& y) = low x &&& low y := by
  simp only [low, BitVec.setWidth_and]

/-- The low half of eight bytes in memory. -/
theorem low_read {m : Machine.Mem} {p : Nat} : low (BitVec.ofNat 64 (read m p 8)) = BitVec.ofNat 32 (read m p 4) := by
  have : read m p 8 = read m p 4 + 256^4 * read m (p+4) 4 := by
    unfold read
    rw [show Machine.fetch m p 8 = Machine.fetch m p 4 ++ Machine.fetch m (p+4) 4 from Machine.fetch_add m p 4 4,
      List.map_append, unsigned_append, List.length_map, Machine.fetch_length]
  rw [this]
  apply BitVec.eq_of_toNat_eq
  simp only [low, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem pooled_exec {i mv n} {x : Word} (form : pooled i = some (mv,n,x)) {ge f rs m rs' m'}
    (hx : exec ge f i rs m = .Next rs' m') {w : World} {s : State} {p : Word} (fl : FloatRel w rs s.xmm)
    (hb : ∀ k < n.bytes, s.mem (p.toNat+k) = byteOf x.toNat k) :
    ∃ d v y, mv.exec p s = { s with xmm := set s.xmm (fnum d) y } ∧ Rel w v y ∧ m' = m ∧
      rs' = nextinstr (Pregmap.set (.FR d) v rs) := by
  have h8 : n = .b8 → BitVec.ofNat 64 (read s.mem p.toNat 8) = x := by
    rintro rfl
    have : read s.mem p.toNat 8 = x.toNat % 256^8 := read_bytes hb
    rw [this, Nat.mod_eq_of_lt x.isLt, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have h4 : n = .b4 → BitVec.ofNat 32 (read s.mem p.toNat 4) = low x := by
    rintro rfl
    have : read s.mem p.toNat 4 = x.toNat % 256^4 := read_bytes hb
    rw [this]
    apply BitVec.eq_of_toNat_eq
    simp only [low, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  cases i
  case Pmovsd_fi d c =>
    cases form; cases hx
    exact ⟨d,.Vfloat c,_,rfl,h8 rfl,rfl,rfl⟩
  case Pmovss_fi d c =>
    cases form; cases hx
    exact ⟨d,.Vsingle c,_,rfl,(low_wide _).trans ((h4 rfl).trans (low_wide _)),rfl,rfl⟩
  case Pnegd d =>
    cases form; cases hx
    refine ⟨d,_,_,rfl,?_,rfl,rfl⟩
    have := fl d
    revert this
    cases rs (.FR d) <;> intro this <;> try trivial
    change s.xmm _ ^^^ BitVec.ofNat 64 (read s.mem p.toNat 8) = _
    rw [h8 rfl, to_bits_neg]
    exact congrArg (· ^^^ _) this
  case Pabsd d =>
    cases form; cases hx
    refine ⟨d,_,_,rfl,?_,rfl,rfl⟩
    have := fl d
    revert this
    cases rs (.FR d) <;> intro this <;> try trivial
    change s.xmm _ &&& BitVec.ofNat 64 (read s.mem p.toNat 8) = _
    rw [h8 rfl, to_bits_abs]
    exact congrArg (· &&& _) this
  case Pnegs d =>
    cases form; cases hx
    refine ⟨d,_,_,rfl,?_,rfl,rfl⟩
    have := fl d
    revert this
    cases rs (.FR d) <;> intro this <;> try trivial
    change low (s.xmm _ ^^^ BitVec.ofNat 64 (read s.mem p.toNat 8)) = _
    rw [low_xor, low_read, h4 rfl, to_bits_negs]
    exact congrArg (· ^^^ _) this
  case Pabss d =>
    cases form; cases hx
    refine ⟨d,_,_,rfl,?_,rfl,rfl⟩
    have := fl d
    revert this
    cases rs (.FR d) <;> intro this <;> try trivial
    change low (s.xmm _ &&& BitVec.ofNat 64 (read s.mem p.toNat 8)) = _
    rw [low_and, low_read, h4 rfl, to_bits_abss]
    exact congrArg (· &&& _) this
  all_goals exact nomatch form

theorem Facts.constant_step {E : Env} {ge : genv} (good : E.Good ge) {rs m s f k A e cs fn}
    {pc size : Nat} {i mv n x disp rs' m'} (h : Facts E rs m s f k pc A e cs) (formed : A.Formed)
    (form : pooled i = some (mv,n,x)) (code : f.fetch pc = some ⟨size,.rip mv disp⟩)
    (place : Calls.Holds f (pc+size) disp n.bytes x) (wide : Wide E rs m A e) (next : f.Flows (k+1) A (pc+size))
    (hx : exec ge fn i rs m = .Next rs' m') (choices : Nat → Flags) :
    ∃ t, Steps E.Stop choices s ([pc].map fun p : Nat => E.at f p) t ∧ Match E (.State rs' m') t := by
  obtain ⟨⟨a,ys⟩,hm,ha,hy⟩ := place
  dsimp only at ha hy
  have hmem : (a,ys) ∈ f.texts := .tail _ hm
  have hold := good.remains h.table h.outside hmem
  have hr := good.range f h.table _ hmem
  dsimp only at hold hr
  have hp : E.at f ((pc+size : Nat) : Int) + BitVec.ofInt 64 disp = BitVec.ofNat 64 (E.bias + a) := by
    rw [E.at_disp]
    unfold Env.at
    rw [← BitVec.ofInt_natCast]
    congr 1
    omega
  have len : n.bytes ≤ ys.length := by
    have := congrArg List.length hy
    rw [List.length_take, digits_length] at this
    omega
  have hn : 0 < n.bytes := by cases n <;> decide
  have hb : ∀ j < n.bytes, s.mem ((E.at f ((pc+size : Nat) : Int) + BitVec.ofInt 64 disp).toNat + j) = byteOf x.toNat j := by
    intro j hj
    rw [hp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have h1 := congrArg (·[j]?) hy
    rw [digits_get hj, List.getElem?_take, if_pos hj] at h1
    unfold Machine.Holds at hold
    rw [← hold, fetch_get (by omega)] at h1
    exact Option.some.inj h1
  obtain ⟨d,v,y,hop,hv,rfl,rfl⟩ := pooled_exec (s := { s with rip := E.at f ((pc+size : Nat) : Int) }) form hx h.floats hb
  have hsmall : e + A.frame < 2^63 := Nat.lt_of_lt_of_le (h.small good formed) (by decide)
  refine ⟨_,run_one (choices := choices) good h.table hsmall code h.outside h.rip h.rsp_eq (congrArg some hop),?_⟩
  exact (h.assignV (rs' := nextinstr (Pregmap.set (.FR d) v rs)) hv (if_pos rfl) (fun _ hr => if_neg fun e => hr (Preg.FR.inj e)) (fun _ => rfl) rfl
    fun hb c n h' => h.flags hb c n h').flow (wide.setV (d := d) (v := v) (fun _ => rfl) rfl rfl rfl) next

end LCC.Binary.Calls
