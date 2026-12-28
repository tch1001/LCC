/- Guarded lines: accesses through any register and comparisons of
   addresses. The certificate says nothing about the address. The condition
   on the Asm state puts it in a variable or in an active part of the
   stack, where the machine address follows from the correspondence. -/
import LCC.X86.Binary.Calls.Variable

namespace LCC.Binary.Calls

open Asm AsmexpandProof

theorem Env.Good.global {E : Env} {ge : genv} (good : E.Good ge) {b : LCC.Block}
    (h : ∃ x ∈ E.vars, x.block = b) : (E.w.place b).isSome = true := by
  obtain ⟨x,hx,rfl⟩ := h
  rw [(good.known x hx).2]
  rfl

theorem InData.placed {E : Env} {ge : genv} (good : E.Good ge) {rs : regset} {m mm b o} (h : InData E.vars rs m b)
    (sp : rs (.IR .RSP) = .Vptr E.w.stk o) (hd : Data E.w m mm) : (E.w.place b).isSome = true := by
  rcases h with h | ⟨s,p,hs,h1,h2⟩
  · exact good.global h
  · rw [sp] at hs
    cases hs
    exact hd.made b h1 h2

theorem Tame.clean {E : Env} {ge : genv} (good : E.Good ge) {rs : regset} {m mm v x o} (h : Tame E.vars rs m v)
    (sp : rs (.IR .RSP) = .Vptr E.w.stk o) (hd : Data E.w m mm) (hr : Rel E.w v x) :
    Clean E.w v x := hr.clean fun b o e => by
  subst e
  exact InData.placed good h sp hd

/-- An Asm offset as a distance below the return slot of the program. -/
theorem offset_ofs (o : Ptrofs) : o = ofs (outer - POfs.unsigned o) := by
  unfold ofs
  rw [show outer - (outer - POfs.unsigned o) = ((o.toNat : Nat) : Int) from Int.sub_sub_self ..,
    BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem Facts.stack_block {E : Env} {rs m s f k pc A e cs b p} (h : Facts E rs m s f k pc A e cs)
    (hs : rs (.IR .RSP) = .Vptr b p) : b = E.w.stk ∧ p = ofs ((e + A.frame : Nat) : Int) := by
  rw [h.sp] at hs
  injection hs with h1 h2
  exact ⟨h1.symm,h2.symm⟩

/-- RSP is inside the stack block whenever something above it is. -/
theorem ofs_inside {j : Nat} (hj : j < 2^63) (h : POfs.unsigned (ofs (j : Int)) < 2^62) :
    (j : Int) ≤ outer ∧ POfs.unsigned (ofs (j : Int)) = outer - j := by
  have := outer_eq
  by_cases hk : (j : Int) ≤ outer
  · exact ⟨hk,ofs_unsigned hk (by omega)⟩
  · exfalso
    have he : POfs.unsigned (ofs (j : Int)) = outer - j + 2^64 := by
      change ((BitVec.ofInt 64 (outer - (j : Int))).toNat : Int) = _
      rw [BitVec.toNat_ofInt, Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
      change (outer - (j : Int)) % 18446744073709551616 = outer - j + 18446744073709551616
      omega
    omega

/-- The value loaded through any register under the condition on the run. -/
theorem Facts.readable_value {E : Env} {ge : genv} (good : E.Good ge) {rs m s f k pc A e cs ch u v} {p : Word}
    (h : Facts E rs m s f k pc A e cs) (hc : Chunk ch) (fair : Readable E.vars rs m (width ch) u) (ha : Rel E.w u p)
    (hl : Mem.loadv ch m u = some v) : Rel E.w v (got ch s.mem p.toNat) := by
  cases u with
  | Vptr b o =>
    rcases fair with hg | ⟨⟨q,hs⟩,hi⟩
    · exact (h.data.load good.fits hc (hg.placed good h.sp h.data) ha hl).rel
    · obtain ⟨rfl,_⟩ := h.stack_block hs
      have hu : 0 ≤ POfs.unsigned o := Int.natCast_nonneg _
      have ho := offset_ofs o
      generalize hk : outer - POfs.unsigned o = j at ho
      subst ho
      rw [Rel.stack, slot_ofs] at ha
      rw [ha]
      have := outer_eq
      exact h.mem.stack_load good.fits h.bounded hc (by omega) (by omega) hl
  | _ => exact fair.elim

/-- The address of an access through a register which holds an address in
    the data of an active function. -/
theorem Wide.aimed {E : Env} {ge : genv} (good : E.Good ge) (len : ∀ f ∈ E.table, f.lines.length < 2^64)
    {rs m mm A e cs args result} (wide : Wide E rs m A e) (formed : A.Formed)
    (st : Stack E m mm e cs args result) {n : Nat} {a : Addrmode} (pos : 0 < n) (ha : A.Aimed n a) :
    ∃ (i : Nat) (lo hi : Int), eval_addrmode64 ge a rs = .Vptr E.w.stk (ofs (i : Int)) ∧
      Active E.table m E.w.stk A (outer - ((e + A.frame : Nat) : Int)) lo hi ∧
      lo ≤ outer - i ∧ outer - i + n ≤ hi ∧ i ≤ e + A.frame ∧ n ≤ i := by
  unfold Abs.Aimed at ha
  split at ha
  · next r c =>
    obtain ⟨x,hx,hr,hc⟩ := ha
    obtain ⟨_,r',hr',j,lo,hi,hq,act,l1,l2⟩ := wide x hx
    obtain rfl := num_inj (hr'.trans hr)
    have high := act.high good len rfl formed st
    have low := act.low
    refine ⟨(j - (c : Int)).toNat,lo,hi,?_,act,?_,?_,?_,?_⟩
    · rw [stack_address ge hq, show Int.ofNat c = (c : Int) from rfl]
      congr 2
      omega
    all_goals omega
  · exact ha.elim

theorem Facts.aimed {E : Env} {ge : genv} (good : E.Good ge) (len : ∀ f ∈ E.table, f.lines.length < 2^64)
    {rs m s f k pc A e cs} (h : Facts E rs m s f k pc A e cs) (formed : A.Formed) (wide : Wide E rs m A e)
    {n : Nat} {a : Addrmode} (pos : 0 < n) (ha : A.Aimed n a) :
    ∃ (i : Nat) (lo hi : Int), eval_addrmode64 ge a rs = .Vptr E.w.stk (ofs (i : Int)) ∧
      Active E.table m E.w.stk A (outer - ((e + A.frame : Nat) : Int)) lo hi ∧
      lo ≤ outer - i ∧ outer - i + n ≤ hi ∧ i ≤ e + A.frame ∧ n ≤ i :=
  wide.aimed good len formed h.stack pos ha

/-- Such a load reads below the return slot of the program. -/
theorem Facts.aimed_readable {E : Env} {ge : genv} (good : E.Good ge) (len : ∀ f ∈ E.table, f.lines.length < 2^64)
    {rs m s f k pc A e cs} (h : Facts E rs m s f k pc A e cs) (formed : A.Formed) (wide : Wide E rs m A e)
    {ch : MemoryChunk} {a : Addrmode} {v : Val} (hc : Chunk ch) (ha : A.Aimed (width ch) a)
    (hl : Mem.loadv ch m (eval_addrmode64 ge a rs) = some v) :
    Readable E.vars rs m (width ch) (eval_addrmode64 ge a rs) := by
  obtain ⟨i,lo,hi,he,act,l1,l2,_,_⟩ := h.aimed good len formed wide hc.width.1 ha
  rw [he] at hl ⊢
  have high := act.high good len rfl formed h.stack
  have hsmall := h.small good formed
  have := (h.bounded.coordinate (loadv_inv hl).1 (by omega) (by omega)).1
  have hu := ofs_unsigned this (by omega)
  exact .inr ⟨⟨_,h.sp⟩,by rw [hu]; omega⟩

theorem Facts.readAny_step {E : Env} {ge : genv} (good : E.Good ge)
    (len : ∀ f ∈ E.table, f.lines.length < 2^64) {rs m s f k A e cs fn}
    {pc size : Nat} {i d ch a x rs' m'} (h : Facts E rs m s f k pc A e cs) (formed : A.Formed)
    (fair : Fair E.table E.vars ge rs m A i ∨ A.Aimed (width ch) a) (form : access i = some (.load d ch,a))
    (place : address a = some x) (code : f.fetch pc = some ⟨size,loadOp ch (num d) x⟩)
    (sp : d ≠ .RSP) (wide : Wide E rs m A e) (next : f.Flows (k+1) (A.loaded ch d none) (pc+size))
    (hx : exec ge fn i rs m = .Next rs' m') (choices : Nat → Flags) :
    ∃ t, Steps E.Stop choices s ([pc].map fun p : Nat => E.at f p) t ∧ Match E (.State rs' m') t := by
  obtain ⟨hc,hex⟩ := access_load form
  rw [hex] at hx
  obtain ⟨v,hl,rfl,rfl⟩ := exec_load_inv hx
  have fair : Readable E.vars rs m' (width ch) (eval_addrmode64 ge a rs) := by
    rcases fair with fair | aim
    · unfold Fair at fair
      rw [form] at fair
      exact fair
    · exact h.aimed_readable good len formed wide hc aim hl
  have ha := address_eval ge place h.regs
  generalize eval_addrmode64 ge a rs = u at hl fair ha
  have hv : Rel E.w v (got ch s.mem (x.eval s.regs).toNat) := h.readable_value good hc fair ha hl
  have hsmall : e + A.frame < 2^63 := Nat.lt_of_lt_of_le (h.small good formed) (by decide)
  have scalar : Calls.small ch = true → Scalar v := fun hs => by
    cases u with
    | Vptr b o => exact small_scalar hc hs hl
    | _ => exact fair.elim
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
    · exact .inr ⟨rfl,scalar hs⟩
  · intro r hr
    rcases extra_mem hr with hr | ⟨rfl,hs⟩
    · exact .inl (other_mem hr)
    · rcases hs with hs | ⟨_,_,he⟩
      · exact .inr ⟨rfl,(scalar hs).clean hv⟩
      · exact nomatch he

/-- A store to the data of an active function. -/
theorem Facts.range_store {E : Env} {ge : genv} (good : E.Good ge)
    (len : ∀ f ∈ E.table, f.lines.length < 2^64) {rs m s f k A e cs}
    {pc size : Nat} {op : Op} {ch v m'} {x y : Word} {j : Nat} {lo hi : Int}
    (h : Facts E rs m s f k pc A e cs) (formed : A.Formed)
    (deep : E.Deep (.State rs m)) (hc : Chunk ch)
    (active : Active E.table m E.w.stk A (outer - ((e + A.frame : Nat) : Int)) lo hi)
    (h1 : lo ≤ outer - j) (h2 : outer - j + width ch ≤ hi)
    (code : f.fetch pc = some ⟨size,op⟩) (choices : Nat → Flags)
    (hop : op.exec (E.at f (pc+size)) (choices 0) s = some { s with
      rip := E.at f (pc+size)
      mem := write s.mem x.toNat (digits (width ch) y.toNat) })
    (ha : Rel E.w (.Vptr E.w.stk (ofs (j : Int))) x) (hv : Rel E.w v y)
    (hst : Mem.storev ch m (.Vptr E.w.stk (ofs (j : Int))) v = some m')
    (wide : Wide E rs m A e) (next : f.Flows (k+1) A.fresh (pc+size)) :
    ∃ t, Steps E.Stop choices s ([pc].map fun p : Nat => E.at f p) t ∧
      Match E (.State (nextinstr_nf rs) m') t := by
  have hsmall := h.small good formed
  have hw := hc.width
  have := outer_eq
  have hlow := active.low
  have high := active.high good len rfl formed h.stack
  have hd : j ≤ E.w.depth := h.backed good formed deep (by omega) hst
  have hx : x.toNat = E.w.top - j := by
    rw [Rel.stack, slot_ofs] at ha
    rw [ha, position_toNat good.fits hd]
  obtain ⟨w1,w2,w3,w4,_⟩ := written good h.mem h.bounded h.data h.outside hc (by omega) hd hv hst
  have hput := storev_put hst
  have hlen : (encode_val ch v).length = width ch := by rw [encode_val_length, hc.size]
  obtain ⟨fr,st⟩ := active.write good len (n := width ch) (xs := digits (width ch) y.toNat)
    h.bounded hput hlen (digits_length ..) hd (by omega) (by omega) rfl formed h.low h.frame h.stack
  have hwide : Wide E (nextinstr_nf rs) m' A.fresh e :=
    wide.stays good len active hput hlen hd (by omega) (by omega) formed h.low h.stack rfl rfl
      fun _ hx => ⟨hx,fun _ _ => rfl⟩
  have go := run_one (choices := choices) good h.table (show e + A.frame < 2^63 by omega) code h.outside h.rip
    h.rsp_eq hop
  rw [hx] at go
  refine ⟨_,go,(Facts.fresh (A := A) (e := e) (cs := cs) ?_ clear_flags).flow hwide next⟩
  refine ⟨h.table,?_,h.sp,rfl,regs_nf h.regs,fun _ => clear_flags,floats_nf h.floats,w1,w2,w3,w4,st,h.low,fr,h.kept,
    h.link,h.plain,h.clean,h.short⟩
  change Val.offset_ptr (rs .PC) _ = _
  rw [h.pc, next_index]

/-- The data of an active function which holds the bytes of an access, as
    the certificate knows it. -/
def Env.Ranged (E : Env) (m : LCC.Mem) (A : Abs) (e n : Nat) (u : Val) : Prop :=
  ∃ (i : Nat) (lo hi : Int), u = .Vptr E.w.stk (ofs (i : Int)) ∧
    Active E.table m E.w.stk A (outer - ((e + A.frame : Nat) : Int)) lo hi ∧
    lo ≤ outer - i ∧ outer - i + n ≤ hi

/-- A store through any register, under the condition on the run or to data
    which the certificate knows. -/
theorem Facts.any_store {E : Env} {ge : genv} (good : E.Good ge)
    (len : ∀ f ∈ E.table, f.lines.length < 2^64) {rs m s f k A e cs}
    {pc size : Nat} {op : Op} {ch u v m'} {x y : Word} (h : Facts E rs m s f k pc A e cs) (formed : A.Formed)
    (deep : E.Deep (.State rs m)) (hc : Chunk ch)
    (fair : Writable E.table E.vars rs m A ch v u ∨ E.Ranged m A e (width ch) u)
    (code : f.fetch pc = some ⟨size,op⟩) (choices : Nat → Flags)
    (hop : op.exec (E.at f (pc+size)) (choices 0) s = some { s with
      rip := E.at f (pc+size)
      mem := write s.mem x.toNat (digits (width ch) y.toNat) })
    (ha : Rel E.w u x) (hv : Rel E.w v y) (hst : Mem.storev ch m u v = some m')
    (wide : Wide E rs m A e) (next : f.Flows (k+1) A.fresh (pc+size)) :
    ∃ t, Steps E.Stop choices s ([pc].map fun p : Nat => E.at f p) t ∧
      Match E (.State (nextinstr_nf rs) m') t := by
  rcases fair with fair | ⟨i,lo,hi,rfl,active,h1,h2⟩
  rotate_left
  · exact h.range_store good len formed deep hc active h1 h2 code choices hop ha hv hst wide next
  cases u with
  | Vptr b o =>
    rcases fair with ⟨hg,source⟩ | ⟨p,lo,hi,hs,active,h1,h2⟩
    · exact h.data_store good len formed hc code choices hop ha (.inl (hg.placed good h.sp h.data)) hv hst
        (source.imp_right fun hs => hs.clean good h.sp h.data hv) wide next
    · obtain ⟨rfl,rfl⟩ := h.stack_block hs
      have hu : 0 ≤ POfs.unsigned o := Int.natCast_nonneg _
      have hsmall := h.small good formed
      have hz := hc.chunk
      have hw := hc.width
      have := outer_eq
      have hblock : POfs.unsigned o + size_chunk ch ≤ 8388608 := (h.bounded.access (storev_inv hst).1).2
      have hlow := active.low
      have hp := ofs_inside (j := e + A.frame) (by omega) (by omega)
      rw [hp.2] at active
      have high := active.high good len rfl formed h.stack
      have ho : o = ofs (((outer - POfs.unsigned o).toNat : Nat) : Int) :=
        (offset_ofs o).trans (congrArg ofs (by omega))
      generalize hj : (outer - POfs.unsigned o).toNat = j at ho
      rw [ho] at hst ha
      exact h.range_store good len formed deep hc active (by omega) (by omega) code choices hop ha hv hst wide next
  | _ => exact fair.elim

theorem Facts.writeAny_step {E : Env} {ge : genv} (good : E.Good ge)
    (len : ∀ f ∈ E.table, f.lines.length < 2^64) {rs m s f k A e cs fn}
    {pc size : Nat} {i r ch a x rs' m'} (h : Facts E rs m s f k pc A e cs) (formed : A.Formed)
    (deep : E.Deep (.State rs m)) (fair : Fair E.table E.vars ge rs m A i ∨ A.Aimed (width ch) a)
    (form : access i = some (.store r ch,a)) (place : address a = some x)
    (code : f.fetch pc = some ⟨size,storeOp ch x (num r)⟩) (wide : Wide E rs m A e)
    (next : f.Flows (k+1) A.fresh (pc+size))
    (hx : exec ge fn i rs m = .Next rs' m') (choices : Nat → Flags) :
    ∃ t, Steps E.Stop choices s ([pc].map fun p : Nat => E.at f p) t ∧ Match E (.State rs' m') t := by
  obtain ⟨hc,hex⟩ := access_store form
  rw [hex] at hx
  obtain ⟨hst,rfl⟩ := exec_store_inv hx
  refine h.any_store good len formed deep hc ?_ code choices (storeOp_exec hc) (address_eval ge place h.regs)
    (h.regs r) hst wide next
  rcases fair with fair | aim
  · unfold Fair at fair
    rw [form] at fair
    exact .inl fair
  · obtain ⟨i,lo,hi,he,act,l1,l2,_,_⟩ := h.aimed good len formed wide hc.width.1 aim
    exact .inr ⟨i,lo,hi,he,act,l1,l2⟩

theorem Facts.compare_step {E : Env} {ge : genv} (good : E.Good ge) {rs m s f k A e cs fn}
    {pc : Nat} {i : Asm.Instruction} {ops emits pc' rs' m'} (h : Facts E rs m s f k pc A e cs)
    (formed : A.Formed) (deep : E.Deep (.State rs m))
    (checked : Fair E.table E.vars ge rs m A i ∨ settled E.vars A i = true) (kind : scalars i ≠ []) (low : lower i = some ops) (code : f.follows ops pc = some (emits,pc'))
    (sp : rsp ∉ touched i ops) (blind : A.stale = true → consults i = false) (wide : Wide E rs m A e)
    (next : f.Flows (k+1) (A.after i ops) pc')
    (hx : exec ge fn i rs m = .Next rs' m') (choices : Nat → Flags) :
    ∃ t, Steps E.Stop choices s (emits.map fun p : Nat => E.at f p) t ∧ Match E (.State rs' m') t := by
  rcases checked with fair | hs
  rotate_left
  · obtain ⟨hs,hj⟩ := Bool.and_eq_true_iff.mp hs
    refine h.lowered_step good formed wide low code sp blind (.inr fun r hr => ?_) (fun a b e => ?_) next hx choices
    · rcases of_decide_eq_true (List.all_eq_true.mp hs r hr) with hr | hr
      · exact h.clean r hr
      · exact (h.plain r hr).clean (h.regs r)
    · subst e
      unfold Unjoined
      split
      · next c _ _ _ hp hq =>
        rcases Bool.or_eq_true_iff.mp hj with hj | hj
        · rcases of_decide_eq_true hj with hj | hj
          · exact (h.plain a hj _ _ hp).elim
          · exact (h.plain b hj _ _ hq).elim
        · refine .inr (.inl ?_)
          rw [good.joined]
          cases hv : Calls.joined E.vars c with
          | false => rfl
          | true =>
            obtain ⟨v,hv,he⟩ := List.any_eq_true.mp hv
            have hb := of_decide_eq_true (Bool.and_eq_true_iff.mp he).1
            have := List.all_eq_true.mp hj v hv
            rw [hb] at this
            simp_all
      · trivial
  unfold Fair at fair
  have : access i = none := by cases i <;> first | rfl | exact absurd rfl kind
  rw [this] at fair
  refine h.lowered_step good formed wide low code sp blind (.inl fun r hr => ?_) (fun a b e => ?_) next hx choices
  case refine_2 =>
    have := fair.2.2.1 a b e
    unfold Parted at this
    unfold Unjoined
    split
    · next hp hq =>
      rw [hp, hq] at this
      rw [good.joined, good.joined]
      exact this
    · trivial
  have hr : Comparable E.vars rs m (rs (.IR r)) := fair.1 r hr
  cases hv : rs (.IR r) with
  | Vptr b o =>
    rw [hv] at hr
    rcases hr with hg | ⟨p,hs,h1,h2⟩
    · exact .inl (hg.placed good h.sp h.data)
    · obtain ⟨rfl,rfl⟩ := h.stack_block hs
      have hsmall := h.small good formed
      have := outer_eq
      obtain ⟨h3,h4⟩ := ofs_inside (j := e + A.frame) (by omega) (by omega)
      refine .inr ⟨rfl,?_,h2⟩
      rcases deep with hd | hd
      · omega
      · have := shallow_ofs (hd _ _ h.sp) (by omega)
        omega
  | _ => trivial

/-- Truncation of a number whose upper half is zero. -/
theorem Facts.narrow_step {E : Env} {ge : genv} (good : E.Good ge) {rs m s f k A e cs fn}
    {pc : Nat} {d rs' m'} (h : Facts E rs m s f k pc A e cs) (formed : A.Formed)
    (fair : Fair E.table E.vars ge rs m A (.Pmovls_rr d)) (sp : d ≠ .RSP) (wide : Wide E rs m A e)
    (next : f.Flows (k+1) (({ A with short := num d :: A.short } : Abs).after (.Pmovls_rr d) []) pc)
    (hx : exec ge fn (.Pmovls_rr d) rs m = .Next rs' m') (choices : Nat → Flags) :
    ∃ t, Steps E.Stop choices s ([].map fun p : Nat => E.at f p) t ∧ Match E (.State rs' m') t := by
  have small : (s.regs (num d)).toNat < 2^32 := by
    have h1 : Narrow (rs (.IR d)) := fair.2.2.2.2.2 d rfl
    have h2 := h.regs d
    unfold Narrow at h1
    split at h1
    · next n hn => rw [hn] at h2; rw [show s.regs (num d) = n from h2]; exact h1
    · exact h1.elim
  have h' : Facts E rs m s f k pc { A with short := num d :: A.short } e cs := { h with
    frame := ⟨h.frame.saved,h.frame.value,h.frame.slot,h.frame.spill⟩
    short := fun r hr hs => by
      rcases List.mem_cons.mp hr with rfl | hr
      · exact small
      · exact h.short r hr hs }
  have wide' : Wide E rs m { A with short := num d :: A.short } e :=
    wide.move rfl rfl fun _ hx => ⟨hx,fun _ _ => rfl⟩
  exact h'.plain_step good formed wide' (ops := []) (emits := []) rfl rfl
    (fun hr => sp (num_inj (List.mem_singleton.mp hr).symm)) (fun _ => rfl) (fun _ hr => absurd hr List.not_mem_nil) next hx choices

/-- The address of a symbol taken from the global offset table, which the
    linker turned into an address relative to RIP. -/
theorem Facts.symbol_step {E : Env} {ge : genv} (good : E.Good ge) {rs m s f k A e cs fn}
    {pc size : Nat} {d id disp rs' m'} (h : Facts E rs m s f k pc A e cs) (formed : A.Formed)
    (code : f.fetch pc = some ⟨size,.rip (.lea (num d)) disp⟩)
    (place : Refers E.table E.vars f id POfs.zero (pc+size) disp) (sp : d ≠ .RSP)
    (wide : Wide E rs m A e) (next : f.Flows (k+1) (A.fetched .Mint64 d) (pc+size))
    (hx : exec ge fn (.Pmov_rs d id) rs m = .Next rs' m') (choices : Nat → Flags) :
    ∃ t, Steps E.Stop choices s ([pc].map fun p : Nat => E.at f p) t ∧ Match E (.State rs' m') t := by
  cases hx
  have hcl := symbol_known good place
  have hsmall : e + A.frame < 2^63 := Nat.lt_of_lt_of_le (h.small good formed) (by decide)
  exact ⟨_,run_one (choices := choices) good h.table hsmall code h.outside h.rip h.rsp_eq rfl,
    (h.fetched (ch := .Mint64) sp hcl.rel nofun hcl fun e => absurd rfl e).flow wide.fetched next⟩

/-- The address of a symbol which the image does not define. -/
theorem Facts.outside_step {E : Env} {ge : genv} (good : E.Good ge) {rs m s f k A e cs fn}
    {pc size : Nat} {d id disp rs' m'} (h : Facts E rs m s f k pc A e cs) (formed : A.Formed)
    (code : f.fetch pc = some ⟨size,.rip (.load .b8 false (num d)) disp⟩)
    (undefined : ∀ v ∈ E.vars, v.id ≠ id) (sp : d ≠ .RSP)
    (wide : Wide E rs m A e) (next : f.Flows (k+1) (A.loaded .Mint64 d none) (pc+size))
    (hx : exec ge fn (.Pmov_rs d id) rs m = .Next rs' m') (choices : Nat → Flags) :
    ∃ t, Steps E.Stop choices s ([pc].map fun p : Nat => E.at f p) t ∧ Match E (.State rs' m') t := by
  cases hx
  have hsmall : e + A.frame < 2^63 := Nat.lt_of_lt_of_le (h.small good formed) (by decide)
  have hv : ∀ x, Rel E.w (Genv.symbol_address ge id POfs.zero) x := by
    intro x
    unfold Genv.symbol_address
    split
    · next b hs =>
      intro a ha
      rw [good.absent id b hs undefined] at ha
      exact nomatch ha
    · trivial
  refine ⟨_,run_one (choices := choices) good h.table hsmall code h.outside h.rip h.rsp_eq rfl,
    (h.assign (B := A.loaded .Mint64 d none) sp (hv _) ⟨rfl,rfl,rfl,rfl⟩ ?_ ?_ ?_ ?_
      fun r hr => loaded_short (ch := .Mint64) (fun h => absurd rfl h) hr).flow
      (wide.assign rfl rfl fun x hx => ⟨(List.mem_filter.mp hx).1,of_decide_eq_true (List.mem_filter.mp hx).2⟩) next⟩
  · intro r hr
    unfold Abs.loaded at hr
    dsimp only at hr
    split at hr
    · next hs => obtain ⟨_,_,_,_,he⟩ := hs; exact nomatch he
    · exact .inl (other_mem hr)
  · intro hk
    change (if d = .RAX then _ else A.link) = true at hk
    split at hk
    · obtain ⟨_,he,_⟩ := of_decide_eq_true hk; exact nomatch he
    · next hd => exact .inl ⟨hd,hk⟩
  · intro r hr
    rcases extra_mem hr with hr | ⟨_,hs⟩
    · exact .inl (other_mem hr)
    · exact nomatch hs
  · intro r hr
    rcases extra_mem hr with hr | ⟨_,hs⟩
    · exact .inl (other_mem hr)
    · rcases hs with hs | ⟨_,_,he⟩
      · exact nomatch hs
      · exact nomatch he

/-- The same when the linker inserted the address itself. This is right at
    the address for which the image was linked. -/
theorem Facts.absolute_step {E : Env} {ge : genv} (good : E.Good ge) {rs m s f k A e cs fn}
    {pc size : Nat} {d id a rs' m'} (h : Facts E rs m s f k pc A e cs) (formed : A.Formed)
    (code : f.fetch pc = some ⟨size,.literal (num d) (BitVec.ofNat 64 a)⟩)
    (place : Named E.table E.vars id a) (fixed : f.fixed = true) (sp : d ≠ .RSP)
    (wide : Wide E rs m A e) (next : f.Flows (k+1) (A.fetched .Mint64 d) (pc+size))
    (hx : exec ge fn (.Pmov_rs d id) rs m = .Next rs' m') (choices : Nat → Flags) :
    ∃ t, Steps E.Stop choices s ([pc].map fun p : Nat => E.at f p) t ∧ Match E (.State rs' m') t := by
  cases hx
  have hcl := named_clean good place POfs.zero
  rw [good.still f h.table fixed, Nat.zero_add, show BitVec.ofNat 64 a + POfs.zero = _ from BitVec.add_zero _] at hcl
  have hsmall : e + A.frame < 2^63 := Nat.lt_of_lt_of_le (h.small good formed) (by decide)
  exact ⟨_,run_one (choices := choices) good h.table hsmall code h.outside h.rip h.rsp_eq rfl,
    (h.fetched (ch := .Mint64) sp hcl.rel nofun hcl fun e => absurd rfl e).flow wide.fetched next⟩

end LCC.Binary.Calls
