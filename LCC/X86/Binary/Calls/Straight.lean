/- Lines which only compute, load, store or move RSP by a frame. -/
import LCC.X86.Binary.Calls.Simulation

namespace LCC.Binary.Calls

open Asm AsmexpandProof

theorem next_index (b : LCC.Block) (k : Nat) :
    Val.offset_ptr (.Vptr b (BitVec.ofNat 64 k)) POfs.one = .Vptr b (BitVec.ofNat 64 (k+1)) := by
  change Val.Vptr b (BitVec.ofNat 64 k + 1#64) = _
  rw [BitVec.ofNat_add]

/-! ## Results that are not addresses -/

private theorem s_negl (a : Val) : Scalar (Val.negl a) := by
  cases a <;> first | exact .undef | exact .long

private theorem s_notl (a : Val) : Scalar (Val.notl a) := by
  cases a <;> first | exact .undef | exact .long

private theorem s_longofint (a : Val) : Scalar (Val.longofint a) := by
  cases a <;> first | exact .undef | exact .long

private theorem s_longofintu (a : Val) : Scalar (Val.longofintu a) := by
  cases a <;> first | exact .undef | exact .long

private theorem s_zero_ext (n : Nat) (a : Val) : Scalar (Val.zero_ext n a) := by
  cases a <;> first | exact .undef | exact .int

private theorem s_add (a b : Val) : Scalar (Val.add a b) := by
  cases a <;> cases b <;> first | exact .undef | exact .int

private theorem s_mul (a b : Val) : Scalar (Val.mul a b) := by
  cases a <;> cases b <;> first | exact .undef | exact .int

private theorem s_mull (a b : Val) : Scalar (Val.mull a b) := by
  cases a <;> cases b <;> first | exact .undef | exact .long

private theorem s_andl (a b : Val) : Scalar (Val.andl a b) := by
  cases a <;> cases b <;> first | exact .undef | exact .long

private theorem s_orl (a b : Val) : Scalar (Val.orl a b) := by
  cases a <;> cases b <;> first | exact .undef | exact .long

private theorem s_xorl (a b : Val) : Scalar (Val.xorl a b) := by
  cases a <;> cases b <;> first | exact .undef | exact .long

private theorem s_shl (a b : Val) : Scalar (Val.shl a b) := by
  cases a <;> cases b <;> first
    | exact .undef
    | (unfold Val.shl; dsimp only; split <;> first | exact .int | exact .undef)

private theorem s_shru (a b : Val) : Scalar (Val.shru a b) := by
  cases a <;> cases b <;> first
    | exact .undef
    | (unfold Val.shru; dsimp only; split <;> first | exact .int | exact .undef)

private theorem s_shr (a b : Val) : Scalar (Val.shr a b) := by
  cases a <;> cases b <;> first
    | exact .undef
    | (unfold Val.shr; dsimp only; split <;> first | exact .int | exact .undef)

private theorem s_shll (a b : Val) : Scalar (Val.shll a b) := by
  cases a <;> cases b <;> first
    | exact .undef
    | (unfold Val.shll; dsimp only; split <;> first | exact .long | exact .undef)

private theorem s_shrlu (a b : Val) : Scalar (Val.shrlu a b) := by
  cases a <;> cases b <;> first
    | exact .undef
    | (unfold Val.shrlu; dsimp only; split <;> first | exact .long | exact .undef)

private theorem s_shrl (a b : Val) : Scalar (Val.shrl a b) := by
  cases a <;> cases b <;> first
    | exact .undef
    | (unfold Val.shrl; dsimp only; split <;> first | exact .long | exact .undef)

theorem integral_scalar {ge f i d rs m rs' m'} (hi : integral i = some d)
    (hx : exec ge f i rs m = .Next rs' m') : Scalar (rs' (.IR d)) := by
  have key : ∀ {d v}, Scalar v → Scalar (Pregmap.set (.IR d) v rs (.IR d)) := by
    intro d v hv
    simpa [Pregmap.set] using hv
  cases i
  case Pmovl_ri d n => cases hi; cases hx; exact key (.int)
  case Pmovq_ri d n => cases hi; cases hx; exact key (.long)
  case Pxorl_r d => cases hi; cases hx; exact key (.int)
  case Pxorq_r d => cases hi; cases hx; exact key (.long)
  case Pmovsl_rr d r => cases hi; cases hx; exact key (s_longofint _)
  case Pmovzl_rr d r => cases hi; cases hx; exact key (s_longofintu _)
  case Pmovzb_rr d r => cases hi; cases hx; exact key (s_zero_ext _ _)
  case Pnegq d => cases hi; cases hx; exact key (s_negl _)
  case Pnotq d => cases hi; cases hx; exact key (s_notl _)
  case Pleal d a => cases hi; cases hx; exact key (s_add _ _)
  case Pimull_rr d r => cases hi; cases hx; exact key (s_mul _ _)
  case Pimulq_rr d r => cases hi; cases hx; exact key (s_mull _ _)
  case Pimull_ri d n => cases hi; cases hx; exact key (s_mul _ _)
  case Pimulq_ri d n => cases hi; cases hx; exact key (s_mull _ _)
  case Psalq_ri d n => cases hi; cases hx; exact key (s_shll _ _)
  case Pshrq_ri d n => cases hi; cases hx; exact key (s_shrlu _ _)
  case Psarq_ri d n => cases hi; cases hx; exact key (s_shrl _ _)
  case Psall_ri d n => cases hi; cases hx; exact key (s_shl _ _)
  case Pshrl_ri d n => cases hi; cases hx; exact key (s_shru _ _)
  case Psarl_ri d n => cases hi; cases hx; exact key (s_shr _ _)
  case Pandq_ri d n => cases hi; cases hx; exact key (s_andl _ _)
  case Pandq_rr d r => cases hi; cases hx; exact key (s_andl _ _)
  case Porq_ri d n => cases hi; cases hx; exact key (s_orl _ _)
  case Porq_rr d r => cases hi; cases hx; exact key (s_orl _ _)
  case Pxorq_ri d n => cases hi; cases hx; exact key (s_xorl _ _)
  case Pxorq_rr d r => cases hi; cases hx; exact key (s_xorl _ _)
  all_goals exact nomatch hi

/-! ## Computation -/

theorem links_inv {A : Abs} {i} (h : A.links i = true) :
    i = .Pleaq .RAX (.Addrmode (some .RSP) none (.inl (A.frame + 8))) := by
  unfold Abs.links at h
  split at h
  · rw [of_decide_eq_true h]
  · contradiction

/-- RSP plus a displacement, as Asm computes it. -/
theorem stack_address (ge : genv) {rs : regset} {b : LCC.Block} {r : Ireg} {j d : Int}
    (h : rs (.IR r) = .Vptr b (ofs j)) :
    eval_addrmode64 ge (.Addrmode (some r) none (.inl d)) rs = .Vptr b (ofs (j - d)) := by
  simp only [eval_addrmode64, h]
  change Val.Vptr b (POfs.add (ofs j) (POfs.of_int64 (I64.add I64.zero (I64.repr d)))) = _
  rw [← ofs_add]
  congr 2
  simp only [POfs.of_int64, POfs.repr, I64.repr, I64.unsigned, BitVec.ofInt_natCast,
    BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact BitVec.zero_add _

theorem Facts.small {E : Env} {ge : genv} (good : E.Good ge) {rs m s f k pc A e cs}
    (h : Facts E rs m s f k pc A e cs) (formed : A.Formed) : e + A.frame < 2^62 := by
  have := formed.2.2.2
  have := good.fits.limit
  have := outer_eq
  have := h.low
  omega

theorem Facts.plain_step {E : Env} {ge : genv} (good : E.Good ge) {rs m s f k A e cs fn}
    {pc : Nat} {i : Asm.Instruction} {ops emits pc' rs' m'} (h : Facts E rs m s f k pc A e cs)
    (formed : A.Formed) (low : lower i = some ops) (code : f.follows ops pc = some (emits,pc'))
    (sp : rsp ∉ touched i ops) (integers : ∀ r ∈ scalars i, num r ∈ A.plain)
    (next : f.Reaches (k+1) (A.after i ops) pc')
    (hx : exec ge fn i rs m = .Next rs' m') (choices : Nat → Flags) :
    ∃ t, Steps E.Stop choices s (emits.map fun p : Nat => E.at f p) t ∧ Match E (.State rs' m') t := by
  have L := lower_sound (w := E.w) low hx (fun r hr => h.plain r (integers r hr)) h.regs h.flags
  have hsub : ∀ r, r ∉ touched i ops → r ∉ ops.flatMap Op.writes :=
    fun r hr hr' => hr (List.mem_append_right _ hr')
  have hsmall : e + A.frame < 2^63 := Nat.lt_of_lt_of_le (h.small good formed) (by decide)
  obtain ⟨t,ht,hrip,hmem,hregs,hflags,hsame⟩ := run_ops good h.table hsmall code L.run h.outside
    h.rip (hsub _ sp) h.rsp_eq choices
  refine ⟨t,ht,Facts.arrive (e := e) (cs := cs) ?_ next⟩
  have spEq : rs' (.IR .RSP) = rs (.IR .RSP) := L.same .RSP sp
  have hm := L.mem
  subst hm
  refine ⟨h.table,?_,?_,hrip,hregs,hflags,?_,h.bounded,?_,?_,h.low,?_,?_,?_,?_⟩
  · rw [L.pc, h.pc, next_index]
  · rw [spEq]; exact h.sp
  · rw [hmem]; exact h.mem
  · rw [hmem]; exact h.outside
  · rw [hmem]; exact h.stack
  · rw [hmem]; exact ⟨h.frame.saved,h.frame.slot⟩
  · intro r hr
    obtain ⟨hr,hn⟩ := List.mem_filter.mp hr
    rw [hsame r (hsub _ (of_decide_eq_true hn))]
    exact h.kept r hr
  · intro hl
    rcases Bool.or_eq_true_iff.mp hl with hl | hl
    · obtain rfl := links_inv hl
      cases hx
      have hv : eval_addrmode64 ge (.Addrmode (some .RSP) none (.inl (A.frame + 8))) rs =
          .Vptr E.w.stk (ofs ((e : Int) - 8)) := by
        rw [stack_address ge h.sp, show ((e + A.frame : Nat) : Int) - ((A.frame : Int) + 8) = (e : Int) - 8 by omega]
      change Pregmap.set (.IR .RAX) _ rs (.IR .RAX) = _
      exact (if_pos rfl).trans hv
    · obtain ⟨hl,hn⟩ := Bool.and_eq_true_iff.mp hl
      rw [L.same .RAX (of_decide_eq_true hn)]
      exact h.link hl
  · intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨d,hd,he⟩ := List.mem_map.mp hr
      obtain rfl := num_inj he
      exact integral_scalar (Option.mem_toList.mp hd) hx
    · obtain ⟨hr,hn⟩ := List.mem_filter.mp hr
      rw [L.same r (of_decide_eq_true hn)]
      exact h.plain r hr

/-! ## Moving RSP -/

/-- Any single operation of the lowering, at its place in the function. -/
private theorem Facts.single {E : Env} {ge : genv} (good : E.Good ge) {rs m s f k A e cs}
    {pc size : Nat} {i : Asm.Instruction} {op rs' m'} (h : Facts E rs m s f k pc A e cs)
    (formed : A.Formed) (code : f.fetch pc = some ⟨size,op⟩)
    (L : Lowered E.w i rs rs' m m' [op] s) (choices : Nat → Flags) :
    ∃ t, Steps E.Stop choices s ([pc].map fun p : Nat => E.at f p) t ∧ t.rip = E.at f (pc+size) ∧
      t.mem = s.mem ∧ RegRel E.w rs' t.regs ∧ FlagRel rs' t.flags ∧
      ∀ r ∉ op.writes, t.regs r = s.regs r := by
  obtain ⟨t,ht,hrip,hmem,hr,hf⟩ := L.run (E.at f (pc+size)) (choices 0)
  have hsmall : e + A.frame < 2^63 := Nat.lt_of_lt_of_le (h.small good formed) (by decide)
  exact ⟨t,run_one good h.table hsmall code h.outside h.rip h.rsp_eq ht,hrip,hmem,hr,hf,
    fun r hr => Op.exec_writes ht hr⟩

private theorem word_nat (n : LCC.Int64) : BitVec.ofInt 64 (n.toNat : Int) = n := by
  rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem of_long (n : LCC.Int64) : POfs.of_int64 n = BitVec.ofInt 64 (n.toNat : Int) := rfl

private theorem callee_rsp {r : Reg} (h : r ∈ callee) : r ≠ rsp := by
  intro e; subst e; revert h; decide

theorem Facts.enter_step {E : Env} {ge : genv} (good : E.Good ge) {rs m s f k A e cs fn}
    {pc size : Nat} {n : LCC.Int64} {rs' m'} (h : Facts E rs m s f k pc A e cs) (formed : A.Formed)
    (code : f.fetch pc = some ⟨size,.alu true .sub rsp (.imm (I64.signed n))⟩)
    (bare : A.frame = 0 ∧ A.saved = [] ∧ A.slot = none)
    (next : f.Reaches (k+1) { A with frame := n.toNat } (pc+size))
    (hx : exec ge fn (.Psubq_ri .RSP n) rs m = .Next rs' m') (choices : Nat → Flags) :
    ∃ t, Steps E.Stop choices s ([pc].map fun p : Nat => E.at f p) t ∧
      Match E (.State rs' m') t := by
  have L := lower_sound (w := E.w) (i := .Psubq_ri .RSP n) rfl hx nofun h.regs h.flags
  obtain ⟨t,ht,hrip,hmem,hregs,hflags,hsame⟩ := h.single good formed code L choices
  refine ⟨t,ht,Facts.arrive (e := e) (cs := cs) ?_ next⟩
  have other : ∀ r : Ireg, r ≠ .RSP → rs' (.IR r) = rs (.IR r) := fun r hr =>
    L.same r (by simpa [touched, Op.writes] using fun e => hr (num_inj e))
  have hm := L.mem
  subst hm
  refine ⟨h.table,?_,?_,hrip,hregs,hflags,?_,h.bounded,?_,?_,h.low,?_,?_,?_,?_⟩
  · rw [L.pc, h.pc, next_index]
  · cases hx
    change Pregmap.set (.IR .RSP) (Val.subl (rs (.IR .RSP)) (.Vlong n)) rs (.IR .RSP) = _
    refine (if_pos rfl).trans ?_
    rw [h.sp, bare.1]
    change Val.Vptr _ (POfs.sub (ofs _) (POfs.of_int64 n)) = _
    rw [of_long, ofs_sub]
    rfl
  · rw [hmem]; exact h.mem
  · rw [hmem]; exact h.outside
  · rw [hmem]; exact h.stack
  · constructor
    · intro r o hr
      change (r,o) ∈ A.saved at hr
      rw [bare.2.1] at hr
      contradiction
    · intro o ho
      change A.slot = some o at ho
      rw [bare.2.2] at ho
      contradiction
  · intro r hr
    rw [hsame r (by simpa [Op.writes] using callee_rsp (formed.2.2.1 r hr))]
    exact h.kept r hr
  · intro hl
    rw [other .RAX (by decide)]
    exact h.link hl
  · intro r hr
    have hr : num r ∈ A.plain := hr
    by_cases e : r = .RSP
    · subst e
      exact absurd h.sp (h.plain _ hr _ _)
    · rw [other r e]
      exact h.plain r hr

theorem Facts.leave_step {E : Env} {ge : genv} (good : E.Good ge) {rs m s f k A e cs fn}
    {pc size : Nat} {n : LCC.Int64} {rs' m'} (h : Facts E rs m s f k pc A e cs) (formed : A.Formed)
    (code : f.fetch pc = some ⟨size,.alu true .add rsp (.imm (I64.signed n))⟩)
    (whole : A.frame = n.toNat)
    (next : f.Reaches (k+1) { A with frame := 0, saved := [], slot := none } (pc+size))
    (hx : exec ge fn (.Paddq_ri .RSP n) rs m = .Next rs' m') (choices : Nat → Flags) :
    ∃ t, Steps E.Stop choices s ([pc].map fun p : Nat => E.at f p) t ∧
      Match E (.State rs' m') t := by
  have L := lower_sound (w := E.w) (i := .Paddq_ri .RSP n) rfl hx nofun h.regs h.flags
  obtain ⟨t,ht,hrip,hmem,hregs,hflags,hsame⟩ := h.single good formed code L choices
  refine ⟨t,ht,Facts.arrive (e := e) (cs := cs) ?_ next⟩
  have other : ∀ r : Ireg, r ≠ .RSP → rs' (.IR r) = rs (.IR r) := fun r hr =>
    L.same r (by simpa [touched, Op.writes] using fun e => hr (num_inj e))
  have hm := L.mem
  subst hm
  refine ⟨h.table,?_,?_,hrip,hregs,hflags,?_,h.bounded,?_,?_,h.low,?_,?_,?_,?_⟩
  · rw [L.pc, h.pc, next_index]
  · cases hx
    change Pregmap.set (.IR .RSP) (Val.addl (rs (.IR .RSP)) (.Vlong n)) rs (.IR .RSP) = _
    refine (if_pos rfl).trans ?_
    rw [h.sp, whole]
    change Val.Vptr _ (POfs.add (ofs _) (POfs.of_int64 n)) = _
    rw [of_long, ofs_add, show ((e + n.toNat : Nat) : Int) - (n.toNat : Int) = ((e + 0 : Nat) : Int) by omega]
  · rw [hmem]; exact h.mem
  · rw [hmem]; exact h.outside
  · rw [hmem]; exact h.stack
  · constructor
    · intro r o hr; contradiction
    · intro o ho; contradiction
  · intro r hr
    rw [hsame r (by simpa [Op.writes] using callee_rsp (formed.2.2.1 r hr))]
    exact h.kept r hr
  · intro hl
    rw [other .RAX (by decide)]
    exact h.link hl
  · intro r hr
    have hr : num r ∈ A.plain := hr
    by_cases e : r = .RSP
    · subst e
      exact absurd h.sp (h.plain _ hr _ _)
    · rw [other r e]
      exact h.plain r hr

end LCC.Binary.Calls
