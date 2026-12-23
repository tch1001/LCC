/- Lines which only compute, load, store or move RSP by a frame. -/
import LCC.X86.Binary.Calls.Simulation

namespace LCC.Binary.Calls

open Asm AsmexpandProof

theorem next_index (b : LCC.Block) (k : Nat) :
    Val.offset_ptr (.Vptr b (BitVec.ofNat 64 k)) POfs.one = .Vptr b (BitVec.ofNat 64 (k+1)) := by
  change Val.Vptr b (BitVec.ofNat 64 k + 1#64) = _
  rw [BitVec.ofNat_add]

/-! ## Results that are not addresses -/

local macro "unary" : tactic => `(tactic| (
  rename_i a
  cases a <;> first | exact .undef | exact .int | exact .long))

private theorem s_negl {a : Val} : Scalar (Val.negl a) := by unary
private theorem s_notl {a : Val} : Scalar (Val.notl a) := by unary
private theorem s_neg {a : Val} : Scalar (Val.neg a) := by unary
private theorem s_not {a : Val} : Scalar (Val.notint a) := by unary
private theorem s_longofint {a : Val} : Scalar (Val.longofint a) := by unary
private theorem s_longofintu {a : Val} : Scalar (Val.longofintu a) := by unary
private theorem s_loword {a : Val} : Scalar (Val.loword a) := by unary
private theorem s_zero_ext {n : Nat} {a : Val} : Scalar (Val.zero_ext n a) := by unary
private theorem s_sign_ext {n : Nat} {a : Val} : Scalar (Val.sign_ext n a) := by unary
private theorem s_ror {n : Int32} {a : Val} : Scalar (Val.ror a (.Vint n)) := by unary
private theorem s_rorl {n : Int32} {a : Val} : Scalar (Val.rorl a (.Vint n)) := by unary

local macro "binary" : tactic => `(tactic| (
  rename_i a b
  cases a <;> cases b <;> first | exact .undef | exact .int | exact .long))

private theorem s_add {a b : Val} : Scalar (Val.add a b) := by binary
private theorem s_sub {a b : Val} : Scalar (Val.sub a b) := by binary
private theorem s_mul {a b : Val} : Scalar (Val.mul a b) := by binary
private theorem s_mulhs {a b : Val} : Scalar (Val.mulhs a b) := by binary
private theorem s_mulhu {a b : Val} : Scalar (Val.mulhu a b) := by binary
private theorem s_and {a b : Val} : Scalar (Val.and a b) := by binary
private theorem s_or {a b : Val} : Scalar (Val.or a b) := by binary
private theorem s_xor {a b : Val} : Scalar (Val.xor a b) := by binary
private theorem s_mull {a b : Val} : Scalar (Val.mull a b) := by binary
private theorem s_mullhs {a b : Val} : Scalar (Val.mullhs a b) := by binary
private theorem s_mullhu {a b : Val} : Scalar (Val.mullhu a b) := by binary
private theorem s_andl {a b : Val} : Scalar (Val.andl a b) := by binary
private theorem s_orl {a b : Val} : Scalar (Val.orl a b) := by binary
private theorem s_xorl {a b : Val} : Scalar (Val.xorl a b) := by binary

local macro "shifting" f:ident : tactic => `(tactic| (
  rename_i a b
  cases a <;> cases b <;> first
    | exact .undef
    | (unfold $f; dsimp only; split <;> first | exact .int | exact .long | exact .undef)))

private theorem s_shl {a b : Val} : Scalar (Val.shl a b) := by shifting Val.shl
private theorem s_shru {a b : Val} : Scalar (Val.shru a b) := by shifting Val.shru
private theorem s_shr {a b : Val} : Scalar (Val.shr a b) := by shifting Val.shr
private theorem s_shll {a b : Val} : Scalar (Val.shll a b) := by shifting Val.shll
private theorem s_shrlu {a b : Val} : Scalar (Val.shrlu a b) := by shifting Val.shrlu
private theorem s_shrl {a b : Val} : Scalar (Val.shrl a b) := by shifting Val.shrl

private theorem s_optbool {b : Option Bool} : Scalar (Val.of_optbool b) := by
  cases b with
  | none => exact .undef
  | some b => cases b <;> exact .int

set_option maxHeartbeats 1000000 in
theorem integral_scalar {ge f i d rs m rs' m'} (hi : d ∈ integral i)
    (hx : exec ge f i rs m = .Next rs' m') : Scalar (rs' (.IR d)) := by
  have key : ∀ {d v}, Scalar v → Scalar (Pregmap.set (.IR d) v rs (.IR d)) := by
    intro d v hv
    simpa [Pregmap.set] using hv
  have two : ∀ {d v u}, d ∈ [Ireg.RAX,Ireg.RDX] → Scalar v → Scalar u →
      Scalar (Pregmap.set (.IR .RDX) u (Pregmap.set (.IR .RAX) v rs) (.IR d)) := by
    intro d v u hd hv hu
    rcases List.mem_cons.mp hd with rfl | hd
    · exact hv
    · obtain rfl := List.mem_singleton.mp hd
      exact hu
  cases i
  case Pdivl => obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl⟩ := divl_inv (ge := ge) (f := f) hx; exact two hi .int .int
  case Pdivq => obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl⟩ := divq_inv (ge := ge) (f := f) hx; exact two hi .long .long
  case Pidivl => obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl⟩ := idivl_inv (ge := ge) (f := f) hx; exact two hi .int .int
  case Pidivq => obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl⟩ := idivq_inv (ge := ge) (f := f) hx; exact two hi .long .long
  case Pimull_r => cases hx; exact two hi s_mul s_mulhs
  case Pmull_r => cases hx; exact two hi s_mul s_mulhu
  case Pimulq_r => cases hx; exact two hi s_mull s_mullhs
  case Pmulq_r => cases hx; exact two hi s_mull s_mullhu
  case Pmovl_ri => obtain rfl := List.mem_singleton.mp hi; cases hx; exact key .int
  case Pmovq_ri => obtain rfl := List.mem_singleton.mp hi; cases hx; exact key .long
  case Pxorl_r => obtain rfl := List.mem_singleton.mp hi; cases hx; exact key .int
  case Pxorq_r => obtain rfl := List.mem_singleton.mp hi; cases hx; exact key .long
  case Pmovsl_rr => obtain rfl := List.mem_singleton.mp hi; cases hx; exact key s_longofint
  case Pmovzl_rr => obtain rfl := List.mem_singleton.mp hi; cases hx; exact key s_longofintu
  case Pmovls_rr => obtain rfl := List.mem_singleton.mp hi; cases hx; exact key s_loword
  case Pmovzb_rr => obtain rfl := List.mem_singleton.mp hi; cases hx; exact key s_zero_ext
  case Pmovsb_rr => obtain rfl := List.mem_singleton.mp hi; cases hx; exact key s_sign_ext
  case Pmovzw_rr => obtain rfl := List.mem_singleton.mp hi; cases hx; exact key s_zero_ext
  case Pmovsw_rr => obtain rfl := List.mem_singleton.mp hi; cases hx; exact key s_sign_ext
  case Pleal => obtain rfl := List.mem_singleton.mp hi; cases hx; exact key s_add
  case Paddl_ri => obtain rfl := List.mem_singleton.mp hi; cases hx; exact key s_add
  case Psubl_rr => obtain rfl := List.mem_singleton.mp hi; cases hx; exact key s_sub
  case Pnegl => obtain rfl := List.mem_singleton.mp hi; cases hx; exact key s_neg
  case Pnotl => obtain rfl := List.mem_singleton.mp hi; cases hx; exact key s_not
  case Pimull_rr => obtain rfl := List.mem_singleton.mp hi; cases hx; exact key s_mul
  case Pimulq_rr => obtain rfl := List.mem_singleton.mp hi; cases hx; exact key s_mull
  case Pimull_ri => obtain rfl := List.mem_singleton.mp hi; cases hx; exact key s_mul
  case Pimulq_ri => obtain rfl := List.mem_singleton.mp hi; cases hx; exact key s_mull
  case Psall_rcl => obtain rfl := List.mem_singleton.mp hi; cases hx; exact key s_shl
  case Psalq_rcl => obtain rfl := List.mem_singleton.mp hi; cases hx; exact key s_shll
  case Pshrl_rcl => obtain rfl := List.mem_singleton.mp hi; cases hx; exact key s_shru
  case Pshrq_rcl => obtain rfl := List.mem_singleton.mp hi; cases hx; exact key s_shrlu
  case Psarl_rcl => obtain rfl := List.mem_singleton.mp hi; cases hx; exact key s_shr
  case Psarq_rcl => obtain rfl := List.mem_singleton.mp hi; cases hx; exact key s_shrl
  case Psall_ri => obtain rfl := List.mem_singleton.mp hi; cases hx; exact key s_shl
  case Psalq_ri => obtain rfl := List.mem_singleton.mp hi; cases hx; exact key s_shll
  case Pshrl_ri => obtain rfl := List.mem_singleton.mp hi; cases hx; exact key s_shru
  case Pshrq_ri => obtain rfl := List.mem_singleton.mp hi; cases hx; exact key s_shrlu
  case Psarl_ri => obtain rfl := List.mem_singleton.mp hi; cases hx; exact key s_shr
  case Psarq_ri => obtain rfl := List.mem_singleton.mp hi; cases hx; exact key s_shrl
  case Prorl_ri => obtain rfl := List.mem_singleton.mp hi; cases hx; exact key s_ror
  case Prorq_ri => obtain rfl := List.mem_singleton.mp hi; cases hx; exact key s_rorl
  case Pandl_ri => obtain rfl := List.mem_singleton.mp hi; cases hx; exact key s_and
  case Pandl_rr => obtain rfl := List.mem_singleton.mp hi; cases hx; exact key s_and
  case Porl_ri => obtain rfl := List.mem_singleton.mp hi; cases hx; exact key s_or
  case Porl_rr => obtain rfl := List.mem_singleton.mp hi; cases hx; exact key s_or
  case Pxorl_ri => obtain rfl := List.mem_singleton.mp hi; cases hx; exact key s_xor
  case Pxorl_rr => obtain rfl := List.mem_singleton.mp hi; cases hx; exact key s_xor
  case Pandq_ri => obtain rfl := List.mem_singleton.mp hi; cases hx; exact key s_andl
  case Pandq_rr => obtain rfl := List.mem_singleton.mp hi; cases hx; exact key s_andl
  case Porq_ri => obtain rfl := List.mem_singleton.mp hi; cases hx; exact key s_orl
  case Porq_rr => obtain rfl := List.mem_singleton.mp hi; cases hx; exact key s_orl
  case Pxorq_ri => obtain rfl := List.mem_singleton.mp hi; cases hx; exact key s_xorl
  case Pxorq_rr => obtain rfl := List.mem_singleton.mp hi; cases hx; exact key s_xorl
  case Pnegq => obtain rfl := List.mem_singleton.mp hi; cases hx; exact key s_negl
  case Pnotq => obtain rfl := List.mem_singleton.mp hi; cases hx; exact key s_notl
  case Psetcc => obtain rfl := List.mem_singleton.mp hi; cases hx; exact key s_optbool
  case Pcltd => obtain rfl := List.mem_singleton.mp hi; cases hx; exact s_shr
  case Pcqto => obtain rfl := List.mem_singleton.mp hi; cases hx; exact s_shrl
  all_goals exact absurd hi List.not_mem_nil

/-! ## Results that point where an operand points -/

theorem Clean.scalar {w : World} {v : Val} (h : Scalar v) : Clean w v := by
  cases v with
  | Vptr b o => exact (h b o rfl).elim
  | _ => trivial

theorem Clean.addl {w : World} {a b : Val} (ha : Clean w a) (hb : Clean w b) : Clean w (Val.addl a b) := by
  cases a <;> cases b <;> first | exact ha | exact hb | trivial

theorem Clean.subl {w : World} {a b : Val} (ha : Clean w a) : Clean w (Val.subl a b) := by
  cases a <;> cases b <;> first
    | exact ha
    | trivial
    | (simp only [Val.subl]; split <;> (try split) <;> trivial)

theorem parts_clean {w : World} {ge : genv} {rs : regset} {b : Option Ireg} {x : Option (Ireg × Int)} {n : Int}
    (h : ∀ r ∈ parts (.Addrmode b x (.inl n)), Clean w (rs (.IR r))) :
    Clean w (eval_addrmode64 ge (.Addrmode b x (.inl n)) rs) := by
  refine Clean.addl ?_ (Clean.addl ?_ trivial)
  · cases b with
    | none => trivial
    | some r => exact h r (List.mem_append_left _ (.head _))
  · cases x with
    | none => trivial
    | some p =>
      obtain ⟨r,k⟩ := p
      dsimp only
      split
      · exact h r (List.mem_append_right _ (.head _))
      · exact .scalar s_mull

theorem derived_clean {w : World} {ge f i d ss rs m rs' m'} (hi : derived i = some (d,ss))
    (hx : exec ge f i rs m = .Next rs' m') (h : ∀ r ∈ ss, Clean w (rs (.IR r))) :
    Clean w (rs' (.IR d)) := by
  have key : ∀ {d v}, Clean w v → Clean w (Pregmap.set (.IR d) v rs (.IR d)) := by
    intro d v hv
    simpa [Pregmap.set] using hv
  cases i
  case Pmov_rr => cases hi; cases hx; exact key (h _ (.head _))
  case Paddq_ri => cases hi; cases hx; exact key (.addl (h _ (.head _)) trivial)
  case Psubq_ri => cases hi; cases hx; exact key (.subl (h _ (.head _)))
  case Psubq_rr => cases hi; cases hx; exact key (.subl (h _ (.head _)))
  case Pleaq d a =>
    obtain ⟨b,x,c⟩ := a
    cases c with
    | inl n => cases hi; cases hx; exact key (parts_clean h)
    | inr => exact nomatch hi
  case Pcmov c d s =>
    cases hi; cases hx
    refine key ?_
    split
    · split
      · exact h _ (.tail _ (.head _))
      · exact h _ (.head _)
    · trivial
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

/-- RSP holds a stack address. -/
theorem Facts.rsp_unclean {E : Env} {ge : genv} (good : E.Good ge) {rs m s f k pc A e cs}
    (h : Facts E rs m s f k pc A e cs) : num .RSP ∉ A.clean := by
  intro hr
  have := h.clean _ hr
  rw [h.sp] at this
  change (E.w.place E.w.stk).isSome = true at this
  rw [good.fits.own] at this
  exact nomatch this

theorem Facts.small {E : Env} {ge : genv} (good : E.Good ge) {rs m s f k pc A e cs}
    (h : Facts E rs m s f k pc A e cs) (formed : A.Formed) : e + A.frame < 2^62 := by
  have := formed.2.2.2.1
  have := good.fits.limit
  have := outer_eq
  have := h.low
  omega

theorem Facts.lowered_step {E : Env} {ge : genv} (good : E.Good ge) {rs m s f k A e cs fn}
    {pc : Nat} {i : Asm.Instruction} {ops emits pc' rs' m'} (h : Facts E rs m s f k pc A e cs)
    (formed : A.Formed) (low : lower i = some ops) (code : f.follows ops pc = some (emits,pc'))
    (sp : rsp ∉ touched i ops) (spots : ∀ r ∈ scalars i, Spot E.w (rs (.IR r)))
    (next : f.Reaches (k+1) (A.after i ops) pc')
    (hx : exec ge fn i rs m = .Next rs' m') (choices : Nat → Flags) :
    ∃ t, Steps E.Stop choices s (emits.map fun p : Nat => E.at f p) t ∧ Match E (.State rs' m') t := by
  have L := lower_sound (w := E.w) low hx good.fits h.data spots h.regs h.flags
  have hsub : ∀ r, r ∉ touched i ops → r ∉ ops.flatMap Op.writes :=
    fun r hr hr' => hr (List.mem_append_right _ hr')
  have hsmall : e + A.frame < 2^63 := Nat.lt_of_lt_of_le (h.small good formed) (by decide)
  obtain ⟨t,ht,hrip,hmem,hregs,hflags,hsame⟩ := run_ops good h.table hsmall code L.run h.outside
    h.rip (hsub _ sp) h.rsp_eq choices
  refine ⟨t,ht,Facts.arrive (e := e) (cs := cs) ?_ next⟩
  have spEq : rs' (.IR .RSP) = rs (.IR .RSP) := L.same .RSP sp
  have hm := L.mem
  subst hm
  refine ⟨h.table,?_,?_,hrip,hregs,hflags,?_,h.bounded,h.data,?_,?_,h.low,?_,?_,?_,?_,?_⟩
  · rw [L.pc, h.pc, next_index]
  · rw [spEq]; exact h.sp
  · rw [hmem]; exact h.mem
  · rw [hmem]; exact h.outside
  · rw [hmem]; exact h.stack
  · rw [hmem]; exact ⟨h.frame.saved,h.frame.value,h.frame.slot,h.frame.spill⟩
  · constructor
    · intro r hr
      obtain ⟨hr,hn⟩ := List.mem_filter.mp hr
      exact (hsame r (hsub _ (of_decide_eq_true hn))).trans (h.kept.1 r hr)
    · intro r hr
      obtain ⟨hr,hn⟩ := List.mem_filter.mp hr
      exact (L.same r (of_decide_eq_true hn)).trans (h.kept.2 r hr)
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
      exact integral_scalar hd hx
    · obtain ⟨hr,hn⟩ := List.mem_filter.mp hr
      rw [L.same r (of_decide_eq_true hn)]
      exact h.plain r hr
  · intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨d,hd,he⟩ := List.mem_map.mp hr
        obtain rfl := num_inj he
        exact .scalar (integral_scalar hd hx)
      · obtain ⟨⟨d,ss⟩,hd,he⟩ := List.mem_map.mp hr
        obtain rfl := num_inj he
        obtain ⟨hd,hs⟩ := Option.filter_eq_some_iff.mp (Option.mem_toList.mp hd)
        exact derived_clean hd hx fun r hr => h.clean r (of_decide_eq_true hs r hr)
    · obtain ⟨hr,hn⟩ := List.mem_filter.mp hr
      rw [L.same r (of_decide_eq_true hn)]
      exact h.clean r hr

theorem Facts.plain_step {E : Env} {ge : genv} (good : E.Good ge) {rs m s f k A e cs fn}
    {pc : Nat} {i : Asm.Instruction} {ops emits pc' rs' m'} (h : Facts E rs m s f k pc A e cs)
    (formed : A.Formed) (low : lower i = some ops) (code : f.follows ops pc = some (emits,pc'))
    (sp : rsp ∉ touched i ops) (integers : ∀ r ∈ scalars i, num r ∈ A.plain)
    (next : f.Reaches (k+1) (A.after i ops) pc')
    (hx : exec ge fn i rs m = .Next rs' m') (choices : Nat → Flags) :
    ∃ t, Steps E.Stop choices s (emits.map fun p : Nat => E.at f p) t ∧ Match E (.State rs' m') t :=
  h.lowered_step good formed low code sp (fun r hr => (h.plain r (integers r hr)).spot) next hx choices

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

theorem callee_rsp {r : Reg} (h : r ∈ callee) : r ≠ rsp := by
  intro e; subst e; revert h; decide

theorem Facts.enter_step {E : Env} {ge : genv} (good : E.Good ge) {rs m s f k A e cs fn}
    {pc size : Nat} {n : LCC.Int64} {area rs' m'} (h : Facts E rs m s f k pc A e cs) (formed : A.Formed)
    (code : f.fetch pc = some ⟨size,.alu true .sub rsp (.imm (I64.signed n))⟩)
    (bare : A.frame = 0 ∧ A.saved = [] ∧ A.slot = none ∧ A.spill = [])
    (next : f.Reaches (k+1) { A with frame := n.toNat, area := area } (pc+size))
    (hx : exec ge fn (.Psubq_ri .RSP n) rs m = .Next rs' m') (choices : Nat → Flags) :
    ∃ t, Steps E.Stop choices s ([pc].map fun p : Nat => E.at f p) t ∧
      Match E (.State rs' m') t := by
  have L := lower_sound (w := E.w) (i := .Psubq_ri .RSP n) rfl hx good.fits h.data nofun h.regs h.flags
  obtain ⟨t,ht,hrip,hmem,hregs,hflags,hsame⟩ := h.single good formed code L choices
  refine ⟨t,ht,Facts.arrive (e := e) (cs := cs) ?_ next⟩
  have other : ∀ r : Ireg, r ≠ .RSP → rs' (.IR r) = rs (.IR r) := fun r hr =>
    L.same r (by simpa [touched, Op.writes] using fun e => hr (num_inj e))
  have hm := L.mem
  subst hm
  refine ⟨h.table,?_,?_,hrip,hregs,hflags,?_,h.bounded,h.data,?_,?_,h.low,?_,?_,?_,?_,?_⟩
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
    · intro r o hr
      change (num r,o) ∈ A.saved at hr
      rw [bare.2.1] at hr
      contradiction
    · intro o ho
      change A.slot = some o at ho
      rw [bare.2.2.1] at ho
      contradiction
    · intro o ho
      change o ∈ A.spill at ho
      rw [bare.2.2.2] at ho
      contradiction
  · constructor
    · intro r hr
      exact (hsame r (by simpa [Op.writes] using callee_rsp (formed.2.2.1 r hr))).trans (h.kept.1 r hr)
    · intro r hr
      refine (other r fun e => ?_).trans (h.kept.2 r hr)
      subst e
      exact callee_rsp (formed.2.2.1 _ hr) rfl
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
  · intro r hr
    have hr : num r ∈ A.clean := hr
    by_cases e : r = .RSP
    · subst e
      exact absurd hr (h.rsp_unclean good)
    · rw [other r e]
      exact h.clean r hr

theorem Facts.leave_step {E : Env} {ge : genv} (good : E.Good ge) {rs m s f k A e cs fn}
    {pc size : Nat} {n : LCC.Int64} {rs' m'} (h : Facts E rs m s f k pc A e cs) (formed : A.Formed)
    (code : f.fetch pc = some ⟨size,.alu true .add rsp (.imm (I64.signed n))⟩)
    (whole : A.frame = n.toNat)
    (next : f.Reaches (k+1) { A with frame := 0, saved := [], slot := none, spill := [], area := (0,0) } (pc+size))
    (hx : exec ge fn (.Paddq_ri .RSP n) rs m = .Next rs' m') (choices : Nat → Flags) :
    ∃ t, Steps E.Stop choices s ([pc].map fun p : Nat => E.at f p) t ∧
      Match E (.State rs' m') t := by
  have L := lower_sound (w := E.w) (i := .Paddq_ri .RSP n) rfl hx good.fits h.data nofun h.regs h.flags
  obtain ⟨t,ht,hrip,hmem,hregs,hflags,hsame⟩ := h.single good formed code L choices
  refine ⟨t,ht,Facts.arrive (e := e) (cs := cs) ?_ next⟩
  have other : ∀ r : Ireg, r ≠ .RSP → rs' (.IR r) = rs (.IR r) := fun r hr =>
    L.same r (by simpa [touched, Op.writes] using fun e => hr (num_inj e))
  have hm := L.mem
  subst hm
  refine ⟨h.table,?_,?_,hrip,hregs,hflags,?_,h.bounded,h.data,?_,?_,h.low,?_,?_,?_,?_,?_⟩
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
    · intro r o hr; contradiction
    · intro o ho; contradiction
    · intro o ho; contradiction
  · constructor
    · intro r hr
      exact (hsame r (by simpa [Op.writes] using callee_rsp (formed.2.2.1 r hr))).trans (h.kept.1 r hr)
    · intro r hr
      refine (other r fun e => ?_).trans (h.kept.2 r hr)
      subst e
      exact callee_rsp (formed.2.2.1 _ hr) rfl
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
  · intro r hr
    have hr : num r ∈ A.clean := hr
    by_cases e : r = .RSP
    · subst e
      exact absurd hr (h.rsp_unclean good)
    · rw [other r e]
      exact h.clean r hr

end LCC.Binary.Calls
