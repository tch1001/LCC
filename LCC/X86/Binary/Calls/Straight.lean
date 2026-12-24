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
private theorem s_swap32 {a : Val} : Scalar (AsmexpandProof.swap32 a) := by unary
private theorem s_swap64 {a : Val} : Scalar (AsmexpandProof.swap64 a) := by unary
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

private theorem s_total {o : Option Int32} : Scalar (Val.maketotal (o.map Val.Vint)) := by
  cases o <;> first | exact .undef | exact .int

private theorem s_totall {o : Option LCC.Int64} : Scalar (Val.maketotal (o.map Val.Vlong)) := by
  cases o <;> first | exact .undef | exact .long

private theorem s_intoffloat {a : Val} : Scalar (Val.maketotal (Val.intoffloat a)) := by
  cases a <;> first | exact .undef | exact s_total
private theorem s_longoffloat {a : Val} : Scalar (Val.maketotal (Val.longoffloat a)) := by
  cases a <;> first | exact .undef | exact s_totall
private theorem s_intofsingle {a : Val} : Scalar (Val.maketotal (Val.intofsingle a)) := by
  cases a <;> first | exact .undef | exact s_total
private theorem s_longofsingle {a : Val} : Scalar (Val.maketotal (Val.longofsingle a)) := by
  cases a <;> first | exact .undef | exact s_totall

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
  case Pbswap32 => obtain rfl := List.mem_singleton.mp hi; cases hx; exact key s_swap32
  case Pbswap64 => obtain rfl := List.mem_singleton.mp hi; cases hx; exact key s_swap64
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
  case Pshld_ri => obtain rfl := List.mem_singleton.mp hi; cases hx; exact key s_or
  case Pcvttsd2si_rf => obtain rfl := List.mem_singleton.mp hi; cases hx; exact key s_intoffloat
  case Pcvttsd2sl_rf => obtain rfl := List.mem_singleton.mp hi; cases hx; exact key s_longoffloat
  case Pcvttss2si_rf => obtain rfl := List.mem_singleton.mp hi; cases hx; exact key s_intofsingle
  case Pcvttss2sl_rf => obtain rfl := List.mem_singleton.mp hi; cases hx; exact key s_longofsingle
  case Psetcc => obtain rfl := List.mem_singleton.mp hi; cases hx; exact key s_optbool
  case Pcltd => obtain rfl := List.mem_singleton.mp hi; cases hx; exact s_shr
  case Pcqto => obtain rfl := List.mem_singleton.mp hi; cases hx; exact s_shrl
  all_goals exact absurd hi List.not_mem_nil

/-! ## Results that point where an operand points -/

theorem Known.scalar {w : World} {v : Val} (h : Scalar v) : Known w v := by
  cases v with
  | Vptr b o => exact (h b o rfl).elim
  | _ => trivial

theorem Known.addl {w : World} {a b : Val} (ha : Known w a) (hb : Known w b) : Known w (Val.addl a b) := by
  cases a <;> cases b <;> first | exact ha | exact hb | trivial

theorem Known.subl {w : World} {a b : Val} (ha : Known w a) : Known w (Val.subl a b) := by
  cases a <;> cases b <;> first
    | exact ha
    | trivial
    | (simp only [Val.subl]; split <;> (try split) <;> trivial)

theorem parts_known {w : World} {ge : genv} {rs : regset} {b : Option Ireg} {x : Option (Ireg × Int)} {n : Int}
    (h : ∀ r ∈ parts (.Addrmode b x (.inl n)), Known w (rs (.IR r))) :
    Known w (eval_addrmode64 ge (.Addrmode b x (.inl n)) rs) := by
  refine Known.addl ?_ (Known.addl ?_ trivial)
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

theorem derived_known {w : World} {ge f i d ss rs m rs' m'} (hi : derived i = some (d,ss))
    (hx : exec ge f i rs m = .Next rs' m') (h : ∀ r ∈ ss, Known w (rs (.IR r))) :
    Known w (rs' (.IR d)) := by
  have key : ∀ {d v}, Known w v → Known w (Pregmap.set (.IR d) v rs (.IR d)) := by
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
    | inl n => cases hi; cases hx; exact key (parts_known h)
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

theorem Scalar.addl {a b : Val} (ha : Scalar a) (hb : Scalar b) : Scalar (Val.addl a b) := by
  cases a <;> cases b <;> first
    | exact (ha _ _ rfl).elim
    | exact (hb _ _ rfl).elim
    | exact .undef
    | exact .long

theorem Scalar.subl {a b : Val} (ha : Scalar a) : Scalar (Val.subl a b) := by
  cases a <;> cases b <;> first
    | exact (ha _ _ rfl).elim
    | exact .undef
    | exact .long

theorem parts_scalar {ge : genv} {rs : regset} {b : Option Ireg} {x : Option (Ireg × Int)} {n : Int}
    (h : ∀ r ∈ parts (.Addrmode b x (.inl n)), Scalar (rs (.IR r))) :
    Scalar (eval_addrmode64 ge (.Addrmode b x (.inl n)) rs) := by
  refine Scalar.addl ?_ (Scalar.addl ?_ .long)
  · cases b with
    | none => exact .long
    | some r => exact h r (List.mem_append_left _ (.head _))
  · cases x with
    | none => exact .long
    | some p =>
      obtain ⟨r,k⟩ := p
      dsimp only
      split
      · exact h r (List.mem_append_right _ (.head _))
      · exact s_mull

/-- A result computed from numbers is a number. -/
theorem derived_scalar {ge f i d ss rs m rs' m'} (hi : derived i = some (d,ss))
    (hx : exec ge f i rs m = .Next rs' m') (h : ∀ r ∈ ss, Scalar (rs (.IR r))) :
    Scalar (rs' (.IR d)) := by
  have key : ∀ {d v}, Scalar v → Scalar (Pregmap.set (.IR d) v rs (.IR d)) := by
    intro d v hv
    simpa [Pregmap.set] using hv
  cases i
  case Pmov_rr => cases hi; cases hx; exact key (h _ (.head _))
  case Paddq_ri => cases hi; cases hx; exact key (.addl (h _ (.head _)) .long)
  case Psubq_ri => cases hi; cases hx; exact key (.subl (h _ (.head _)))
  case Psubq_rr => cases hi; cases hx; exact key (.subl (h _ (.head _)))
  case Pleaq d a =>
    obtain ⟨b,x,c⟩ := a
    cases c with
    | inl n => cases hi; cases hx; exact key (parts_scalar h)
    | inr => exact nomatch hi
  case Pcmov c d s =>
    cases hi; cases hx
    refine key ?_
    split
    · split
      · exact h _ (.tail _ (.head _))
      · exact h _ (.head _)
    · exact .undef
  all_goals exact nomatch hi

theorem Scalar.clean {w : World} {v : Val} {x : Word} (h : Scalar v) (hr : Rel w v x) : Clean w v x :=
  hr.clean fun b o e => (h b o e).elim

/-- Only the given integer registers, and the flags. -/
def only (ss : List Ireg) (rs : regset) : regset
  | .IR r => if r ∈ ss then rs (.IR r) else .Vundef
  | .FR _ => .Vundef
  | p => rs p

/-- An address computed from known values is known on the machine too. The
    other registers do not matter, as they may hold return addresses. -/
theorem derived_run {w : World} {ge f i d ss ops rs m rs' m'} {s : State} {P : State → Prop}
    (hi : derived i = some (d,ss)) (low : lower i = some ops) (hx : exec ge f i rs m = .Next rs' m')
    (h : ∀ r ∈ ss, Clean w (rs (.IR r)) (s.regs (num r))) (hr' : RegRel w rs s.regs) (hf : FlagRel rs s.flags)
    (run : Runs P ops s) :
    Runs (fun t => P t ∧ ∀ b o, rs' (.IR d) = .Vptr b o → Rel w.wide (rs' (.IR d)) (t.regs (num d))) ops s := by
  by_cases hp : ∃ b o, rs' (.IR d) = .Vptr b o
  · obtain ⟨b,o,hp⟩ := hp
    have key : ∀ {v v' : Val} {d : Ireg} {rs rs₀ : regset}, v' = v → Pregmap.set (.IR d) v rs (.IR d) = .Vptr b o →
        Pregmap.set (.IR d) v' rs₀ (.IR d) = .Vptr b o := by
      intro v v' d rs rs₀ e hv
      rw [e]
      exact (if_pos rfl).trans ((if_pos rfl).symm.trans hv)
    have again : ∃ ks : List Ireg, (∀ r ∈ ks, Rel w.wide (rs (.IR r)) (s.regs (num r))) ∧ ordered i = false ∧
        (∀ r ∈ scalars i, Scalar (only ks rs (.IR r))) ∧
        ∃ rs₀', exec ge f i (only ks rs) m = .Next rs₀' m ∧ rs₀' (.IR d) = .Vptr b o := by
      have on : ∀ {ks : List Ireg} {r}, r ∈ ks → only ks rs (.IR r) = rs (.IR r) := fun hr => if_pos hr
      have h : ∀ r ∈ ss, Rel w.wide (rs (.IR r)) (s.regs (num r)) := fun r hr => (h r hr).2
      cases i
      case Pmov_rr => cases hi; cases hx; exact ⟨_,h,rfl,nofun,_,rfl,key (on (.head _)) hp⟩
      case Paddq_ri => cases hi; cases hx; exact ⟨_,h,rfl,nofun,_,rfl,key (by rw [on (.head _)]) hp⟩
      case Psubq_ri => cases hi; cases hx; exact ⟨_,h,rfl,nofun,_,rfl,key (by rw [on (.head _)]) hp⟩
      case Psubq_rr d' s' =>
        cases hi; cases hx
        have hp : Pregmap.set (.IR d) (Val.subl (rs (.IR d)) (rs (.IR s'))) rs (.IR d) = .Vptr b o := hp
        have he : Val.subl (rs (.IR d)) (rs (.IR s')) = .Vptr b o := (if_pos rfl).symm.trans hp
        have hs : Scalar (rs (.IR s')) := by
          intro b' o' e
          rw [e] at he
          revert he
          cases rs (.IR d) <;> simp only [Val.subl] <;> intro he <;> (try contradiction)
          split at he <;> (try split at he) <;> contradiction
        refine ⟨[d,s'],?_,rfl,?_,_,rfl,key (by rw [on (.head _), on (.tail _ (.head _))]) hp⟩
        · intro r hr
          rcases List.mem_cons.mp hr with rfl | hr
          · exact h _ (.head _)
          · obtain rfl := List.mem_singleton.mp hr
            exact (hr' _).widen fun b o e => (hs b o e).elim
        · intro r hr
          obtain rfl := List.mem_singleton.mp hr
          rw [on (.tail _ (.head _))]
          exact hs
      case Pleaq d a =>
        obtain ⟨b',x,c⟩ := a
        cases c with
        | inl n =>
          cases hi; cases hx
          refine ⟨_,h,rfl,nofun,_,rfl,key ?_ hp⟩
          cases b' <;> cases x <;> simp [eval_addrmode64, parts, only]
        | inr => exact nomatch hi
      case Pcmov c d s =>
        cases hi; cases hx
        exact ⟨_,h,rfl,nofun,_,rfl,key (by rw [on (.head _), on (.tail _ (.head _))]; rfl) hp⟩
      all_goals exact nomatch hi
    obtain ⟨ks,hks,plain,none,rs₀,hx₀,hp₀⟩ := again
    have regs : RegRel w.wide (only ks rs) s.regs := by
      intro r
      change Rel _ (if r ∈ ks then _ else _) _
      split
      · next hr => exact hks r hr
      · trivial
    have L := lower_sound (w := w.wide) low hx₀ (fun e => by rw [plain] at e; exact nomatch e)
      (.inl fun r hr => (none r hr).spot) (fun a b e => by subst e; exact nomatch plain) regs hf fun _ => trivial
    refine (run.and L.run).mono fun t ht => ⟨ht.1,fun _ _ _ => ?_⟩
    have := ht.2.1 d
    rwa [hp₀, ← hp] at this
  · exact run.mono fun t ht => ⟨ht,fun b o e => (hp ⟨b,o,e⟩).elim⟩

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
  rcases this.1 with this | this
  · rw [good.fits.own] at this
    exact nomatch this
  · rw [good.fits.foreign] at this
    exact nomatch this

theorem Facts.small {E : Env} {ge : genv} (good : E.Good ge) {rs m s f k pc A e cs}
    (h : Facts E rs m s f k pc A e cs) (formed : A.Formed) : e + A.frame < 2^62 := by
  have := formed.2.2.2.1
  have := good.fits.limit
  have := outer_eq
  have := h.low
  omega

/-- An address in the data of the frame, or a copy of an address in the data
    of an active frame. -/
theorem Facts.aims {E : Env} {ge : genv} {rs m s f k pc A e cs fn} {i : Asm.Instruction} {rs' m'}
    (h : Facts E rs m s f k pc A e cs) (formed : A.Formed) (wide : Wide E rs m A e)
    (hx : exec ge fn i rs m = .Next rs' m') :
    ∀ x ∈ A.aims i, 0 < x.2 ∧ ∃ r : Ireg, num r = x.1 ∧ ∃ j lo hi : Int, rs' (.IR r) = .Vptr E.w.stk (ofs j) ∧
      Active E.table m E.w.stk A (outer - ((e + A.frame : Nat) : Int)) lo hi ∧
      lo ≤ outer - j ∧ outer - j + (x.2 : Int) ≤ hi := by
  intro x hx'
  unfold Abs.aims at hx'
  split at hx'
  · next d c =>
    split at hx'
    · next hc =>
      obtain rfl := List.mem_singleton.mp hx'
      cases hx
      have hv := stack_address ge (d := (c : Int)) h.sp
      have := formed.2.2.2.2.2.1
      refine ⟨by dsimp only; omega,d,rfl,((e + A.frame : Nat) : Int) - (c : Int),_,_,?_,.here,?_,?_⟩
      · change Pregmap.set (.IR d) _ rs (.IR d) = _
        exact (if_pos rfl).trans hv
      · omega
      · dsimp only; omega
    · exact nomatch hx'
  · next d s' =>
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx'
    obtain ⟨hy,hs⟩ := List.mem_filter.mp hy
    obtain ⟨pos,r,hr,q,lo,hi,hq,act,l1,l2⟩ := wide y hy
    obtain rfl := num_inj (hr.trans (of_decide_eq_true hs))
    cases hx
    refine ⟨pos,d,rfl,q,lo,hi,?_,act,l1,l2⟩
    change Pregmap.set (.IR d) (rs (.IR r)) rs (.IR d) = _
    exact (if_pos rfl).trans hq
  · exact nomatch hx'

private theorem Facts.lowered_known {E : Env} {ge : genv} (good : E.Good ge) {rs m s f k A e cs fn}
    {pc : Nat} {i : Asm.Instruction} {ops emits pc' rs' m'} (h : Facts E rs m s f k pc A e cs)
    (wide : Wide E rs m A e) (flags : FlagRel rs s.flags)
    (formed : A.Formed) (low : lower i = some ops) (code : f.follows ops pc = some (emits,pc'))
    (sp : rsp ∉ touched i ops) (spots : Operands E.w i rs s.regs)
    (parted : ∀ a b, i = .Pcmpq_rr a b → Unjoined E.w (rs (.IR a)) (rs (.IR b)))
    (hx : exec ge fn i rs m = .Next rs' m') (choices : Nat → Flags) :
    ∃ t, Steps E.Stop choices s (emits.map fun p : Nat => E.at f p) t ∧ Facts E rs' m' t f (k+1) pc' (A.after i ops) e cs ∧
      FlagRel rs' t.flags ∧ Wide E rs' m' (A.after i ops) e := by
  have hx' := hx
  have L := lower_sound (w := E.w) low hx (fun _ => ⟨good.fits,_,h.data⟩) spots parted h.regs flags h.floats
  have R : Runs (fun t => (RegRel E.w rs' t.regs ∧ FlagRel rs' t.flags ∧ FloatRel E.w rs' t.xmm) ∧ ∀ d ss, derived i = some (d,ss) →
      (∀ r ∈ ss, num r ∈ A.clean) → Clean E.w (rs' (.IR d)) (t.regs (num d))) ops s := by
    cases hd : derived i with
    | none => exact L.run.mono fun t ht => ⟨ht,nofun⟩
    | some x =>
      obtain ⟨d,ss⟩ := x
      by_cases hs : ∀ r ∈ ss, num r ∈ A.clean
      · have clean := fun r hr => h.clean r (hs r hr)
        refine (derived_run hd low hx clean h.regs flags L.run).mono fun t ht => ⟨ht.1,fun d' ss' e _ => ?_⟩
        cases e
        have hk : Known E.w (rs' (.IR d)) := derived_known hd hx fun r hr => (clean r hr).1
        by_cases hp : ∃ b o, rs' (.IR d) = .Vptr b o
        · obtain ⟨b,o,hp⟩ := hp
          exact ⟨hk,ht.2 b o hp⟩
        · exact (ht.1.1 d).clean fun b o e => (hp ⟨b,o,e⟩).elim
      · exact L.run.mono fun t ht => ⟨ht,fun d' ss' e hs' => by cases e; exact (hs hs').elim⟩
  have hsub : ∀ r, r ∉ touched i ops → r ∉ ops.flatMap Op.writes :=
    fun r hr hr' => hr (List.mem_append_right _ hr')
  have hsmall : e + A.frame < 2^63 := Nat.lt_of_lt_of_le (h.small good formed) (by decide)
  obtain ⟨t,ht,hrip,hmem,⟨⟨⟨hregs,hflags,hfloats⟩,hclean⟩,hshort⟩,hsame⟩ := run_ops good h.table hsmall code
    (R.short h.short) h.outside
    h.rip (hsub _ sp) h.rsp_eq choices
  have spEq : rs' (.IR .RSP) = rs (.IR .RSP) := L.same .RSP sp
  have hm := L.mem
  subst hm
  have hwide : Wide E rs' m' (A.after i ops) e := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨pos,r,hr,q,lo,hi,hq,act,l1,l2⟩ := h.aims formed wide hx' x hx
      exact ⟨pos,r,hr,q,lo,hi,hq,act.congr rfl rfl,l1,l2⟩
    · obtain ⟨hx,hn⟩ := List.mem_filter.mp hx
      obtain ⟨pos,r,hr,q,lo,hi,hq,act,l1,l2⟩ := wide x hx
      refine ⟨pos,r,hr,q,lo,hi,?_,act.congr rfl rfl,l1,l2⟩
      rw [L.same r (by rw [hr]; exact of_decide_eq_true hn)]
      exact hq
  refine ⟨t,ht,?_,hflags,hwide⟩
  refine ⟨h.table,?_,?_,hrip,hregs,fun _ => hflags,hfloats,?_,h.bounded,by rw [hmem]; exact h.data,?_,?_,h.low,?_,?_,?_,?_,?_,hshort⟩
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
    · rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨d,hd,he⟩ := List.mem_map.mp hr
        obtain rfl := num_inj he
        exact integral_scalar hd hx
      · obtain ⟨⟨d,ss⟩,hd,he⟩ := List.mem_map.mp hr
        obtain rfl := num_inj he
        obtain ⟨hd,hs⟩ := Option.filter_eq_some_iff.mp (Option.mem_toList.mp hd)
        exact derived_scalar hd hx fun r hr => h.plain r (of_decide_eq_true hs r hr)
    · obtain ⟨hr,hn⟩ := List.mem_filter.mp hr
      rw [L.same r (of_decide_eq_true hn)]
      exact h.plain r hr
  · intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨d,hd,he⟩ := List.mem_map.mp hr
        obtain rfl := num_inj he
        exact (integral_scalar hd hx).clean (hregs d)
      · obtain ⟨⟨d,ss⟩,hd,he⟩ := List.mem_map.mp hr
        obtain rfl := num_inj he
        obtain ⟨hd,hs⟩ := Option.filter_eq_some_iff.mp (Option.mem_toList.mp hd)
        exact hclean d ss hd (of_decide_eq_true hs)
    · obtain ⟨hr,hn⟩ := List.mem_filter.mp hr
      rw [L.same r (of_decide_eq_true hn), hsame _ (hsub _ (of_decide_eq_true hn))]
      exact h.clean r hr

/-- Instructions with a lowering. Where the flags are unknown, they must not
    be read. -/
theorem Facts.lowered_step {E : Env} {ge : genv} (good : E.Good ge) {rs m s f k A e cs fn}
    {pc : Nat} {i : Asm.Instruction} {ops emits pc' rs' m'} (h : Facts E rs m s f k pc A e cs)
    (formed : A.Formed) (wide : Wide E rs m A e) (low : lower i = some ops) (code : f.follows ops pc = some (emits,pc'))
    (sp : rsp ∉ touched i ops) (blind : A.stale = true → consults i = false)
    (spots : Operands E.w i rs s.regs)
    (parted : ∀ a b, i = .Pcmpq_rr a b → Unjoined E.w (rs (.IR a)) (rs (.IR b)))
    (next : f.Flows (k+1) (A.after i ops) pc')
    (hx : exec ge fn i rs m = .Next rs' m') (choices : Nat → Flags) :
    ∃ t, Steps E.Stop choices s (emits.map fun p : Nat => E.at f p) t ∧ Match E (.State rs' m') t := by
  cases hA : A.stale with
  | false =>
    obtain ⟨t,ht,hf,_,hw⟩ := h.lowered_known good wide (h.flags hA) formed low code sp spots parted hx choices
    exact ⟨t,ht,hf.flow hw next⟩
  | true =>
    obtain ⟨rs₁,hx₁,ha,hc⟩ := wiped_exec low (blind hA) hx
    have h₀ : Facts E (wipe rs) m s f k pc A e cs := h.alike (wipe_alike rs) (b := A.stale) fun _ => wipe_flags rs _
    obtain ⟨t,ht,hf,hfl,hw⟩ := h₀.lowered_known good (wide.alike (wipe_alike rs) A.stale) (wipe_flags rs _) formed low code sp spots parted hx₁ choices
    refine ⟨t,ht,(hf.alike ha (b := (A.after i ops).stale) fun hb c n hn => hfl c n ?_).flow (hw.alike ha _) next⟩
    have hb : (A.stale && retains i) = false := hb
    rw [hA, Bool.true_and] at hb
    rw [hc hb]
    exact hn

theorem Facts.plain_step {E : Env} {ge : genv} (good : E.Good ge) {rs m s f k A e cs fn}
    {pc : Nat} {i : Asm.Instruction} {ops emits pc' rs' m'} (h : Facts E rs m s f k pc A e cs)
    (formed : A.Formed) (wide : Wide E rs m A e) (low : lower i = some ops) (code : f.follows ops pc = some (emits,pc'))
    (sp : rsp ∉ touched i ops) (blind : A.stale = true → consults i = false)
    (integers : ∀ r ∈ scalars i, num r ∈ A.plain) (next : f.Flows (k+1) (A.after i ops) pc')
    (hx : exec ge fn i rs m = .Next rs' m') (choices : Nat → Flags) :
    ∃ t, Steps E.Stop choices s (emits.map fun p : Nat => E.at f p) t ∧ Match E (.State rs' m') t :=
  h.lowered_step good formed wide low code sp blind (.inl fun r hr => (h.plain r (integers r hr)).spot) (fun a b e => by
    subst e
    have := h.plain a (integers a (.head _))
    unfold Unjoined
    split
    · next hp _ => exact (this _ _ hp).elim
    · trivial) next hx choices

/-! ## Moving RSP -/

/-- Any single operation of the lowering, at its place in the function. -/
private theorem Facts.single {E : Env} {ge : genv} (good : E.Good ge) {rs m s f k A e cs}
    {pc size : Nat} {i : Asm.Instruction} {op rs' m'} (h : Facts E rs m s f k pc A e cs)
    (formed : A.Formed) (code : f.fetch pc = some ⟨size,op⟩)
    (L : Lowered E.w i rs rs' m m' [op] s) (choices : Nat → Flags) :
    ∃ t, Steps E.Stop choices s ([pc].map fun p : Nat => E.at f p) t ∧ t.rip = E.at f (pc+size) ∧
      t.mem = s.mem ∧ RegRel E.w rs' t.regs ∧ FlagRel rs' t.flags ∧ FloatRel E.w rs' t.xmm ∧
      ∀ r ∉ op.writes, t.regs r = s.regs r := by
  obtain ⟨t,ht,hrip,hmem,hr,hf,hv⟩ := L.run (E.at f (pc+size)) (choices 0)
  have hsmall : e + A.frame < 2^63 := Nat.lt_of_lt_of_le (h.small good formed) (by decide)
  exact ⟨t,run_one good h.table hsmall code h.outside h.rip h.rsp_eq ht,hrip,hmem,hr,hf,hv,
    fun r hr => Op.exec_writes ht hr⟩

private theorem word_nat (n : LCC.Int64) : BitVec.ofInt 64 (n.toNat : Int) = n := by
  rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem of_long (n : LCC.Int64) : POfs.of_int64 n = BitVec.ofInt 64 (n.toNat : Int) := rfl

theorem callee_rsp {r : Reg} (h : r ∈ callee) : r ≠ rsp := by
  intro e; subst e; revert h; decide

private theorem Facts.enter_known {E : Env} {ge : genv} (good : E.Good ge) {rs m s f k A e cs fn}
    {pc size : Nat} {n : LCC.Int64} {area rs' m'} (h : Facts E rs m s f k pc A e cs)
    (flags : FlagRel rs s.flags) (formed : A.Formed)
    (code : f.fetch pc = some ⟨size,.alu true .sub rsp (.imm (I64.signed n))⟩)
    (bare : A.frame = 0 ∧ A.saved = [] ∧ A.slot = none ∧ A.spill = []) (wide : Wide E rs m A e)
    (next : f.Flows (k+1) { A with
      frame := n.toNat, area := area, stale := false, wide := A.wide.filter (·.1 ≠ rsp) } (pc+size))
    (hx : exec ge fn (.Psubq_ri .RSP n) rs m = .Next rs' m') (choices : Nat → Flags) :
    ∃ t, Steps E.Stop choices s ([pc].map fun p : Nat => E.at f p) t ∧
      Match E (.State rs' m') t := by
  have L := lower_sound (w := E.w) (i := .Psubq_ri .RSP n) rfl hx nofun (.inl nofun) nofun h.regs flags h.floats
  obtain ⟨t,ht,hrip,hmem,hregs,hflags,hfloats,hsame⟩ := h.single good formed code L choices
  have other : ∀ r : Ireg, r ≠ .RSP → rs' (.IR r) = rs (.IR r) := fun r hr =>
    L.same r (by simpa [touched, Op.writes] using fun e => hr (num_inj e))
  have hm := L.mem
  subst hm
  have hwide : Wide E rs' m' { A with
      frame := n.toNat, area := area, stale := false, wide := A.wide.filter (·.1 ≠ rsp) } e := by
    intro x hx
    obtain ⟨hx,hn⟩ := List.mem_filter.mp hx
    obtain ⟨pos,r,hr,q,lo,hi,hq,act,l1,l2⟩ := wide x hx
    have hne : r ≠ .RSP := fun e => of_decide_eq_true hn (by rw [← hr, e]; rfl)
    have := formed.2.2.2.2.2.1
    refine ⟨pos,r,hr,q,lo,hi,(other r hne).trans hq,?_,l1,l2⟩
    exact act.lifted (by omega) (by omega) (by dsimp only; omega)
  refine ⟨t,ht,Facts.flow (e := e) (cs := cs) ?_ hwide next⟩
  refine ⟨h.table,?_,?_,hrip,hregs,fun _ => hflags,hfloats,?_,h.bounded,by rw [hmem]; exact h.data,?_,?_,h.low,?_,?_,?_,?_,?_,
    fun r hr hn => by rw [hsame r (by simpa [Op.writes] using hn)]; exact h.short r hr hn⟩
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
    · rw [other r e, hsame _ (by simpa [Op.writes] using show num r ≠ rsp from fun e' => e (num_inj (b := .RSP) e'))]
      exact h.clean r hr

theorem Facts.enter_step {E : Env} {ge : genv} (good : E.Good ge) {rs m s f k A e cs fn}
    {pc size : Nat} {n : LCC.Int64} {area rs' m'} (h : Facts E rs m s f k pc A e cs) (formed : A.Formed)
    (code : f.fetch pc = some ⟨size,.alu true .sub rsp (.imm (I64.signed n))⟩)
    (bare : A.frame = 0 ∧ A.saved = [] ∧ A.slot = none ∧ A.spill = []) (wide : Wide E rs m A e)
    (next : f.Flows (k+1) { A with
      frame := n.toNat, area := area, stale := false, wide := A.wide.filter (·.1 ≠ rsp) } (pc+size))
    (hx : exec ge fn (.Psubq_ri .RSP n) rs m = .Next rs' m') (choices : Nat → Flags) :
    ∃ t, Steps E.Stop choices s ([pc].map fun p : Nat => E.at f p) t ∧ Match E (.State rs' m') t :=
  Facts.enter_known good h.wiped (wipe_flags rs _) formed code bare wide.wiped next (wiped_clear rfl rfl rfl hx) choices

private theorem Facts.leave_known {E : Env} {ge : genv} (good : E.Good ge) {rs m s f k A e cs fn}
    {pc size : Nat} {n : LCC.Int64} {rs' m'} (h : Facts E rs m s f k pc A e cs)
    (flags : FlagRel rs s.flags) (formed : A.Formed)
    (code : f.fetch pc = some ⟨size,.alu true .add rsp (.imm (I64.signed n))⟩)
    (whole : A.frame = n.toNat)
    (next : f.Reaches (k+1) A.released (pc+size))
    (hx : exec ge fn (.Paddq_ri .RSP n) rs m = .Next rs' m') (choices : Nat → Flags) :
    ∃ t, Steps E.Stop choices s ([pc].map fun p : Nat => E.at f p) t ∧
      Match E (.State rs' m') t := by
  have L := lower_sound (w := E.w) (i := .Paddq_ri .RSP n) rfl hx nofun (.inl nofun) nofun h.regs flags h.floats
  obtain ⟨t,ht,hrip,hmem,hregs,hflags,hfloats,hsame⟩ := h.single good formed code L choices
  refine ⟨t,ht,Facts.arrive (e := e) (cs := cs) ?_ next⟩
  have other : ∀ r : Ireg, r ≠ .RSP → rs' (.IR r) = rs (.IR r) := fun r hr =>
    L.same r (by simpa [touched, Op.writes] using fun e => hr (num_inj e))
  have hm := L.mem
  subst hm
  refine ⟨h.table,?_,?_,hrip,hregs,fun _ => hflags,hfloats,?_,h.bounded,by rw [hmem]; exact h.data,?_,?_,h.low,?_,?_,?_,?_,?_,
    fun r hr hn => by rw [hsame r (by simpa [Op.writes] using hn)]; exact h.short r hr hn⟩
  · rw [L.pc, h.pc, next_index]
  · cases hx
    change Pregmap.set (.IR .RSP) (Val.addl (rs (.IR .RSP)) (.Vlong n)) rs (.IR .RSP) = _
    refine (if_pos rfl).trans ?_
    rw [h.sp, whole]
    change Val.Vptr _ (POfs.add (ofs _) (POfs.of_int64 n)) = _
    rw [of_long, ofs_add, show ((e + n.toNat : Nat) : Int) - (n.toNat : Int) = ((e + 0 : Nat) : Int) by omega]
    rfl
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
    · rw [other r e, hsame _ (by simpa [Op.writes] using show num r ≠ rsp from fun e' => e (num_inj (b := .RSP) e'))]
      exact h.clean r hr
theorem Facts.leave_step {E : Env} {ge : genv} (good : E.Good ge) {rs m s f k A e cs fn}
    {pc size : Nat} {n : LCC.Int64} {rs' m'} (h : Facts E rs m s f k pc A e cs) (formed : A.Formed)
    (code : f.fetch pc = some ⟨size,.alu true .add rsp (.imm (I64.signed n))⟩)
    (whole : A.frame = n.toNat)
    (next : f.Reaches (k+1) A.released (pc+size))
    (hx : exec ge fn (.Paddq_ri .RSP n) rs m = .Next rs' m') (choices : Nat → Flags) :
    ∃ t, Steps E.Stop choices s ([pc].map fun p : Nat => E.at f p) t ∧ Match E (.State rs' m') t :=
  Facts.leave_known good h.wiped (wipe_flags rs _) formed code whole next (wiped_clear rfl rfl rfl hx) choices

end LCC.Binary.Calls
