/- Relate Linear's overlapping local and outgoing slots to ARM Mach
   byte memory. Incoming parameters use the caller's frame separately. -/
import LCC.ARM.Stackingproof
import LCC.ARM.LinearSemantics

namespace LCC.ARM.Stacking
open Asmgen (Lessdef)

def position (b : Bounds) (sl : Slot) (ofs : Int) :=
  match sl with
  | .Local => offset_local (make_env b) ofs
  | _ => offset_arg ofs

structure SlotOk (b : Bounds) (sl : Slot) (ofs : Int) (ty : Typ) : Prop where
  writable : Lineartyping.slot_writable sl = true
  nonneg : 0 ≤ ofs
  aligned : typealign ty ∣ ofs
  fits : Bounds.slot_within_bounds b sl ofs ty

variable {b : Bounds} {sl sl' : Slot} {ofs ofs' : Int} {ty ty' : Typ} {cfg : Config}
  {ls : Linear.locset} {rs : Mach.regset} {block : Block} {m : Mem}

private theorem bytes (t : Typ) : size_chunk (chunk_of_type t) = 4 * slot_typesize t := by
  cases t <;> rfl

theorem SlotOk.interval (h : SlotOk b sl ofs ty) :
    0 ≤ position b sl ofs ∧
    position b sl ofs + size_chunk (chunk_of_type ty) ≤ (make_env b).fe_size ∧
    (position b sl ofs + size_chunk (chunk_of_type ty) ≤ (make_env b).fe_ofs_link ∨
     ((make_env b).fe_ofs_local ≤ position b sl ofs ∧
      position b sl ofs + size_chunk (chunk_of_type ty) ≤ (make_env b).fe_ofs_callee_save)) := by
  obtain ⟨a,d,e,f,g,i,j,k⟩ := frame_env_bounds b
  have := b.bound_local_pos
  have := b.bound_stack_data_pos
  obtain ⟨w,n,_,h⟩ := h
  rw [bytes]
  cases sl <;> simp [Lineartyping.slot_writable,Bounds.slot_within_bounds,position,
    offset_local,offset_arg,fe_ofs_arg] at w h d ⊢ <;> omega

theorem SlotOk.alignment (h : SlotOk b sl ofs ty) :
    cfg.target.align_chunk (chunk_of_type ty) ∣ position b sl ofs := by
  have ha := (frame_env_aligned b).2.1
  have hd := h.aligned
  have hs : cfg.target.align_chunk (chunk_of_type ty) = 4 * typealign ty := by
    cases ty <;> rfl
  rw [hs]
  obtain ⟨v,hv⟩ := hd
  rw [hv]
  have mul : 4 * typealign ty ∣ 4 * (typealign ty * v) := ⟨v, Int.mul_assoc _ _ _ |>.symm⟩
  cases sl
  · exact Int.dvd_add (Int.dvd_trans (show 4 * typealign ty ∣ 8 by cases ty <;> decide) ha) mul
  · simpa [position,offset_arg,fe_ofs_arg] using mul
  · simpa [position,offset_arg,fe_ofs_arg] using mul

theorem SlotOk.disjoint (h : SlotOk b sl ofs ty) (h' : SlotOk b sl' ofs' ty')
    (hd : Loc.diff (.S sl ofs ty) (.S sl' ofs' ty')) :
    Intv.disjoint (position b sl ofs, position b sl ofs + size_chunk (chunk_of_type ty))
      (position b sl' ofs', position b sl' ofs' + size_chunk (chunk_of_type ty')) := by
  obtain ⟨_,a,_,l,_,_,_,_⟩ := frame_env_bounds b
  have l' : (make_env b).fe_ofs_link ≤ (make_env b).fe_ofs_local := by
    have := (frame_env_bounds b).2.2.1
    omega
  intro x hx hy
  obtain ⟨w,n,_,f⟩ := h
  obtain ⟨w',n',_,f'⟩ := h'
  cases sl <;> cases sl' <;>
    simp [Lineartyping.slot_writable,Bounds.slot_within_bounds,position,offset_local,offset_arg,
      fe_ofs_arg,Loc.diff,Intv.In,bytes] at w w' f f' a hd hx hy <;> omega

/-- Data relation for one allocated frame. The register and slot
    comparisons allow refinement of a Linear undefined value. -/
structure SlotMatch (cfg : Config) (b : Bounds) (block : Block)
    (ls : Linear.locset) (rs : Mach.regset) (m : Mem) : Prop where
  size : (make_env b).fe_size ≤ I32.max_unsigned
  access : Mem.range_perm m block 0 (make_env b).fe_size .Cur .Writable
  regs : ∀ r, Lessdef (ls (.R r)) (rs r)
  cells : ∀ sl ofs ty, SlotOk b sl ofs ty →
    ∃ v, Memory.load cfg (chunk_of_type ty) m block (position b sl ofs) = some v ∧
      Lessdef (ls (.S sl ofs ty)) v

private theorem read_slot (ok : SlotOk b sl ofs ty)
    (access : Mem.range_perm m block 0 (make_env b).fe_size .Cur .Writable) (cfg : Config) :
    ∃ v, Memory.load cfg (chunk_of_type ty) m block (position b sl ofs) = some v := by
  obtain ⟨lo,hi,_⟩ := ok.interval
  obtain ⟨xs,hx⟩ := Mem.range_perm_loadbytes m block (position b sl ofs)
    (size_chunk (chunk_of_type ty)) (Mem.range_perm_implies _ _ _ _ _ _ _
      (fun x h => access x (by omega)) .perm_W_R)
  rw [Memory.load,if_pos ok.alignment,hx]
  exact ⟨_,rfl⟩

theorem slot_init (cfg : Config) (b : Bounds)
    (hs : (make_env b).fe_size ≤ I32.max_unsigned)
    (hw : Mem.range_perm m block 0 (make_env b).fe_size .Cur .Writable) (rs : Mach.regset) :
    SlotMatch cfg b block (Locmap.init Vundef) rs m := by
  refine ⟨hs,hw,fun _ => .inl rfl,?_⟩
  intro sl ofs ty h
  obtain ⟨v,hv⟩ := read_slot h hw cfg
  exact ⟨v,hv,.inl rfl⟩

theorem SlotMatch.write (h : SlotMatch cfg b block ls rs m) (ok : SlotOk b sl ofs ty)
    (src : Mreg) :
    ∃ tm, Memory.store cfg (chunk_of_type ty) m block (position b sl ofs) (rs src) = some tm ∧
      SlotMatch cfg b block (Locmap.set (.S sl ofs ty) (ls (.R src)) ls) rs tm := by
  obtain ⟨lo,hi,_⟩ := ok.interval
  obtain ⟨tm,store⟩ := Memory.store_exists cfg (chunk_of_type ty) m block
    (position b sl ofs) (rs src) (fun x hx => h.access x (by omega)) ok.alignment
  have hw : Mem.range_perm tm block 0 (make_env b).fe_size .Cur .Writable := by
    intro x hx
    rw [Mem.perm,Memory.store_access store]
    exact h.access x hx
  refine ⟨tm,store,h.size,hw,?_,?_⟩
  · intro r
    rw [Locmap.gso _ _ (by trivial : Loc.diff (.S sl ofs ty) (.R r))]
    exact h.regs r
  · intro s i t ht
    by_cases he : Loc.S sl ofs ty = .S s i t
    · cases he
      refine ⟨_,Memory.load_store_same store,?_⟩
      rw [Locmap.gss]
      rcases h.regs src with e|e
      · rw [e]
        exact .inl (by cases ty <;> rfl)
      · rw [e]
        exact .inr rfl
    by_cases hd : Loc.diff (.S sl ofs ty) (.S s i t)
    · rw [Locmap.gso _ _ hd,Memory.load_store_other store _ _ _
        (.inr (Intv.disjoint_sym _ _ (ok.disjoint ht hd)))]
      exact h.cells _ _ _ ht
    · obtain ⟨v,hv⟩ := read_slot ht hw cfg
      exact ⟨v,hv,.inl (by simp [Locmap.set,he,hd])⟩

theorem SlotMatch.setreg (h : SlotMatch cfg b block ls rs m) (dst : Mreg)
    {v tv : Val} (hv : Lessdef v tv) :
    SlotMatch cfg b block (Locmap.set (.R dst) v ls) (Mach.Regmap.set dst tv rs) m := by
  refine ⟨h.size,h.access,?_,?_⟩
  · intro r
    by_cases he : dst = r
    · subst r
      simpa [Mach.Regmap.set] using hv
    rw [Locmap.gso _ _ (show Loc.diff (.R dst) (.R r) from he)]
    simp only [Mach.Regmap.set,if_neg (Ne.symm he)]
    exact h.regs r
  · intro s i t ok
    rw [Locmap.gso _ _ (by trivial : Loc.diff (.R dst) (.S s i t))]
    exact h.cells _ _ _ ok

theorem SlotOk.address (ok : SlotOk b sl ofs ty) (size : (make_env b).fe_size ≤ I32.max_unsigned) :
    I32.unsigned (I32.repr (position b sl ofs)) = position b sl ofs := by
  have := size_chunk_pos (chunk_of_type ty)
  obtain ⟨lo,hi,_⟩ := ok.interval
  exact I32.unsigned_repr _ lo (by omega)

theorem SlotOk.checked {f : Linear.Function}
    (hs : Lineartyping.slot_valid cfg f sl ofs ty = true)
    (hw : Lineartyping.slot_writable sl = true)
    (hb : Bounds.slot_within_bounds (Bounds.function_bounds cfg f) sl ofs ty) :
    SlotOk (Bounds.function_bounds cfg f) sl ofs ty := by
  cases sl <;> simp [Lineartyping.slot_valid,Lineartyping.slot_writable] at hs hw
  all_goals exact ⟨rfl,hs.1,hs.2,hb⟩

variable [Mach.Host] (ext : ExternalCall) (ra : Mach.Function → Mach.Code → Ptrofs → Prop)
  (ge : Mach.genv) (stack : List Mach.Stackframe) (fb : Block) (c : Linear.Code)

/-- Execute the actual translated instruction, and preserve all valid
    frame cells including invalidated partially overlapping values. -/
theorem setstack_step (h : SlotMatch cfg b block ls rs m) (ok : SlotOk b sl ofs ty)
    (src : Mreg) :
    let tr := transl_code (make_env b)
    ∃ tm, Mach.Step cfg ext ra ge
      (.State stack fb (Vptr block 0) (tr (.Lsetstack src sl ofs ty :: c)) rs m) []
      (.State stack fb (Vptr block 0) (tr c) rs tm) ∧
      SlotMatch cfg b block
        (Locmap.set (.S sl ofs ty) (ls (.R src)) (LTL.undef_regs (destroyed_by_setstack ty) ls))
        rs tm := by
  obtain ⟨tm,store,post⟩ := h.write ok src
  have hs : Mach.store_stack cfg m (Vptr block 0) ty
      (I32.repr (position b sl ofs)) (rs src) = some tm := by
    change Memory.store cfg _ _ _ (I32.unsigned (I32.add I32.zero (I32.repr (position b sl ofs)))) _ = _
    rw [I32.add_zero_l,ok.address h.size]
    exact store
  refine ⟨tm,?_,post⟩
  have hw := ok.writable
  cases sl <;> first | contradiction | exact .exec_Msetstack _ _ _ _ _ _ _ _ _ _ _ hs rfl

theorem getstack_step (h : SlotMatch cfg b block ls rs m) (ok : SlotOk b sl ofs ty)
    (dst : Mreg) :
    let tr := transl_code (make_env b)
    ∃ ts, Mach.Step cfg ext ra ge
      (.State stack fb (Vptr block 0) (tr (.Lgetstack sl ofs ty dst :: c)) rs m) []
      (.State stack fb (Vptr block 0) (tr c) ts m) ∧
      SlotMatch cfg b block
        (Locmap.set (.R dst) (ls (.S sl ofs ty)) (LTL.undef_regs (LTL.destroyed_by_getstack sl) ls))
        ts m := by
  obtain ⟨v,load,hv⟩ := h.cells _ _ _ ok
  have hl : Mach.load_stack cfg m (Vptr block 0) ty (I32.repr (position b sl ofs)) = some v := by
    change Memory.load cfg _ _ _ (I32.unsigned (I32.add I32.zero (I32.repr (position b sl ofs)))) = _
    rw [I32.add_zero_l,ok.address h.size]
    exact load
  have hw := ok.writable
  cases sl <;> first | contradiction | exact ⟨_,.exec_Mgetstack _ _ _ _ _ _ _ _ _ _ hl,h.setreg dst hv⟩

/-- A callee reads the caller's outgoing words via its saved stack
    pointer. These cells reside outside the current frame. -/
def Incoming (cfg : Config) (sg : Signature) (parent : Val) (ls : Linear.locset) (m : Mem) :=
  ∀ ofs ty, Loc.S .Incoming ofs ty ∈ regs_of_rpairs (loc_parameters cfg sg) →
    ∃ v, Mach.load_stack cfg m parent ty (I32.repr (offset_arg ofs)) = some v ∧
      Lessdef (ls (.S .Incoming ofs ty)) v

theorem outgoing_to_incoming {caller : Linear.Function} {sg : Signature}
    {callee : Sum Mreg Ident} (site : .Lcall sg callee ∈ caller.fn_code)
    (h : SlotMatch cfg (Bounds.function_bounds cfg caller) block ls rs m) :
    Incoming cfg sg (Vptr block 0) (LTL.call_regs ls) m := by
  intro ofs ty hi
  have ho := incoming_slot_in_parameters cfg _ _ _ hi
  have ha := loc_arguments_acceptable_2 cfg sg _ ho
  have ok : SlotOk (Bounds.function_bounds cfg caller) .Outgoing ofs ty :=
    ⟨rfl,ha.1,ha.2,Int.le_trans (loc_arguments_bounded cfg _ _ _ ho)
      (Bounds.call_area cfg caller _ _ site)⟩
  obtain ⟨v,load,hv⟩ := h.cells _ _ _ ok
  refine ⟨v,?_,hv⟩
  change Memory.load cfg _ _ _ (I32.unsigned (I32.add I32.zero (I32.repr (position (Bounds.function_bounds cfg caller) .Outgoing ofs)))) = _
  rw [I32.add_zero_l]
  rw [ok.address h.size]
  exact load

variable {f : Linear.Function} {tf : Mach.Function} {src dst : Mreg}
  {lge : Linear.genv} {s : List Linear.Stackframe} {sp : Val} {lm : Mem}
  {tr : Trace} {out : Linear.State}

/-- One checked Linear write takes exactly one Mach step in a matching
    writable frame. No equality of the source and target memory is used. -/
theorem setstack_preserved
    (step : Linear.Step cfg ext lge
      (.State s f sp (.Lsetstack src sl ofs ty :: c) ls lm) tr out)
    (wt : Lineartyping.wt_function cfg f = true)
    (site : .Lsetstack src sl ofs ty ∈ f.fn_code)
    (h : SlotMatch cfg (Bounds.function_bounds cfg f) block ls rs m) :
    let code := transl_code (make_env (Bounds.function_bounds cfg f))
    ∃ ls' tm, out = .State s f sp c ls' lm ∧ Mach.Step cfg ext ra ge
      (.State stack fb (Vptr block 0) (code (.Lsetstack src sl ofs ty :: c)) rs m) tr
      (.State stack fb (Vptr block 0) (code c) rs tm) ∧
      SlotMatch cfg (Bounds.function_bounds cfg f) block ls' rs tm := by
  cases step with
  | exec_Lsetstack _ _ _ _ _ _ _ _ _ _ _ hrs =>
    subst_vars
    have valid := List.all_eq_true.mp wt _ site
    rw [Lineartyping.wt_instr,Bool.and_eq_true] at valid
    have bound := (Bounds.function_is_within_bounds cfg f _ site).2.1 sl ofs ty (by simp [Bounds.slots])
    obtain ⟨tm,next,post⟩ := setstack_step ext ra ge stack fb c h
      (SlotOk.checked valid.1 valid.2 bound) src
    exact ⟨_,tm,rfl,next,post⟩

theorem getparam_step (h : SlotMatch cfg b block ls rs m)
    (hi : Incoming cfg f.fn_sig (Mach.parent_sp stack) ls m)
    (arg : Loc.S .Incoming ofs ty ∈ regs_of_rpairs (loc_parameters cfg f.fn_sig))
    (fn : ge.find_funct_ptr fb = some (.Internal tf))
    (link : Mach.load_stack cfg m (Vptr block 0) Tptr tf.fn_link_ofs = some (Mach.parent_sp stack))
    (dst : Mreg) :
    let code := transl_code (make_env b)
    ∃ ts, Mach.Step cfg ext ra ge
      (.State stack fb (Vptr block 0) (code (.Lgetstack .Incoming ofs ty dst :: c)) rs m) []
      (.State stack fb (Vptr block 0) (code c) ts m) ∧
      SlotMatch cfg b block
        (Locmap.set (.R dst) (ls (.S .Incoming ofs ty))
          (LTL.undef_regs (LTL.destroyed_by_getstack .Incoming) ls)) ts m := by
  obtain ⟨v,load,hv⟩ := hi ofs ty arg
  have tmp := h.setreg temp_for_parent_frame (v := Vundef) (tv := Vundef) (.inr rfl)
  exact ⟨_,.exec_Mgetparam _ _ _ _ _ _ _ _ _ _ _ _ fn link load rfl,tmp.setreg dst hv⟩

theorem getstack_preserved
    (step : Linear.Step cfg ext lge
      (.State s f sp (.Lgetstack sl ofs ty dst :: c) ls lm) tr out)
    (wt : Lineartyping.wt_function cfg f = true)
    (site : .Lgetstack sl ofs ty dst ∈ f.fn_code)
    (h : SlotMatch cfg (Bounds.function_bounds cfg f) block ls rs m)
    (hi : Incoming cfg f.fn_sig (Mach.parent_sp stack) ls m)
    (fn : ge.find_funct_ptr fb = some (.Internal tf))
    (link : Mach.load_stack cfg m (Vptr block 0) Tptr tf.fn_link_ofs = some (Mach.parent_sp stack)) :
    let code := transl_code (make_env (Bounds.function_bounds cfg f))
    ∃ ls' ts, out = .State s f sp c ls' lm ∧ Mach.Step cfg ext ra ge
      (.State stack fb (Vptr block 0) (code (.Lgetstack sl ofs ty dst :: c)) rs m) tr
      (.State stack fb (Vptr block 0) (code c) ts m) ∧
      SlotMatch cfg (Bounds.function_bounds cfg f) block ls' ts m := by
  cases step with
  | exec_Lgetstack _ _ _ _ _ _ _ _ _ _ _ hrs =>
    subst_vars
    have valid := List.all_eq_true.mp wt _ site
    rw [Lineartyping.wt_instr,Bool.and_eq_true] at valid
    have bound := (Bounds.function_is_within_bounds cfg f _ site).2.1 sl ofs ty (by simp [Bounds.slots])
    cases sl
    case Incoming =>
      have arg := valid.2
      rw [Lineartyping.slot_valid,Bool.and_eq_true] at arg
      obtain ⟨ts,next,post⟩ := getparam_step (f := f) ext ra ge stack fb c h hi
        (of_decide_eq_true arg.1) fn link dst
      exact ⟨_,ts,rfl,next,post⟩
    all_goals
      obtain ⟨ts,next,post⟩ := getstack_step ext ra ge stack fb c h
        (SlotOk.checked valid.2 rfl bound) dst
      exact ⟨_,ts,rfl,next,post⟩

theorem alloc_frame (cfg : Config) (b : Bounds) (m : Mem) (rs : Mach.regset)
    (hs : (make_env b).fe_size ≤ I32.max_unsigned) :
    let (m',block) := Mem.alloc m 0 (make_env b).fe_size
    SlotMatch cfg b block (Locmap.init Vundef) rs m' := by
  cases he : Mem.alloc m 0 (make_env b).fe_size with
  | mk tm bid =>
    apply slot_init _ _ hs
    intro p hp
    exact Mem.perm_implies _ _ _ _ _ _ (Mem.perm_alloc_2 _ _ _ _ _ he p .Cur hp) (.perm_F_any _)

theorem SlotMatch.undef_regs (h : SlotMatch cfg b block ls rs m) (regs : List Mreg) :
    SlotMatch cfg b block (LTL.undef_regs regs ls) (Mach.undef_regs regs rs) m := by
  induction regs with
  | nil => exact h
  | cons r _ ih => exact ih.setreg r (v := Vundef) (tv := Vundef) (.inr rfl)

theorem SlotMatch.setres (h : SlotMatch cfg b block ls rs m) (res : BuiltinRes Mreg)
    {v tv : Val} (hv : Lessdef v tv) :
    SlotMatch cfg b block (Locmap.setres res v ls) (Mach.set_res res tv rs) m := by
  induction res generalizing ls rs v tv with
  | BR r => exact h.setreg r hv
  | BR_none => exact h
  | BR_splitlong hi lo ih il =>
    have parts : Lessdef (Val.hiword v) (Val.hiword tv) ∧ Lessdef (Val.loword v) (Val.loword tv) := by
      rcases hv with rfl | rfl
      · exact ⟨.inl rfl,.inl rfl⟩
      · exact ⟨.inr rfl,.inr rfl⟩
    exact il (ih h parts.1) parts.2

end LCC.ARM.Stacking
