/- Function entry and exit of ARM Stacking: agreement of registers and
   locations, allocation of the larger target frame, the callee-save
   sequences and the parallel free (backend/Stackingproof.v). -/
import LCC.ARM.StackingFrames

namespace LCC.ARM.Stacking

open LCC.Separation hiding minjection alloc_parallel_rule free_parallel_rule contains hasvalue
open LCC.ARM.Separation

variable {cfg : Config} {b : Bounds} {j j' : Meminj} {sp sp' : Block}
  {ls ls' ls₀ : Linear.locset} {rs : Mach.regset} {parent ret : Val} {m m' m₁ m₁' m₂ : Mem}
  {P : Massert} {r : Mreg} {v tv : Val}

/-! ## Agreement of registers -/

def agree_regs (j : Meminj) (ls : Linear.locset) (rs : Mach.regset) : Prop :=
  ∀ r, Val.inject j (ls (.R r)) (rs r)

theorem agree_reglist (h : agree_regs j ls rs) (l : List Mreg) :
    Val.inject_list j (LTL.reglist ls l) (Mach.reglist rs l) := by
  induction l with
  | nil => exact .nil
  | cons r l ih => exact .cons (h r) ih

theorem agree_regs.setreg (h : agree_regs j ls rs) (hv : Val.inject j v tv) :
    agree_regs j (Locmap.set (.R r) v ls) (Mach.Regmap.set r tv rs) := by
  intro x
  by_cases e : r = x
  · subst e; simpa [Mach.Regmap.set] using hv
  · rw [Locmap.gso _ _ (show Loc.diff (.R r) (.R x) from e)]
    simp only [Mach.Regmap.set,if_neg (Ne.symm e)]
    exact h x

theorem hiword_inj (h : Val.inject j v tv) : Val.inject j v.hiword tv.hiword := h.hiword
theorem loword_inj (h : Val.inject j v tv) : Val.inject j v.loword tv.loword := h.loword

theorem agree_regs.setpair (h : agree_regs j ls rs) (p : Rpair Mreg) (hv : Val.inject j v tv) :
    agree_regs j (Locmap.setpair p v ls) (Mach.set_pair p tv rs) := by
  cases p with
  | One r => exact h.setreg hv
  | Twolong hi lo => exact (h.setreg hv.hiword).setreg hv.loword

theorem agree_regs.setres (res : BuiltinRes Mreg) (h : agree_regs j ls rs) (hv : Val.inject j v tv) :
    agree_regs j (Locmap.setres res v ls) (Mach.set_res res tv rs) := by
  induction res generalizing ls rs v tv with
  | BR r => exact h.setreg hv
  | BR_none => exact h
  | BR_splitlong hi lo ih il => exact il (ih h hv.hiword) hv.loword

theorem agree_regs.undef (h : agree_regs j ls rs) (l : List Mreg) :
    agree_regs j (LTL.undef_regs l ls) (Mach.undef_regs l rs) := by
  induction l with
  | nil => exact h
  | cons r l ih => exact ih.setreg (.undef _)

theorem agree_regs.undef_caller_save (h : agree_regs j ls rs) :
    agree_regs j (LTL.undef_caller_save_regs ls) (Mach.undef_caller_save_regs rs) := by
  intro r
  simp only [LTL.undef_caller_save_regs,Mach.undef_caller_save_regs]
  split
  · exact h r
  · exact .undef _

theorem agree_regs.setslot (h : agree_regs j ls rs) (sl : Slot) (ofs : Int) (ty : Typ) (v : Val) :
    agree_regs j (Locmap.set (.S sl ofs ty) v ls) rs := by
  intro r
  rw [Locmap.gso _ _ (by trivial : Loc.diff (.S sl ofs ty) (.R r))]
  exact h r

theorem agree_regs.incr (h : agree_regs j ls rs) (up : inject_incr j j') : agree_regs j' ls rs :=
  fun r => (h r).incr up

/-! ## Agreement of the locations a function must preserve -/

def Within (b : Bounds) (r : Mreg) : Prop := is_callee_save r = true → r ∈ b.used_callee_save

structure agree_locs (cfg : Config) (f : Linear.Function) (ls ls₀ : Linear.locset) : Prop where
  unused : ∀ r, ¬ Within (Bounds.function_bounds cfg f) r → ls (.R r) = ls₀ (.R r)
  incoming : ∀ ofs ty, Loc.S .Incoming ofs ty ∈ regs_of_rpairs (loc_parameters cfg f.fn_sig) →
    ls (.S .Incoming ofs ty) = ls₀ (.S .Outgoing ofs ty)

variable {f : Linear.Function} {tf : Mach.Function}

theorem agree_locs.setreg (h : agree_locs cfg f ls ls₀) (w : Within (Bounds.function_bounds cfg f) r)
    (v : Val) : agree_locs cfg f (Locmap.set (.R r) v ls) ls₀ := by
  refine ⟨fun x n => ?_,fun ofs ty i => ?_⟩
  · rw [Locmap.gso _ _ (show Loc.diff (.R r) (.R x) from by rintro rfl; exact n w)]
    exact h.unused x n
  · rw [Locmap.gso _ _ (by trivial : Loc.diff (.R r) (.S .Incoming ofs ty))]
    exact h.incoming ofs ty i

theorem agree_locs.undef (h : agree_locs cfg f ls ls₀) (l : List Mreg)
    (w : ∀ r ∈ l, Within (Bounds.function_bounds cfg f) r) :
    agree_locs cfg f (LTL.undef_regs l ls) ls₀ := by
  induction l with
  | nil => exact h
  | cons r l ih => exact (ih fun x hx => w x (.tail _ hx)).setreg (w r (.head _)) _

theorem agree_locs.setres (res : BuiltinRes Mreg) (h : agree_locs cfg f ls ls₀)
    (w : ∀ r ∈ params_of_builtin_res res, Within (Bounds.function_bounds cfg f) r) (v : Val) :
    agree_locs cfg f (Locmap.setres res v ls) ls₀ := by
  induction res generalizing ls v with
  | BR r => exact h.setreg (w r (by simp [params_of_builtin_res])) v
  | BR_none => exact h
  | BR_splitlong hi lo ih il =>
    exact il (ih h (fun r hr => w r (by simp [params_of_builtin_res,hr])) _)
      (fun r hr => w r (by simp [params_of_builtin_res,hr])) _

theorem agree_locs.setslot (h : agree_locs cfg f ls ls₀) {sl : Slot}
    (w : Lineartyping.slot_writable sl = true) (ofs : Int) (ty : Typ) (v : Val) :
    agree_locs cfg f (Locmap.set (.S sl ofs ty) v ls) ls₀ := by
  refine ⟨fun x n => ?_,fun o t i => ?_⟩
  · rw [Locmap.gso _ _ (by trivial : Loc.diff (.S sl ofs ty) (.R x))]
    exact h.unused x n
  · rw [Locmap.gso _ _ (show Loc.diff (.S sl ofs ty) (.S .Incoming o t) from
      .inl (by rintro rfl; exact absurd w (by decide)))]
    exact h.incoming o t i

theorem agree_locs.returned (h : agree_locs cfg f ls ls₀) (cs : agree_callee_save ls' ls) :
    agree_locs cfg f ls' ls₀ := by
  refine ⟨fun r n => ?_,fun ofs ty i => ?_⟩
  · have s : is_callee_save r = true := by
      cases e : is_callee_save r with
      | true => rfl
      | false => exact absurd (fun x => by rw [e] at x; contradiction) n
    rw [cs (.R r) s]; exact h.unused r n
  · rw [cs (.S .Incoming ofs ty) (by simp [callee_save_loc])]; exact h.incoming ofs ty i

theorem within_caller (b : Bounds) (h : is_callee_save r = false) : Within b r :=
  fun x => by rw [h] at x; contradiction

theorem destroyed_op_within (b : Bounds) (cfg : Config) (op : Operation) :
    ∀ r ∈ destroyed_by_op cfg op, Within b r := by
  intro r hr
  apply within_caller
  revert r
  cases op <;> simp only [destroyed_by_op] <;> try split
  all_goals decide

theorem undef_other (l : List Mreg) (ls : Linear.locset) (h : r ∉ l) :
    LTL.undef_regs l ls (.R r) = ls (.R r) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.mem_cons,not_or] at h
    exact (Locmap.gso _ _ (show Loc.diff (.R a) (.R r) from Ne.symm h.1)).trans (ih h.2)

theorem undef_slot (l : List Mreg) (ls : Linear.locset) (sl : Slot) (ofs : Int) (ty : Typ) :
    LTL.undef_regs l ls (.S sl ofs ty) = ls (.S sl ofs ty) := by
  induction l with
  | nil => rfl
  | cons a l ih => exact (Locmap.gso _ _ (by trivial : Loc.diff (.R a) (.S sl ofs ty))).trans ih

theorem setres_slot (res : BuiltinRes Mreg) (v : Val) (ls : Linear.locset) (sl : Slot) (ofs : Int) (ty : Typ) :
    Locmap.setres res v ls (.S sl ofs ty) = ls (.S sl ofs ty) := by
  induction res generalizing v ls with
  | BR r => exact Locmap.gso _ _ (by trivial : Loc.diff (.R r) (.S sl ofs ty))
  | BR_none => rfl
  | BR_splitlong hi lo ih il => exact (il _ _).trans (ih _ _)

/-- Register changes leave the frame unchanged. -/
theorem frame_regs (h : m ⊨ frame cfg b j sp ls ls₀ parent ret ** P)
    (same : ∀ sl ofs ty, ls' (.S sl ofs ty) = ls (.S sl ofs ty)) :
    m ⊨ frame cfg b j sp ls' ls₀ parent ret ** P :=
  frame_exten h (fun _ _ => id) (fun _ _ _ _ => .inr (same _ _ _)) (fun _ _ => rfl)

theorem frame_incr (h : m ⊨ frame cfg b j sp ls ls₀ parent ret ** P) (up : inject_incr j j') :
    m ⊨ frame cfg b j' sp ls ls₀ parent ret ** P :=
  frame_exten h (fun _ _ i => i.incr up) (fun _ _ _ _ => .inr rfl) (fun _ _ => rfl)

/-! ## Function entry -/

variable [Mach.Host] (ext : ExternalCall) (ra : Mach.Function → Mach.Code → Ptrofs → Prop) (ge : Mach.genv)

private theorem slot_chunk (t : Typ) : size_chunk (chunk_of_type t) = typesize t := by
  cases t <;> rfl

private theorem same_type {t : Typ} (h : v.has_type t) : Val.load_result (chunk_of_type t) v = v := by
  cases v <;> cases t <;> first | rfl | contradiction

/-- `save_correct` without typed registers: memory then holds the values
    as they are read back, and all other bytes are unchanged. -/
theorem save_area {regs : List Mreg} {p : Int} (hp : 0 ≤ p)
    (hu : size_callee_save_area_rec regs p ≤ I32.max_unsigned)
    (hw : Mem.range_perm m sp p (size_callee_save_area_rec regs p) .Cur .Writable) (k : Mach.Code) :
    ∃ m', (∀ stack fb, Mach.Steps cfg ext ra ge
        (.State stack fb (Vptr sp 0) (save_callee_save_rec regs p k) rs m) []
        (.State stack fb (Vptr sp 0) k rs m')) ∧
      Saved cfg m' sp (fun x => Val.load_result (chunk_of_type (mreg_type x)) (rs x)) regs p ∧
      m'.mem_access = m.mem_access ∧
      ∀ S : Block → Int → Prop, (∀ i, p ≤ i → i < size_callee_save_area_rec regs p → ¬ S sp i) →
        Mem.unchanged_on S m m' := by
  induction regs generalizing m p with
  | nil => exact ⟨m,fun _ _ => .refl _,trivial,rfl,fun _ _ => Mem.unchanged_on_refl _ _⟩
  | cons a regs ih =>
    let ty := mreg_type a
    let sz := typesize ty
    let pos := align p sz
    let stop := size_callee_save_area_rec regs (pos+sz)
    change stop ≤ _ at hu
    change Mem.range_perm m sp p stop _ _ at hw
    have hsz : 0 < sz := typesize_pos ty
    have hpos : p ≤ pos := align_le p sz hsz
    have hend : pos + sz ≤ stop := size_callee_save_area_rec_incr regs _
    have eq : size_chunk (chunk_of_type ty) = sz := slot_chunk ty
    have al : cfg.target.align_chunk (chunk_of_type ty) ∣ sz := eq ▸ (cfg.target.align_chunk_size _).2
    obtain ⟨n,hn⟩ := Memory.store_exists cfg (chunk_of_type ty) m sp pos (rs a)
      (fun i hi => hw i (by omega)) (Int.dvd_trans al (align_divides _ _ hsz))
    have store : Mach.store_stack cfg m (Vptr sp 0) ty (I32.repr pos) (rs a) = some n := by
      rw [store_at_zero _ _ _ _ _ (by omega) (by omega)]; exact hn
    have acc := Memory.store_access hn
    have writable : Mem.range_perm n sp (pos+sz) stop .Cur .Writable := by
      intro i hi
      rw [Mem.perm,acc]
      exact hw i (by omega)
    obtain ⟨m',steps,saved,access,keep⟩ := ih (by omega : 0 ≤ pos+sz) hu writable
    refine ⟨m',fun stack fb => Mach.Steps.cons (y := [])
      (.exec_Msetstack _ _ _ _ _ _ _ _ _ _ _ store rfl) (steps stack fb),⟨?_,saved⟩,access.trans acc,?_⟩
    · apply Memory.load_unchanged_on
        (keep (fun _ i => i < pos + sz) (fun i a _ h => by change i < pos + sz at h; omega))
      · intro i _ h
        change i < pos + size_chunk (chunk_of_type ty) at h
        change i < pos + sz
        omega
      · exact Memory.load_store_same hn
    · intro S out
      change ∀ i, p ≤ i → i < stop → ¬ S sp i at out
      exact Mem.unchanged_on_trans
        (Memory.store_unchanged_on hn fun i a z => out i (by omega) (by omega))
        (keep S fun i a z => out i (by omega) z)

theorem data_end (cfg : Config) (f : Linear.Function) :
    (Bounds.function_bounds cfg f).bound_stack_data = max 0 f.fn_stacksize := Int.max_comm _ _

theorem header_type (h : v.has_type Tptr) : Val.load_result (chunk_of_type Tptr) v = v := same_type h

/-- The target allocates its larger frame, stores the two header words and
    saves the callee-save registers it uses. -/
theorem enter (tr : transf_function cfg f = .ok tf) (mem : m₂ ⊨ minjection j m₁ ** P)
    (al : Mem.alloc m₁ 0 f.fn_stacksize = (m₁',sp)) (agr : agree_regs j ls rs)
    (acs : agree_callee_save ls ls₀) (args : Lineartyping.agree_outgoing_arguments cfg f.fn_sig ls ls₀)
    (wt : Lineartyping.wt_locset ls) (tparent : parent.has_type Tptr) (tret : ret.has_type Tptr) :
    let ls₁ := LTL.undef_regs destroyed_at_function_entry (LTL.call_regs ls)
    let rs₁ := Mach.undef_regs destroyed_at_function_entry rs
    let b := Bounds.function_bounds cfg f
    ∃ j' sp' n₁ n₂ n₃ n₄, Mem.alloc m₂ 0 tf.fn_stacksize = (n₁,sp') ∧
      Mach.store_stack cfg n₁ (.Vptr sp' 0) Tptr tf.fn_link_ofs parent = some n₂ ∧
      Mach.store_stack cfg n₂ (.Vptr sp' 0) Tptr tf.fn_retaddr_ofs ret = some n₃ ∧
      (∀ stack fb, Mach.Steps cfg ext ra ge (.State stack fb (.Vptr sp' 0) tf.fn_code rs₁ n₃) []
        (.State stack fb (.Vptr sp' 0) (transl_code (make_env b) f.fn_code) rs₁ n₄)) ∧
      agree_regs j' ls₁ rs₁ ∧ agree_locs cfg f ls₁ ls₀ ∧
      (n₄ ⊨ frame cfg b j' sp' ls₁ ls₀ parent ret ** minjection j' m₁' ** P) ∧
      inject_incr j j' ∧ inject_separated j j' m₁ m₂ ∧
      j' sp = some (sp',(make_env b).fe_stack_data) := by
  obtain ⟨_,size,rfl⟩ := transf_function_inv tr
  dsimp only
  let b := Bounds.function_bounds cfg f
  let fe := make_env b
  let ls₁ := LTL.undef_regs destroyed_at_function_entry (LTL.call_regs ls)
  let rs₁ := Mach.undef_regs destroyed_at_function_entry rs
  obtain ⟨a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈⟩ := areas b
  change fe.fe_size ≤ _ at size
  change 0 ≤ fe.fe_ofs_link at a₁
  change fe.fe_ofs_link + 4 = fe.fe_ofs_retaddr at a₂
  change fe.fe_ofs_retaddr + 4 ≤ fe.fe_ofs_local at a₃
  change fe.fe_ofs_local ≤ fe.fe_ofs_callee_save at a₄
  change fe.fe_ofs_callee_save ≤ size_callee_save_area b fe.fe_ofs_callee_save at a₅
  change size_callee_save_area b fe.fe_ofs_callee_save ≤ fe.fe_stack_data at a₆
  change fe.fe_stack_data + b.bound_stack_data ≤ fe.fe_size at a₇
  obtain ⟨_,_,al8,al4,al4',_⟩ := frame_env_aligned b
  cases al' : Mem.alloc m₂ 0 fe.fe_size with
  | mk n₁ sp' =>
  obtain ⟨j',s,up,sep,new,_⟩ := alloc_parallel_rule mem al al' al8 rfl
    (congrArg (fe.fe_stack_data + ·) (data_end cfg f)) ⟨by omega,size⟩
    (show 0 ≤ fe.fe_stack_data by omega) a₇
  have rest : (minjection j' m₁' ** P).m_pred n₁ := s.2.1.2.1
  have out : ∀ i, around b sp' sp' i → ¬ (minjection j' m₁' ** P).m_footprint sp' i := by
    rintro i ⟨_,h|h⟩ g
    · exact s.2.2 sp' i ⟨rfl,h⟩ (.inr g)
    · exact s.2.1.2.2 sp' i ⟨rfl,h⟩ g
  have low : Mem.range_perm n₁ sp' 0 fe.fe_stack_data .Cur .Freeable :=
    fun i h => s.1.2.2 i _ _ h.1 h.2
  have high : Mem.range_perm n₁ sp' (fe.fe_stack_data + b.bound_stack_data) fe.fe_size .Cur .Freeable :=
    fun i h => s.2.1.1.2.2 i _ _ h.1 h.2
  have write {n : Mem} (e : n.mem_access = n₁.mem_access) {lo hi : Int} (h : 0 ≤ lo)
      (t : hi ≤ fe.fe_stack_data) : Mem.range_perm n sp' lo hi .Cur .Writable := by
    intro i hi
    rw [Mem.perm,e]
    exact Mem.perm_implies _ _ _ _ _ _ (low i (by omega)) (.perm_F_any _)
  obtain ⟨n₂,s₂⟩ := Memory.store_exists cfg (chunk_of_type Tptr) n₁ sp' fe.fe_ofs_link parent
    (write rfl a₁ (by change _ + 4 ≤ _; omega)) al4
  have e₂ := Memory.store_access s₂
  obtain ⟨n₃,s₃⟩ := Memory.store_exists cfg (chunk_of_type Tptr) n₂ sp' fe.fe_ofs_retaddr ret
    (write e₂ (by omega) (by change _ + 4 ≤ _; omega)) al4'
  have e₃ := (Memory.store_access s₃).trans e₂
  obtain ⟨n₄,steps,saved,e₄,keep⟩ := save_area (cfg := cfg) (rs := rs₁) ext ra ge
    (p := fe.fe_ofs_callee_save) (regs := b.used_callee_save) (m := n₃) (sp := sp')
    (by omega) (by unfold size_callee_save_area at a₆; omega) (write e₃ (by omega) a₆)
    (transl_code fe f.fn_code)
  have e₄ := e₄.trans e₃
  change ∀ S : Block → Int → Prop, (∀ i, fe.fe_ofs_callee_save ≤ i →
    i < size_callee_save_area b fe.fe_ofs_callee_save → ¬ S sp' i) → _ at keep
  have regs₁ : agree_regs j' ls₁ rs₁ :=
    agree_regs.undef (ls := LTL.call_regs ls) (fun r => (agr r).incr up) _
  have callee : ∀ r, is_callee_save r = true → ls₁ (.R r) = ls (.R r) := by
    intro r hr
    exact undef_other _ _ (by rintro h; simp only [destroyed_at_function_entry,List.mem_singleton] at h
                              subst h; exact absurd hr (by decide))
  refine ⟨j',sp',n₁,n₂,n₃,n₄,rfl,?_,?_,steps,regs₁,⟨?_,?_⟩,⟨⟨size,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩,up,sep,new⟩
  · rw [store_at_zero _ _ _ _ _ a₁ (by omega)]; exact s₂
  · rw [store_at_zero _ _ _ _ _ (show 0 ≤ fe.fe_ofs_retaddr by omega)
      (show fe.fe_ofs_retaddr ≤ _ by omega)]
    exact s₃
  · intro r n
    have hr : is_callee_save r = true := by
      cases e : is_callee_save r with
      | true => rfl
      | false => exact absurd (within_caller _ e) n
    exact (callee r hr).trans (acs (.R r) hr)
  · intro ofs ty h
    refine (undef_slot _ _ _ _ _).trans ?_
    exact args ty ofs (incoming_slot_in_parameters cfg _ _ _ h)
  · intro i h; rw [Mem.perm,e₄]; exact low i h
  · intro i h; rw [Mem.perm,e₄]; exact high i h
  · intro sl ofs ty ok
    have := ok.below
    obtain ⟨v,ld⟩ := Memory.load_exists cfg (chunk_of_type ty) (m := n₄) (b := sp')
      (fun i h => Mem.perm_implies _ _ _ _ _ _ (write e₄ ok.interval.1 this i h) .perm_W_R) ok.alignment
    refine ⟨v,ld,?_⟩
    rw [undef_slot]
    have := ok.writable
    cases sl <;> first | contradiction | exact .undef _
  · apply Memory.load_unchanged_on
      (keep (fun _ i => i < fe.fe_ofs_callee_save) (fun i a _ h => by change i < _ at h; omega))
    · intro i _ h; change i < fe.fe_ofs_link + 4 at h; change i < fe.fe_ofs_callee_save; omega
    · refine (Memory.load_store_other s₃ _ _ _ (.inr ?_)).trans ((Memory.load_store_same s₂).trans ?_)
      · intro x hx hy
        change _ ∧ x < fe.fe_ofs_link + 4 at hx
        change fe.fe_ofs_retaddr ≤ x ∧ _ at hy
        omega
      · exact congrArg some (header_type tparent)
  · apply Memory.load_unchanged_on
      (keep (fun _ i => i < fe.fe_ofs_callee_save) (fun i a _ h => by change i < _ at h; omega))
    · intro i _ h; change i < fe.fe_ofs_retaddr + 4 at h; change i < fe.fe_ofs_callee_save; omega
    · exact (Memory.load_store_same s₃).trans (congrArg some (header_type tret))
  · refine ⟨_,saved,fun r hr => ?_⟩
    have hc := b.used_callee_save_prop r hr
    have e : ls₀ (.R r) = ls₁ (.R r) := ((acs (.R r) hc).symm.trans (callee r hc).symm)
    rw [e]
    have := (regs₁ r).load_result (chunk_of_type (mreg_type r))
    rwa [same_type (by rw [callee r hc]; exact wt (.R r))] at this
  · have o : ∀ i, 0 ≤ i → i < fe.fe_stack_data → ¬ (minjection j' m₁' ** P).m_footprint sp' i :=
      fun i a z => out i ⟨rfl,.inl ⟨a,z⟩⟩
    apply (minjection j' m₁' ** P).m_invar _ _ rest
    refine Mem.unchanged_on_trans (Memory.store_unchanged_on s₂ fun i a z => ?_)
      (Mem.unchanged_on_trans (Memory.store_unchanged_on s₃ fun i a z => ?_)
        (keep _ fun i a z => o i (by omega) (by omega)))
    · change i < fe.fe_ofs_link + 4 at z; exact o i (by omega) (by omega)
    · change i < fe.fe_ofs_retaddr + 4 at z; exact o i (by omega) (by omega)
  · rintro b' i ⟨rfl,h⟩ g
    exact out i ⟨rfl,h⟩ g

/-! ## Function exit -/

theorem frame_ranges (h : m ⊨ frame cfg b j sp ls ls₀ parent ret ** P) :
    m ⊨ range sp 0 (make_env b).fe_stack_data **
      range sp ((make_env b).fe_stack_data + b.bound_stack_data) (make_env b).fe_size ** P := by
  have ar := areas b
  dsimp only at ar
  have big := h.1.size
  have lim : I32.max_unsigned ≤ I64.modulus := by decide
  have p : ∀ i k q, Mem.perm m sp i .Cur .Freeable → Mem.perm m sp i k q := fun i k q h =>
    Mem.perm_implies _ _ _ _ _ _ (Mem.perm_cur _ _ _ k _ h) (.perm_F_any _)
  refine ⟨⟨Int.le_refl _,by omega,fun i k q a z => p i k q (h.1.low i ⟨a,z⟩)⟩,
    ⟨⟨by omega,by omega,fun i k q a z => p i k q (h.1.high i ⟨a,z⟩)⟩,h.2.1,?_⟩,?_⟩
  · intro b' i x y
    exact h.2.2 b' i ⟨x.1,.inr x.2⟩ y
  · rintro b' i x (y|y)
    · have := x.2; have := y.2; omega
    · exact h.2.2 b' i ⟨x.1,.inl x.2⟩ y

/-- The registers after the restore sequence. -/
theorem leave (tr : transf_function cfg f = .ok tf)
    (mem : m₂ ⊨ frame cfg (Bounds.function_bounds cfg f) j sp' ls ls₀ parent ret ** minjection j m₁ ** P)
    (agr : agree_regs j ls rs) (agl : agree_locs cfg f ls ls₀)
    (map : j sp = some (sp',(make_env (Bounds.function_bounds cfg f)).fe_stack_data))
    (fr : Mem.free m₁ sp 0 f.fn_stacksize = some m₁') :
    ∃ rs₁ m₂', Mach.load_stack cfg m₂ (.Vptr sp' 0) Tptr tf.fn_link_ofs = some parent ∧
      Mach.load_stack cfg m₂ (.Vptr sp' 0) Tptr tf.fn_retaddr_ofs = some ret ∧
      Mem.free m₂ sp' 0 tf.fn_stacksize = some m₂' ∧
      (∀ stack fb k, Mach.Steps cfg ext ra ge (.State stack fb (.Vptr sp' 0)
        (restore_callee_save (make_env (Bounds.function_bounds cfg f)) k) rs m₂) []
        (.State stack fb (.Vptr sp' 0) k rs₁ m₂)) ∧
      agree_regs j (LTL.return_regs ls₀ ls) rs₁ ∧ (m₂' ⊨ minjection j m₁' ** P) := by
  obtain ⟨_,size,rfl⟩ := transf_function_inv tr
  let b := Bounds.function_bounds cfg f
  have ar := areas b
  dsimp only at ar size
  change (make_env b).fe_size ≤ _ at size
  obtain ⟨m₂',free',after⟩ := free_parallel_rule (frame_ranges mem) fr map rfl
    (congrArg ((make_env b).fe_stack_data + ·) (data_end cfg f))
  obtain ⟨old,saved,oi⟩ := mem.1.saves
  let rs₁ : Mach.regset := fun a => if a ∈ b.used_callee_save then old a else rs a
  refine ⟨rs₁,m₂',mem.1.get_link,mem.1.get_ret,free',?_,?_,after⟩
  · intro stack fb k
    obtain ⟨rs',steps,e⟩ := restore_correct ext ra ge stack fb k
      (show 0 ≤ (make_env b).fe_ofs_callee_save by omega)
      (show size_callee_save_area b (make_env b).fe_ofs_callee_save ≤ _ by omega) saved rs
    have : rs' = rs₁ := funext e
    exact this ▸ steps
  · intro r
    simp only [LTL.return_regs,rs₁]
    by_cases u : r ∈ b.used_callee_save
    · rw [if_pos (b.used_callee_save_prop r u),if_pos u]; exact oi r u
    · rw [if_neg u]
      split
      · next s => rw [← agl.unused r (fun w => u (w s))]; exact agr r
      · exact agr r

end LCC.ARM.Stacking
