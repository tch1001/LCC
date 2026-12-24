/- ARM stack packing: label preservation, numerical frame bounds and
   execution of the callee-save sequences in the real Mach semantics. -/
import LCC.ARM.Stacking
import LCC.ARM.CoreSimulation

namespace LCC.ARM.Stacking

private theorem find_save (lbl : Pos) (regs : List Mreg) (ofs : Int) (k : Mach.Code) :
    Mach.find_label lbl (save_callee_save_rec regs ofs k) = Mach.find_label lbl k := by
  induction regs generalizing ofs with
  | nil => rfl
  | cons r regs ih => exact ih _

private theorem find_restore (lbl : Pos) (regs : List Mreg) (ofs : Int) (k : Mach.Code) :
    Mach.find_label lbl (restore_callee_save_rec regs ofs k) = Mach.find_label lbl k := by
  induction regs generalizing ofs with
  | nil => rfl
  | cons r regs ih => exact ih _

theorem find_label_code (lbl : Pos) (fe : FrameEnv) (c : Linear.Code) :
    Mach.find_label lbl (transl_code fe c) = (Linear.find_label lbl c).map (transl_code fe) := by
  induction c with
  | nil => rfl
  | cons i c ih =>
    change Mach.find_label lbl (transl_instr fe i (transl_code fe c)) = _
    cases i
    case Lgetstack sl _ _ _ | Lsetstack _ sl _ _ => cases sl <;> exact ih
    case Llabel l =>
      simp only [Linear.find_label,Linear.is_label,transl_instr,Mach.find_label,Mach.is_label]
      split <;> first | exact ih | rfl
    case Ltailcall | Lreturn =>
      rw [transl_instr,restore_callee_save,find_restore]
      exact ih
    all_goals exact ih

theorem find_label_body (lbl : Pos) (fe : FrameEnv) (f : Linear.Function) :
    Mach.find_label lbl (transl_body f fe) =
      (Linear.find_label lbl f.fn_code).map (transl_code fe) := by
  rw [transl_body,save_callee_save,find_save,find_label_code]

theorem header_offsets {cfg : Config} {f : Linear.Function} {tf : Mach.Function}
    (h : transf_function cfg f = .ok tf) :
    4 ∣ I32.unsigned tf.fn_link_ofs ∧ 4 ∣ I32.unsigned tf.fn_retaddr_ofs ∧
    I32.unsigned tf.fn_link_ofs + 4 = I32.unsigned tf.fn_retaddr_ofs ∧
    I32.unsigned tf.fn_retaddr_ofs + 4 ≤ tf.fn_stacksize ∧ 8 ∣ tf.fn_stacksize ∧
    tf.fn_stacksize ≤ I32.max_unsigned := by
  obtain ⟨_,hs,rfl⟩ := transf_function_inv h
  let b := Bounds.function_bounds cfg f
  obtain ⟨l,_,a,q,r,s,t,u⟩ := frame_env_bounds b
  obtain ⟨_,_,_,al,ar,asz⟩ := frame_env_aligned b
  have := b.bound_local_pos
  have := b.bound_stack_data_pos
  change (make_env b).fe_size ≤ _ at hs
  dsimp only
  rw [I32.unsigned_repr _ l (by omega), I32.unsigned_repr (make_env b).fe_ofs_retaddr (by omega) (by omega)]
  exact ⟨al,ar,a,Int.le_trans q (by omega : (make_env b).fe_ofs_local ≤ (make_env b).fe_size),asz,hs⟩

open Mach

variable [Mach.Host] {cfg : Config} {b : Block} {r : regset} {m : Mem} {p : Int}
  {regs : List Mreg} (ext : ExternalCall) (ra : Mach.Function → Mach.Code → Ptrofs → Prop)
  (ge : Mach.genv) (stack : List Stackframe) (fb : Block) (k : Mach.Code)

def Saved (cfg : Config) (m : Mem) (b : Block) (rs : regset) : List Mreg → Int → Prop
  | [], _ => True
  | reg :: rest, p =>
    let sz := typesize (mreg_type reg)
    let a := align p sz
    Memory.load cfg (chunk_of_type (mreg_type reg)) m b a = some (rs reg) ∧
    Saved cfg m b rs rest (a+sz)

private theorem slot_size (t : Typ) : size_chunk (chunk_of_type t) = typesize t := by
  cases t <;> rfl

private theorem slot_align (cfg : Config) (t : Typ) :
    cfg.target.align_chunk (chunk_of_type t) ∣ typesize t := by
  rw [← slot_size]
  exact (cfg.target.align_chunk_size _).2

private theorem slot_load (v : Val) (t : Typ) (h : Val.has_type v t) :
    Val.load_result (chunk_of_type t) v = v := by
  cases v <;> cases t <;> first | rfl | contradiction

private theorem addr {p : Int} (b : Block) :
    Val.offset_ptr (Vptr b 0) (I32.repr p) = Vptr b (I32.repr p) := by
  exact congrArg (Vptr b) (I32.add_zero_l _)

/-- The writable area is exactly the interval used by this list, including
    any alignment padding. All disjoint loads retain their old result. -/
theorem save_correct (hp : 0 ≤ p) (hu : size_callee_save_area_rec regs p ≤ I32.max_unsigned)
    (hw : Mem.range_perm m b p (size_callee_save_area_rec regs p) .Cur .Writable)
    (ht : ∀ a ∈ regs, Val.has_type (r a) (mreg_type a)) :
    ∃ m', Mach.Steps cfg ext ra ge
        (.State stack fb (Vptr b 0) (save_callee_save_rec regs p k) r m) []
        (.State stack fb (Vptr b 0) k r m') ∧
      Saved cfg m' b r regs p ∧ m'.mem_access = m.mem_access ∧
      ∀ c b' q, b' ≠ b ∨ q + size_chunk c ≤ p ∨ size_callee_save_area_rec regs p ≤ q →
        Memory.load cfg c m' b' q = Memory.load cfg c m b' q := by
  induction regs generalizing m p with
  | nil => exact ⟨m,.refl _,trivial,rfl,fun _ _ _ _ => rfl⟩
  | cons a regs ih =>
    let ty := mreg_type a
    let sz := typesize ty
    let pos := align p sz
    let stop := size_callee_save_area_rec regs (pos+sz)
    change stop ≤ _ at hu
    change Mem.range_perm m b p stop _ _ at hw
    have hsz : 0 < sz := typesize_pos ty
    have hpos : p ≤ pos := align_le p sz hsz
    have hend : pos + sz ≤ stop := size_callee_save_area_rec_incr regs _
    have eq : size_chunk (chunk_of_type ty) = sz := slot_size ty
    obtain ⟨n,hn⟩ := Memory.store_exists cfg (chunk_of_type ty) m b pos (r a)
      (fun i hi => hw i (by omega)) (Int.dvd_trans (slot_align cfg ty) (align_divides _ _ hsz))
    have store : store_stack cfg m (Vptr b 0) ty (I32.repr pos) (r a) = some n := by
      rw [store_stack,addr,Memory.storev,I32.unsigned_repr _ (by omega) (by omega)]
      exact hn
    have acc := Memory.store_access hn
    have writable : Mem.range_perm n b (pos+sz) stop .Cur .Writable := by
      intro i hi
      rw [Mem.perm,acc]
      exact hw i (by omega)
    obtain ⟨m',steps,saved,access,keep⟩ := ih (by omega : 0 ≤ pos+sz) hu writable
      (fun x hx => ht x (List.mem_cons_of_mem a hx))
    refine ⟨m',Mach.Steps.cons (y := []) (.exec_Msetstack _ _ _ _ _ _ _ _ _ _ _ store rfl) steps,
      ⟨?_,saved⟩,access.trans acc,?_⟩
    · rw [keep _ _ _ (.inr (.inl (Int.le_of_eq (congrArg (Int.add pos) eq)))),
        Memory.load_store_same hn,slot_load _ _ (ht a (by simp))]
    · intro c b' q h
      change b' ≠ b ∨ q + size_chunk c ≤ p ∨ stop ≤ q at h
      rw [keep c b' q (by rcases h with h|h|h; exact .inl h; exact .inr (.inl (by omega)); exact .inr (.inr h))]
      apply Memory.load_store_other hn
      rcases h with h|h
      · exact .inl h
      · right
        intro x hx hx'
        simp only [Intv.In] at hx hx'
        omega

/-- The return path reads all saved values even after unrelated changes
    to the register set or memory. Only the designated words must still
    contain the saved values. -/
theorem restore_correct (hp : 0 ≤ p) (hu : size_callee_save_area_rec regs p ≤ I32.max_unsigned)
    (hs : Saved cfg m b r regs p) (now : regset) :
    ∃ rs, Mach.Steps cfg ext ra ge
        (.State stack fb (Vptr b 0) (restore_callee_save_rec regs p k) now m) []
        (.State stack fb (Vptr b 0) k rs m) ∧
      ∀ a, rs a = if a ∈ regs then r a else now a := by
  induction regs generalizing now p with
  | nil => exact ⟨now,.refl _,by simp⟩
  | cons a regs ih =>
    let ty := mreg_type a
    let sz := typesize ty
    let pos := align p sz
    have hsz : 0 < sz := typesize_pos ty
    have hpos : p ≤ pos := align_le p sz hsz
    have hend := size_callee_save_area_rec_incr regs (pos+sz)
    change size_callee_save_area_rec regs (pos+sz) ≤ _ at hu
    have load : load_stack cfg m (Vptr b 0) ty (I32.repr pos) = some (r a) := by
      rw [load_stack,addr,Memory.loadv,I32.unsigned_repr _ (by omega) (by omega)]
      exact hs.1
    obtain ⟨rs,steps,e⟩ := ih (by omega : 0 ≤ pos+sz) hu hs.2 (Regmap.set a (r a) now)
    refine ⟨rs,Mach.Steps.cons (y := []) (.exec_Mgetstack _ _ _ _ _ _ _ _ _ _ load) steps,?_⟩
    intro x
    rw [e]
    by_cases h : x = a
    · subst x; simp [Regmap.set]
    · simp [Regmap.set,h]

theorem callee_save_roundtrip {f : Linear.Function} {tf : Mach.Function}
    (h : transf_function cfg f = .ok tf)
    (hw : Mem.range_perm m b 0 tf.fn_stacksize .Cur .Writable)
    (ht : ∀ a, Val.has_type (r a) (mreg_type a)) :
    let fe := make_env (Bounds.function_bounds cfg f)
    ∃ m', Mach.Steps cfg ext ra ge
        (.State stack fb (Vptr b 0) (save_callee_save fe k) r m) []
        (.State stack fb (Vptr b 0) k r m') ∧
      ∀ now k', ∃ rs, Mach.Steps cfg ext ra ge
        (.State stack fb (Vptr b 0) (restore_callee_save fe k') now m') []
        (.State stack fb (Vptr b 0) k' rs m') ∧
      ∀ a, rs a = if a ∈ fe.fe_used_callee_save then r a else now a := by
  obtain ⟨_,limit,rfl⟩ := transf_function_inv h
  let bounds := Bounds.function_bounds cfg f
  let fe := make_env bounds
  obtain ⟨h₁,_,h₂,h₃,h₄,h₅,h₆,h₇⟩ := frame_env_bounds bounds
  have := bounds.bound_local_pos
  have := bounds.bound_stack_data_pos
  change (make_env bounds).fe_size ≤ _ at limit
  have start : 0 ≤ (make_env bounds).fe_ofs_callee_save := by omega
  have stop : size_callee_save_area bounds fe.fe_ofs_callee_save ≤ I32.max_unsigned := by
    unfold fe
    omega
  have wr : Mem.range_perm m b fe.fe_ofs_callee_save (size_callee_save_area bounds
      fe.fe_ofs_callee_save) .Cur .Writable := by
    intro q hq
    apply hw
    change 0 ≤ q ∧ q < fe.fe_size
    unfold fe at hq ⊢
    omega
  obtain ⟨m',steps,saved,_,_⟩ := save_correct (cfg := cfg) (regs := bounds.used_callee_save)
    ext ra ge stack fb k start stop wr (fun a _ => ht a)
  exact ⟨m',steps,fun now k' => restore_correct ext ra ge stack fb k' start stop saved now⟩

/-- Removing signedness in byte and halfword stores is exact, including
    all failure paths for invalid addresses and permissions. -/
theorem simplify_store_correct (cfg : Config) (c : MemoryChunk) (m : Mem) (addr v : Val) :
    Memory.storev cfg (simplify_store c) m addr v = Memory.storev cfg c m addr v := by
  cases c <;> first | rfl | (cases addr <;> cases v <;> rfl)

private theorem decode_bool (cfg : Config) (xs : List Memval) :
    Asmgen.Lessdef (Val.fromTarget cfg (cfg.target.decode_val .Mbool xs))
      (Val.fromTarget cfg (cfg.target.decode_val .Mint8unsigned xs)) := by
  unfold Target.decode_val
  cases proj_bytes xs with
  | none => exact .inl rfl
  | some bs =>
    dsimp only
    unfold LCC.Val.norm_bool
    split
    · exact .inr rfl
    · exact .inl rfl

/-- Boolean loads may become more defined on invalid boolean bytes. -/
theorem simplify_load_correct {c : MemoryChunk} {addr v : Val}
    (h : Memory.loadv cfg c m addr = some v) :
    ∃ tv, Memory.loadv cfg (simplify_load c) m addr = some tv ∧ Asmgen.Lessdef v tv := by
  cases c <;> try exact ⟨v,h,.inr rfl⟩
  cases addr <;> try contradiction
  case Vptr b ofs =>
    change Memory.load cfg .Mbool _ _ _ = _ at h
    unfold Memory.load at h
    split at h
    next ha =>
      obtain ⟨xs,hx,he⟩ := Option.map_eq_some_iff.mp h
      subst v
      refine ⟨_,?_,decode_bool cfg xs⟩
      change Memory.load cfg .Mint8unsigned m b (I32.unsigned ofs) = _
      rw [Memory.load,if_pos (show cfg.target.align_chunk .Mint8unsigned ∣ _ from ha)]
      change Mem.loadbytes m b (I32.unsigned ofs) (size_chunk .Mint8unsigned) = _ at hx
      rw [hx]
      rfl
    next => contradiction

end LCC.ARM.Stacking
