/- Execution of ARM condition generation, including the immediate, CMN
   and materialized-constant cases and ordered/unordered FP predicates. -/
import LCC.ARM.CompareProof
import LCC.ARM.BranchProof

namespace LCC.ARM.Asmgen

open Asm Asm.Preg Asm.Ireg Asm.ShiftOp Asm.Instruction

variable {cfg : Config} {syms : Symbols} {vp : ValidPtr} {ms : Mach.regset} {sp : Val}
  {rs mid out : Regset} {k tc c : Code} {test : Testcond} {b : Bool} {i : Asm.Instruction}

theorem Straight.trans (h : Straight cfg syms vp c rs tc mid)
    (g : Straight cfg syms vp tc mid k out) : Straight cfg syms vp c rs k out := by
  induction h with
  | one step pc => exact .cons step pc g
  | cons step pc _ ih => exact .cons step pc (ih g)

theorem next_testcond (test : Testcond) (rs : Regset) :
    eval_testcond test (nextinstr rs) = eval_testcond test rs := by cases test <;> rfl

theorem Lessdef.shift {x y : Val} (s : Shift) (h : Lessdef x y) :
    Lessdef (eval_shift s x) (eval_shift s y) := by
  obtain rfl|rfl := h
  · left; cases s <;> rfl
  · exact .inr rfl

def CondRun (cfg : Config) (syms : Symbols) (vp : ValidPtr) (rs : Regset)
    (test : Testcond) (b : Bool) (k tc : Code) : Prop :=
  ∃ out, Straight cfg syms vp tc rs k out ∧ eval_testcond test out = some b ∧
    ∀ t, t ≠ IR RA → if_preg t = true → out t = rs t

theorem CondRun.integer {x y : Val}
    (e : exec_data cfg syms vp i rs = some (nextinstr (compare_int rs x y vp)))
    (ev : eval_testcond test (compare_int rs x y vp) = some b) :
    CondRun cfg syms vp rs test b k (i :: k) := by
  refine ⟨_, .one e rfl, (next_testcond ..).trans ev, ?_⟩
  intro t _ ht
  cases t <;> first | contradiction | rfl

/-- The flags of `cmn` with a negated operand are those of a comparison. -/
theorem addFlags_neg (rs : Regset) (x : Val) {n : Int32} (h0 : n ≠ 0) (hm : n ≠ 0x80000000) :
    addFlags rs x (Vint (I32.neg n)) = compare_int rs x (Vint n) vp := by
  have n0 : n.toNat ≠ 0 := fun e => h0 (BitVec.eq_of_toNat_eq e)
  have undefined : undef_flags rs = set_flags rs Vundef Vundef Vundef Vundef := by
    funext p; cases p <;> first | rfl | (rename_i b; cases b <;> rfl)
  cases x with
  | Vint a =>
    have e : I32.add a (I32.neg n) = I32.sub a n := (BitVec.sub_eq_add_neg a n).symm
    have z : I32.eq (I32.sub a n) I32.zero = I32.eq a n := by
      apply Bool.eq_iff_iff.mpr
      simp only [I32.eq,I32.sub,beq_iff_eq]
      constructor
      · intro h
        exact BitVec.sub_eq_iff_eq_add.mp h |>.trans (BitVec.zero_add n)
      · rintro rfl; exact BitVec.sub_self a
    have c : I32.add_carry a (I32.neg n) I32.zero = if I32.ltu a n then 0 else 1 := by
      have l : (I32.neg n).toNat = 2^32 - n.toNat := by
        change (-n).toNat = _
        rw [BitVec.toNat_neg]; have := n.isLt; omega
      unfold I32.add_carry I32.ltu
      have : I32.unsigned a + I32.unsigned (I32.neg n) + I32.unsigned I32.zero < I32.modulus ↔ a.toNat < n.toNat := by
        simp only [I32.unsigned,I32.modulus,l,show I32.zero.toNat = 0 from rfl]
        have := n.isLt; omega
      by_cases h : a.toNat < n.toNat
      · rw [if_pos (this.mpr h),if_pos (by simpa [BitVec.ult] using h)]; rfl
      · rw [if_neg (mt this.mp h),if_neg (by simpa [BitVec.ult] using h)]; rfl
    have o : I32.add_overflow a (I32.neg n) I32.zero = I32.sub_overflow a n I32.zero := by
      have l : I32.signed (I32.neg n) = - I32.signed n := by
        change (-n).toInt = - n.toInt
        rw [BitVec.toInt_neg_of_ne_intMin hm]
      unfold I32.add_overflow I32.sub_overflow
      rw [l,Int.sub_eq_add_neg (a := I32.signed a),show I32.signed I32.zero = 0 from rfl,Int.sub_zero,Int.add_zero]
    simp only [addFlags,compare_int,Val.sub,Val.negative,Val.sub_overflow,Val.cmpu,Val.cmpu_bool,I32.cmpu,e,z,c,o]
    cases I32.ltu a n <;> cases I32.eq a n <;> rfl
  | _ =>
    have k : I32.eq n I32.zero = false := beq_false_of_ne h0
    exact undefined.trans (by
      simp [compare_int,Val.sub,Val.negative,Val.sub_overflow,Val.cmpu,Val.cmpu_bool,Val.of_optbool,k])

theorem CondRun.immediate {r : Ireg} {n : Int32}
    (nr : IR r ≠ IR RA)
    (ev : ∀ s, eval_testcond test (compare_int s (rs (IR r)) (Vint n) vp) = some b) :
    CondRun cfg syms vp rs test b k
      (if is_immed_arith cfg n then Pcmp r (SOimm n) :: k
       else if is_immed_arith cfg (I32.neg n) then Pcmn r (SOimm (I32.neg n)) :: k
       else loadimm cfg IR14 n (Pcmp r (SOreg IR14) :: k)) := by
  split
  · exact .integer rfl (ev rs)
  split
  next h _ =>
    apply CondRun.integer _ (ev rs)
    change some (nextinstr (addFlags rs (rs (IR r)) (Vint (I32.neg n)))) = _
    rw [addFlags_neg]
    · rintro rfl; apply h; unfold is_immed_arith; split <;> decide
    · rintro rfl; apply h; unfold is_immed_arith; split <;> decide
  obtain ⟨mid, steps, res, keep⟩ := loadimm_correct cfg syms vp rs (Pcmp r (SOreg IR14) :: k) IR14 n
  have cmp : exec_data cfg syms vp (Pcmp r (SOreg IR14)) mid =
      some (nextinstr (compare_int mid (rs (IR r)) (Vint n) vp)) := by
    change some (nextinstr (compare_int mid (mid (IR r)) (mid (IR IR14)) vp)) = _
    rw [keep _ nr rfl,res]
  refine ⟨_, steps.trans (.one cmp rfl), (next_testcond ..).trans (ev mid), ?_⟩
  intro t ne ht
  have := keep t ne ht
  cases t <;> first | contradiction | exact this

theorem CondRun.fp {ord : Option Ordering}
    (e : exec_data cfg syms vp i rs = some (nextinstr (compare_order rs ord)))
    (ev : eval_testcond test (compare_order rs ord) = some b) :
    CondRun cfg syms vp rs test b k (i :: k) := by
  refine ⟨_, .one e rfl, (next_testcond ..).trans ev, ?_⟩
  intro t _ ht
  cases t <;> first | contradiction | rfl

theorem agree_freg {a : Mreg} {d : Freg} (ag : Agree ms sp rs)
    (hd : freg_of a = .ok d) (defd : ms a ≠ Vundef) : rs (FR d) = ms a :=
  ((ag.floating hd).resolve_left defd).symm

set_option maxHeartbeats 1200000 in
theorem transl_cond_correct {cond : Condition} {args : List Mreg}
    (ag : Agree ms sp rs)
    (tr : transl_cond cfg cond args k = .ok tc)
    (ev : eval_condition cond (Mach.reglist ms args) vp = some b) :
    CondRun cfg syms vp rs (cond_for_cond cond) b k tc := by
  unfold transl_cond at tr
  split at tr <;> try contradiction
  next cmp a d =>
    obtain ⟨x,hx,h⟩ := Res.bind_inversion tr
    obtain ⟨y,hy,e⟩ := Res.bind_inversion h
    cases e
    exact .integer rfl (compare_signed_correct rs vp cmp (ag.integer hx) (ag.integer hy) ev)
  next cmp a d =>
    obtain ⟨x,hx,h⟩ := Res.bind_inversion tr
    obtain ⟨y,hy,e⟩ := Res.bind_inversion h
    cases e
    exact .integer rfl (compare_unsigned_correct rs vp cmp (ag.integer hx) (ag.integer hy) ev)
  next cmp shift a d =>
    obtain ⟨x,hx,h⟩ := Res.bind_inversion tr
    obtain ⟨y,hy,e⟩ := Res.bind_inversion h
    cases e
    refine .integer ?_ (compare_signed_correct rs vp cmp (ag.integer hx)
      (Lessdef.shift shift (ag.integer hy)) ev)
    simp only [exec_data, transl_shift_correct]
  next cmp shift a d =>
    obtain ⟨x,hx,h⟩ := Res.bind_inversion tr
    obtain ⟨y,hy,e⟩ := Res.bind_inversion h
    cases e
    refine .integer ?_ (compare_unsigned_correct rs vp cmp (ag.integer hx)
      (Lessdef.shift shift (ag.integer hy)) ev)
    simp only [exec_data, transl_shift_correct]
  next cmp n a =>
    obtain ⟨x,hx,e⟩ := Res.bind_inversion tr
    cases e
    apply CondRun.immediate (by rw [← ireg_of_ok hx]; exact (preg_of_data a).2.2.1)
    exact fun s => compare_signed_correct s vp cmp (ag.integer hx) (.inr rfl) ev
  next cmp n a =>
    obtain ⟨x,hx,e⟩ := Res.bind_inversion tr
    cases e
    apply CondRun.immediate (by rw [← ireg_of_ok hx]; exact (preg_of_data a).2.2.1)
    exact fun s => compare_unsigned_correct s vp cmp (ag.integer hx) (.inr rfl) ev
  all_goals
    simp only [eval_condition, Mach.reglist, List.map_cons, List.map_nil] at ev
    obtain ⟨x,hx,h⟩ := Res.bind_inversion tr
  case h_7 cmp a d | h_8 cmp a d | h_11 cmp a d | h_12 cmp a d =>
    obtain ⟨y,hy,e⟩ := Res.bind_inversion h
    cases e
    have ha : ms a ≠ Vundef := by intro eq; rw [eq] at ev; contradiction
    have hd : ms d ≠ Vundef := by intro eq; rw [eq] at ev; cases hm : ms a <;> rw [hm] at ev <;> contradiction
    have ax := agree_freg ag hx ha
    have dy := agree_freg ag hy hd
    cases aa : ms a <;> cases dd : ms d <;> rw [aa,dd] at ev <;> try contradiction
    cases ev
    apply CondRun.fp
    · simp only [exec_data, ax, dy, aa, dd, compare_float, compare_float32]; rfl
    · first | exact (float_cmp_correct rs cmp _).1 | exact (float_cmp_correct rs cmp _).2
  case h_9 cmp a | h_10 cmp a | h_13 cmp a | h_14 cmp a =>
    cases h
    have ha : ms a ≠ Vundef := by intro eq; rw [eq] at ev; contradiction
    have ax := agree_freg ag hx ha
    cases aa : ms a <;> rw [aa] at ev <;> try contradiction
    cases ev
    apply CondRun.fp
    · simp only [exec_data,ax,aa,compare_float,compare_float32]; rfl
    · first | exact (float_cmp_correct rs cmp _).1 | exact (float_cmp_correct rs cmp _).2

variable {ge : Mach.genv} {te : Genv Asm.Fundef} {s : List Mach.Stackframe}
  {fb : Block} {f : Mach.Function} {tf : Asm.Function} {cont target : Mach.Code}
  {l : Pos} {cond : Condition} {args : List Mreg} {m : Mem}

theorem CondRun.steps (ext : ExternalCall) (ag : Agree ms sp rs)
    (run : CondRun cfg te.symbols (Mem.valid_pointer m) rs test b k tc)
    (pc : AtCode te fb tf rs tc) :
    ∃ out, Quiet cfg te ext ⟨rs,m⟩ ⟨out,m⟩ ∧ AtCode te fb tf out k ∧
      Agree ms sp out ∧ eval_testcond test out = some b := by
  obtain ⟨out,run,flags,keep⟩ := run
  obtain ⟨steps,pc'⟩ := run.steps pc ext
  refine ⟨out,steps.quiet,pc',⟨(keep _ (by decide) rfl).trans ag.stack, ?_⟩,flags⟩
  intro r
  rw [keep _ (preg_of_data r).2.2.1 (by cases r <;> rfl)]
  exact ag.data r

theorem exec_Mcond_true (ext : ExternalCall)
    (hm : Match cfg ge te (.State s fb sp (.Mcond cond args l :: cont) ms m) ⟨rs,m⟩)
    (ev : eval_condition cond (Mach.reglist ms args) (Mem.valid_pointer m) = some true)
    (find : ge.find_funct_ptr fb = some (.Internal f))
    (lookup : Mach.find_label l f.fn_code = some target) :
    ∃ out, QuietProgress cfg te ext ⟨rs,m⟩ ⟨out,m⟩ ∧
      Match cfg ge te (.State s fb sp target ms m) ⟨out,m⟩ := by
  cases hm with
  | @state _ _ _ _ _ _ _ _ tf _ ep stack hf tr body pc ag _ =>
    rw [find] at hf
    cases hf
    rw [transl_code] at body
    obtain ⟨k,_,gen⟩ := Res.bind_inversion body
    simp only [transl_instr] at gen
    obtain ⟨mid,steps,pc',ag',flags⟩ := CondRun.steps ext ag (transl_cond_correct ag gen ev) pc
    obtain ⟨out,jump,mt⟩ := goto_label_correct stack find tr pc' ag' lookup m
    have step : exec_instr cfg te.symbols tf (Pbc (cond_for_cond cond) l) mid m =
        some ⟨out,m⟩ := by
      change exec_misc cfg te.symbols tf (Pbc (cond_for_cond cond) l) mid m = _
      simp [exec_misc, flags, jump]
    exact ⟨out, steps.then_progress (.cons (pc'.calm m rfl) (pc'.step (cfg := cfg) step ext) (.refl _)), mt⟩

theorem exec_Mcond_false (ext : ExternalCall)
    (hm : Match cfg ge te (.State s fb sp (.Mcond cond args l :: cont) ms m) ⟨rs,m⟩)
    (ev : eval_condition cond (Mach.reglist ms args) (Mem.valid_pointer m) = some false) :
    ∃ out, QuietProgress cfg te ext ⟨rs,m⟩ ⟨out,m⟩ ∧
      Match cfg ge te (.State s fb sp cont ms m) ⟨out,m⟩ := by
  cases hm with
  | @state _ _ _ _ _ _ _ _ tf _ ep stack find tr body pc ag _ =>
    rw [transl_code] at body
    obtain ⟨k,hk,gen⟩ := Res.bind_inversion body
    simp only [transl_instr] at gen
    obtain ⟨mid,steps,pc',ag',flags⟩ := CondRun.steps ext ag (transl_cond_correct ag gen ev) pc
    have step : exec_instr cfg te.symbols tf (Pbc (cond_for_cond cond) l) mid m =
        some ⟨nextinstr mid,m⟩ := by
      change exec_misc cfg te.symbols tf (Pbc (cond_for_cond cond) l) mid m = _
      simp [exec_misc, flags]
    refine ⟨_, steps.then_progress (.cons (pc'.calm m rfl) (pc'.step (cfg := cfg) step ext) (.refl _)),
      .state stack find tr hk (pc'.next rfl) ⟨ag'.stack, ?_⟩ (by intro h; contradiction)⟩
    intro r
    rw [nextinstr, set_other _ _ _ _ (preg_of_data r).1]
    exact ag'.data r

end LCC.ARM.Asmgen
