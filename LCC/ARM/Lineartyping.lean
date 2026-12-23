/- Typing invariant of ARM Linear states (backend/Lineartyping.v). The
   executable checker is in Linear.lean. External results are assumed to
   have the type of their signature (ExternalTyped). -/
import LCC.ARM.LinearSemantics
import LCC.ARM.OpTyping
import LCC.ARM.GlobalsProof

namespace LCC.ARM

def callee_save_loc : Loc → Prop
  | .R r => is_callee_save r = true
  | .S sl _ _ => sl ≠ .Outgoing

def agree_callee_save (ls₁ ls₂ : Locmap.t) : Prop :=
  ∀ l, callee_save_loc l → ls₁ l = ls₂ l

/-- The registers that receive a result are caller-save, so a callee-save
    register or a stack slot keeps its value. -/
theorem setpair_result_other (cfg : Config) (sg : Signature) (v : Val) (rs : Locmap.t) (l : Loc)
    (h : match l with | .R r => is_callee_save r = true | .S .. => True) :
    Locmap.setpair (loc_result cfg sg) v rs l = rs l := by
  apply Locmap.gpo
  have d : ∀ r, is_callee_save r = false → Loc.diff l (.R r) := by
    intro r hr
    cases l with
    | R r' => intro e; subst e; simp_all
    | S => trivial
  have c := loc_result_caller_save cfg sg
  cases e : loc_result cfg sg with
  | One r => rw [e] at c; exact d r c
  | Twolong a b => rw [e] at c; exact ⟨d a c.1, d b c.2⟩

/-- The result of an external call has the type its signature announces. -/
def ExternalTyped (ext : ExternalCall) : Prop :=
  ∀ {ef se args m t v m'}, ext ef se args m t v m' → v.has_type (proj_sig_res (ef_sig ef))

namespace Lineartyping

open Linear

variable {cfg : Config}

def wt_locset (ls : Locmap.t) : Prop := ∀ l, (ls l).has_type (Loc.type l)

theorem wt_setreg {ls : Locmap.t} {r : Mreg} {v : Val} (hv : v.has_type (mreg_type r))
    (h : wt_locset ls) : wt_locset (Locmap.set (.R r) v ls) := by
  intro l
  unfold Locmap.set
  split
  · next e => subst e; exact hv
  · split
    · exact h l
    · trivial

theorem wt_setstack {ls : Locmap.t} (sl : Slot) (ofs : Int) (ty : Typ) (v : Val)
    (h : wt_locset ls) : wt_locset (Locmap.set (.S sl ofs ty) v ls) := by
  intro l
  unfold Locmap.set
  split
  · next e =>
      subst e
      have := Val.load_result_type (chunk_of_type ty) v
      cases ty <;> exact this
  · split
    · exact h l
    · trivial

theorem wt_undef_regs (l : List Mreg) {ls : Locmap.t} (h : wt_locset ls) :
    wt_locset (LTL.undef_regs l ls) := by
  induction l with
  | nil => exact h
  | cons r l ih => exact wt_setreg (by trivial) ih

theorem wt_call_regs {ls : Locmap.t} (h : wt_locset ls) : wt_locset (LTL.call_regs ls) := by
  rintro (r|⟨_|_|_,ofs,ty⟩)
  · exact h (.R r)
  · trivial
  · exact h (.S .Outgoing ofs ty)
  · trivial

theorem wt_return_regs {caller callee : Locmap.t} (h : wt_locset caller) (g : wt_locset callee) :
    wt_locset (LTL.return_regs caller callee) := by
  rintro (r|⟨_|_|_,ofs,ty⟩)
  · simp only [LTL.return_regs]
    split
    · exact h (.R r)
    · exact g (.R r)
  · exact h (.S .Local ofs ty)
  · exact h (.S .Incoming ofs ty)
  · trivial

theorem wt_undef_caller_save_regs {ls : Locmap.t} (h : wt_locset ls) :
    wt_locset (LTL.undef_caller_save_regs ls) := by
  rintro (r|⟨_|_|_,ofs,ty⟩)
  · simp only [LTL.undef_caller_save_regs]
    split
    · exact h (.R r)
    · trivial
  · exact h (.S .Local ofs ty)
  · exact h (.S .Incoming ofs ty)
  · trivial

theorem wt_init : wt_locset (Locmap.init .Vundef) := fun _ => trivial

theorem loword_type (v : Val) : v.loword.has_type .Tint := by cases v <;> trivial
theorem hiword_type (v : Val) : v.hiword.has_type .Tint := by cases v <;> trivial

theorem wt_setpair (sg : Signature) {v : Val} {rs : Locmap.t}
    (hv : v.has_type (proj_sig_res sg)) (h : wt_locset rs) :
    wt_locset (Locmap.setpair (loc_result cfg sg) v rs) := by
  have ty := loc_result_type cfg sg
  have pr := loc_result_pair cfg sg
  cases e : loc_result cfg sg with
  | One r =>
    rw [e] at ty
    exact wt_setreg (Val.has_subtype ty hv) h
  | Twolong a b =>
    rw [e] at pr
    exact wt_setreg (Val.has_subtype pr.2.2.2.1 (loword_type v))
      (wt_setreg (Val.has_subtype pr.2.2.1 (hiword_type v)) h)

theorem wt_setres (res : BuiltinRes Mreg) : ∀ {ty : Typ} {v : Val} {rs : Locmap.t},
    wt_builtin_res ty res = true → v.has_type ty → wt_locset rs → wt_locset (Locmap.setres res v rs) := by
  induction res with
  | BR r => intro ty v rs h hv g; exact wt_setreg (Val.has_subtype h hv) g
  | BR_none => intro ty v rs _ _ g; exact g
  | BR_splitlong hi lo ihh ihl =>
    intro ty v rs h _ g
    simp only [wt_builtin_res, Bool.and_eq_true] at h
    exact ihl h.2 (loword_type v) (ihh h.1 (hiword_type v) g)

theorem wt_find_label {f : Function} {l : Label} : ∀ {code c : Code}, wt_code cfg f code = true →
    find_label l code = some c → wt_code cfg f c = true
  | [], _, _, h => by contradiction
  | i :: code, c, w, h => by
    simp only [wt_code, List.all_cons, Bool.and_eq_true] at w
    simp only [find_label] at h
    split at h
    · cases h; exact w.2
    · exact wt_find_label w.2 h

/-! ## States -/

def agree_outgoing_arguments (cfg : Config) (sg : Signature) (ls parent : Locmap.t) : Prop :=
  ∀ ty ofs, .S .Outgoing ofs ty ∈ regs_of_rpairs (loc_arguments cfg sg) →
    ls (.S .Outgoing ofs ty) = parent (.S .Outgoing ofs ty)

def outgoing_undef (ls : Locmap.t) : Prop := ∀ ty ofs, ls (.S .Outgoing ofs ty) = .Vundef

def wt_fundef (cfg : Config) : Linear.Fundef → Prop
  | .Internal f => wt_function cfg f = true
  | .External _ => True

inductive wt_callstack (cfg : Config) : List Stackframe → Prop where
  | nil : wt_callstack cfg []
  | cons (f : Function) (sp : Val) (rs : Locmap.t) (c : Code) (s : List Stackframe)
      (stk : wt_callstack cfg s) (wf : wt_function cfg f = true) (wc : wt_code cfg f c = true)
      (wr : wt_locset rs) : wt_callstack cfg (.Stackframe f sp rs c :: s)

theorem wt_parent_locset {s : List Stackframe} (h : wt_callstack cfg s) :
    wt_locset (parent_locset s) := by
  cases h
  · exact wt_init
  · assumption

inductive wt_state (cfg : Config) : State → Prop where
  | state (s f sp c rs m) (stk : wt_callstack cfg s) (wf : wt_function cfg f = true)
      (wc : wt_code cfg f c = true) (wr : wt_locset rs) : wt_state cfg (.State s f sp c rs m)
  | call (s fd rs m) (stk : wt_callstack cfg s) (wf : wt_fundef cfg fd) (wr : wt_locset rs)
      (cs : agree_callee_save rs (parent_locset s))
      (args : agree_outgoing_arguments cfg (funsig fd) rs (parent_locset s)) :
      wt_state cfg (.Callstate s fd rs m)
  | ret (s rs m) (stk : wt_callstack cfg s) (wr : wt_locset rs)
      (cs : agree_callee_save rs (parent_locset s)) (out : outgoing_undef rs) :
      wt_state cfg (.Returnstate s rs m)

def wt_program (cfg : Config) (p : Linear.Program) : Prop :=
  ∀ id fd, (id, Globdef.Gfun fd) ∈ p.prog_defs → wt_fundef cfg fd

theorem find_function_inv {ge : Linear.genv} {ros : Sum Mreg Ident} {rs : Locmap.t}
    {fd : Linear.Fundef} (h : find_function ge ros rs = some fd) :
    ∃ b, ge.find_funct_ptr b = some fd ∧
      match (generalizing := false) ros with
      | .inl r => rs (.R r) = .Vptr b I32.zero
      | .inr id => ge.symbols id = some b := by
  unfold find_function at h
  cases ros with
  | inl r =>
    simp only at h
    split at h <;> try contradiction
    next b o e =>
    split at h <;> try contradiction
    next z =>
    have z : o = I32.zero := by simpa [I32.eq] using z
    exact ⟨b, h, z ▸ e⟩
  | inr id =>
    obtain ⟨b, e, h⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨b, h, e⟩

theorem wt_find_function {p : Linear.Program} (wp : wt_program cfg p) {ros : Sum Mreg Ident}
    {rs : Locmap.t} {fd : Linear.Fundef} (h : find_function (Genv.globalenv p) ros rs = some fd) :
    wt_fundef cfg fd := by
  obtain ⟨b, h, _⟩ := find_function_inv h
  exact Genv.funct_ptr_prop p _ wp h

theorem return_regs_agree (caller callee : Locmap.t) :
    agree_callee_save (LTL.return_regs caller callee) caller := by
  rintro (r|⟨_|_|_,ofs,ty⟩) h
  · simp only [callee_save_loc] at h
    simp [LTL.return_regs, h]
  · rfl
  · rfl
  · exact absurd rfl h

theorem undef_caller_save_agree {ls parent : Locmap.t} (h : agree_callee_save ls parent) :
    agree_callee_save (LTL.undef_caller_save_regs ls) parent := by
  rintro (r|⟨_|_|_,ofs,ty⟩) g
  · rw [← h _ g]
    simp only [callee_save_loc] at g
    simp [LTL.undef_caller_save_regs, g]
  · exact h _ g
  · exact h _ g
  · exact absurd rfl g

section Passing
variable [Passing] {sg : Signature} {ls parent : Locmap.t}

theorem wt_argLocs (h : wt_locset ls) : wt_locset (Passing.argLocs sg ls) := by
  intro l
  rcases Passing.argLocs_or (sg := sg) (ls := ls) l with e|e <;> rw [e]
  · trivial
  · exact h l

theorem wt_resultLocs (h : wt_locset ls) : wt_locset (Passing.resultLocs sg ls) := by
  intro l
  rcases Passing.resultLocs_or (sg := sg) (ls := ls) l with e|e <;> rw [e]
  · trivial
  · exact h l

theorem saved_argLocs (h : agree_callee_save ls parent) : agree_callee_save (Passing.argLocs sg ls) parent := by
  intro l g
  rw [← h l g]
  cases l with
  | R r => exact Passing.argLocs_saved g
  | S => simp

theorem saved_resultLocs (h : agree_callee_save ls parent) :
    agree_callee_save (Passing.resultLocs sg ls) parent := by
  intro l g
  rw [← h l g]
  cases l with
  | R r => exact Passing.resultLocs_saved g
  | S => simp

theorem outgoing_argLocs {sg' : Signature} (h : agree_outgoing_arguments cfg sg ls parent) :
    agree_outgoing_arguments cfg sg (Passing.argLocs sg' ls) parent := by
  intro ty ofs m; rw [Passing.argLocs_slot]; exact h ty ofs m

theorem undef_resultLocs (h : outgoing_undef ls) : outgoing_undef (Passing.resultLocs sg ls) := by
  intro ty ofs; rw [Passing.resultLocs_slot]; exact h ty ofs

end Passing

theorem step_preserved [Passing] {ext : ExternalCall} (typed : ExternalTyped ext) {p : Linear.Program}
    (wp : wt_program cfg p) {s s' : State} {t : Trace}
    (st : Step cfg ext (Genv.globalenv p) s t s') (h : wt_state cfg s) : wt_state cfg s' := by
  cases st with
  | exec_Lgetstack s f sp sl ofs ty dst c rs m rs' hrs =>
    cases h with | state _ _ _ _ _ _ stk wf wc wr =>
    simp only [wt_code, List.all_cons, wt_instr, Bool.and_eq_true] at wc
    rw [hrs]
    exact .state _ _ _ _ _ _ stk wf wc.2
      (wt_setreg (Val.has_subtype wc.1.1 (wr (.S sl ofs ty))) (wt_undef_regs _ wr))
  | exec_Lsetstack s f sp src sl ofs ty c rs m rs' hrs =>
    cases h with | state _ _ _ _ _ _ stk wf wc wr =>
    simp only [wt_code, List.all_cons, Bool.and_eq_true] at wc
    rw [hrs]
    exact .state _ _ _ _ _ _ stk wf wc.2 (wt_setstack _ _ _ _ (wt_undef_regs _ wr))
  | exec_Lop s f sp op args res c rs m v rs' ev hrs =>
    cases h with | state _ _ _ _ _ _ stk wf wc wr =>
    simp only [wt_code, List.all_cons, Bool.and_eq_true, wt_instr] at wc
    rw [hrs]
    refine .state _ _ _ _ _ _ stk wf wc.2 (wt_setreg ?_ (wt_undef_regs _ wr))
    obtain ⟨wc, _⟩ := wc
    split at wc
    · next a e =>
      obtain ⟨rfl, rfl⟩ := is_move_operation_correct _ _ _ e
      cases ev
      exact Val.has_subtype wc (wr (.R a))
    · next e =>
      refine Val.has_subtype wc (type_of_operation_sound _ _ _ _ _ _ _ ?_ ev)
      rintro rfl
      rcases args with _|⟨a,_|_⟩ <;> first | contradiction | simp [is_move_operation] at e
  | exec_Lload s f sp chunk addr args dst c rs m a v rs' ha ld hrs =>
    cases h with | state _ _ _ _ _ _ stk wf wc wr =>
    simp only [wt_code, List.all_cons, Bool.and_eq_true, wt_instr] at wc
    rw [hrs]
    exact .state _ _ _ _ _ _ stk wf wc.2
      (wt_setreg (Val.has_subtype wc.1 (Memory.loadv_type ld)) (wt_undef_regs _ wr))
  | exec_Lstore s f sp chunk addr args src c rs m m' a rs' ha st hrs =>
    cases h with | state _ _ _ _ _ _ stk wf wc wr =>
    simp only [wt_code, List.all_cons, Bool.and_eq_true] at wc
    rw [hrs]
    exact .state _ _ _ _ _ _ stk wf wc.2 (wt_undef_regs _ wr)
  | exec_Lcall s f sp sig ros c rs m fd hf hsig =>
    cases h with | state _ _ _ _ _ _ stk wf wc wr =>
    simp only [wt_code, List.all_cons, Bool.and_eq_true] at wc
    exact .call _ _ _ _ (.cons _ _ _ _ _ stk wf wc.2 wr) (wt_find_function wp hf) wr
      (fun _ _ => rfl) (fun _ _ _ => rfl)
  | exec_Ltailcall s f stk sig ros c rs m rs' fd m' hrs hf hsig free =>
    cases h with | state _ _ _ _ _ _ stk wf wc wr =>
    simp only [wt_code, List.all_cons, Bool.and_eq_true, wt_instr, decide_eq_true_eq] at wc
    rw [hrs]
    refine .call _ _ _ _ stk (wt_find_function wp hf) (wt_return_regs (wt_parent_locset stk) wr)
      (return_regs_agree _ _) ?_
    intro ty ofs mem
    exact (zero_size_arguments_tailcall_possible cfg sig wc.1 (.S .Outgoing ofs ty) (hsig ▸ mem)).elim
  | exec_Lbuiltin s f sp rs m ef args res c vargs t vres rs' m' ha call hrs =>
    cases h with | state _ _ _ _ _ _ stk wf wc wr =>
    simp only [wt_code, List.all_cons, Bool.and_eq_true, wt_instr] at wc
    rw [hrs]
    exact .state _ _ _ _ _ _ stk wf wc.2 (wt_setres _ wc.1.1 (typed call) (wt_undef_regs _ wr))
  | exec_Llabel s f sp lbl c rs m =>
    cases h with | state _ _ _ _ _ _ stk wf wc wr =>
    simp only [wt_code, List.all_cons, Bool.and_eq_true] at wc
    exact .state _ _ _ _ _ _ stk wf wc.2 wr
  | exec_Lgoto s f sp lbl c rs m c' hf =>
    cases h with | state _ _ _ _ _ _ stk wf wc wr =>
    exact .state _ _ _ _ _ _ stk wf (wt_find_label wf hf) wr
  | exec_Lcond_true s f sp cond args lbl c rs m rs' c' ev hrs hf =>
    cases h with | state _ _ _ _ _ _ stk wf wc wr =>
    rw [hrs]
    exact .state _ _ _ _ _ _ stk wf (wt_find_label wf hf) (wt_undef_regs _ wr)
  | exec_Lcond_false s f sp cond args lbl c rs m rs' ev hrs =>
    cases h with | state _ _ _ _ _ _ stk wf wc wr =>
    simp only [wt_code, List.all_cons, Bool.and_eq_true] at wc
    rw [hrs]
    exact .state _ _ _ _ _ _ stk wf wc.2 (wt_undef_regs _ wr)
  | exec_Ljumptable s f sp arg table c rs m n lbl c' rs' ha hn hf hrs =>
    cases h with | state _ _ _ _ _ _ stk wf wc wr =>
    rw [hrs]
    exact .state _ _ _ _ _ _ stk wf (wt_find_label wf hf) (wt_undef_regs _ wr)
  | exec_Lreturn s f stk c rs m m' free =>
    cases h with | state _ _ _ _ _ _ stk wf wc wr =>
    exact .ret _ _ _ stk (wt_resultLocs (wt_return_regs (wt_parent_locset stk) wr))
      (saved_resultLocs (return_regs_agree _ _)) (undef_resultLocs fun _ _ => rfl)
  | exec_function_internal s f rs m rs' m' stk al hrs =>
    cases h with | call _ _ _ _ stk wf wr _ _ =>
    rw [hrs]
    exact .state _ _ _ _ _ _ stk wf wf (wt_undef_regs _ (wt_call_regs (wt_argLocs wr)))
  | exec_function_external s ef args result rs₁ rs₂ m t m' ha call hrs =>
    cases h with | call _ _ _ _ stk wf wr cs _ =>
    rw [hrs]
    refine .ret _ _ _ stk (wt_resultLocs (wt_setpair _ (typed call) (wt_undef_caller_save_regs (wt_argLocs wr))))
      (saved_resultLocs ?_) (undef_resultLocs ?_)
    · intro l g
      rw [setpair_result_other cfg _ _ _ l (by cases l <;> first | exact g | trivial)]
      exact undef_caller_save_agree (saved_argLocs cs) l g
    · intro ty ofs
      rw [setpair_result_other cfg _ _ _ _ trivial]
      rfl
  | exec_return s f sp rs₀ c rs m =>
    cases h with | ret _ _ _ stk wr _ _ =>
    cases stk with | cons _ _ _ _ _ stk wf wc _ =>
    exact .state _ _ _ _ _ _ stk wf wc wr

theorem initial_state {p : Linear.Program} (wp : wt_program cfg p) {s : State}
    (h : InitialState cfg p s) : wt_state cfg s := by
  cases h with
  | initial_state_intro b f m₀ _ _ hf _ =>
    exact .call _ _ _ _ .nil (Genv.funct_ptr_prop p _ wp hf) wt_init (fun _ _ => rfl) (fun _ _ _ => rfl)

end Lineartyping
end LCC.ARM
