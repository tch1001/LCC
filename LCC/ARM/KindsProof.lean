/- A Linear program with checked kinds behaves in the same way if its calls
   lose what the physical convention does not keep. Both programs take the
   same steps with the same memory. Their registers can differ only where
   the analysis says `lost`. -/
import LCC.ARM.Kinds

namespace LCC.ARM.Kinds
open Linear Lineartyping

variable {cfg : Config} {ext : ExternalCall}

/-- The Linear semantics of the assembly's calling convention. -/
abbrev passing (cfg : Config) : Passing := ⟨some (physical cfg)⟩

/-! ## Registers -/

structure Agree (a : Mreg → Kind) (rs rs' : Locmap.t) : Prop where
  reg : ∀ r, a r ≠ .lost → rs' (.R r) = rs (.R r) ∧ (a r).filter (rs (.R r)) = rs (.R r)
  slot : ∀ sl ofs ty, rs' (.S sl ofs ty) = rs (.S sl ofs ty)

namespace Agree
variable {a b : Mreg → Kind} {rs rs' : Locmap.t}

theorem refl_init : Agree a (Locmap.init .Vundef) (Locmap.init .Vundef) :=
  ⟨fun _ _ => ⟨rfl,Kind.filter_undef _⟩,fun _ _ _ => rfl⟩

theorem weaken (h : Agree a rs rs') (le : ∀ r, (a r).le (b r) = true) : Agree b rs rs' :=
  ⟨fun r n =>
    have x := h.reg r (Kind.le_lost (le r) n)
    ⟨x.1,Kind.le_filter (le r) n x.2⟩, h.slot⟩

theorem of_get (h : Agree a rs rs') : Agree (Abs.of a).get rs rs' :=
  h.weaken fun r => by rw [Abs.get_of]; cases a r <;> rfl

theorem set (h : Agree a rs rs') {r : Mreg} {k : Kind} {v : Val} (e : k.filter v = v) :
    Agree (put r k a) (Locmap.set (.R r) v rs) (Locmap.set (.R r) v rs') := by
  refine ⟨fun r' n => ?_,fun sl ofs ty => ?_⟩
  · unfold put at n ⊢
    by_cases x : r' = r
    · subst x; rw [if_pos rfl,Locmap.gss_reg,Locmap.gss_reg]; exact ⟨rfl,e⟩
    · rw [if_neg x] at n ⊢
      have d : Loc.diff (.R r) (.R r') := Ne.symm x
      rw [Locmap.gso _ _ d,Locmap.gso _ _ d]
      exact h.reg r' n
  · have d : Loc.diff (.R r) (.S sl ofs ty) := trivial
    rw [Locmap.gso _ _ d,Locmap.gso _ _ d]
    exact h.slot ..

theorem destroy (h : Agree a rs rs') (l : List Mreg) :
    Agree (Kinds.destroy l a) (LTL.undef_regs l rs) (LTL.undef_regs l rs') := by
  induction l with
  | nil => exact h.weaken fun r => by simp only [Kinds.destroy,List.not_mem_nil,if_false]; cases a r <;> rfl
  | cons r l ih =>
    refine (ih.set (r := r) (k := .any) rfl).weaken fun r' => ?_
    unfold put Kinds.destroy
    by_cases x : r' = r
    · simp [x]; rfl
    · by_cases y : r' ∈ l <;> simp [x,y]
      · rfl
      · cases a r' <;> rfl

theorem set_slot (h : Agree a rs rs') {sl : Slot} {ofs : Int} {ty : Typ} {v : Val} :
    Agree a (Locmap.set (.S sl ofs ty) v rs) (Locmap.set (.S sl ofs ty) v rs') := by
  refine ⟨fun r n => ?_,fun sl' ofs' ty' => ?_⟩
  · have d : Loc.diff (.S sl ofs ty) (.R r) := trivial
    rw [Locmap.gso _ _ d,Locmap.gso _ _ d]
    exact h.reg r n
  · unfold Locmap.set
    split
    · rfl
    · split
      · exact h.slot ..
      · rfl

theorem setres (res : BuiltinRes Mreg) : ∀ {a : Mreg → Kind} {rs rs' : Locmap.t} {v : Val} {k : Kind},
    Agree a rs rs' → k.filter v = v → Agree (Kinds.setres res k a) (Locmap.setres res v rs) (Locmap.setres res v rs') := by
  induction res with
  | BR r => intro a rs rs' v k h e; exact h.set e
  | BR_none => intro a rs rs' v k h _; exact h
  | BR_splitlong hi lo ihh ihl => intro a rs rs' v k h _; exact ihl (ihh h rfl) rfl

theorem reads (h : Agree a rs rs') {l : List Mreg} (r : Kinds.reads a l = true) :
    LTL.reglist rs' l = LTL.reglist rs l := by
  unfold LTL.reglist
  apply List.map_congr_left
  intro m hm
  exact (h.reg m (by simpa using List.all_eq_true.mp r m hm)).1

theorem builtin_arg (h : Agree a rs rs') {syms : Symbols} {sp : Val} {m : Mem} (x : BuiltinArg Loc)
    (r : (params_of_builtin_arg x).all (readsLoc a) = true) :
    eval_builtin_arg cfg syms rs' sp m x = eval_builtin_arg cfg syms rs sp m x := by
  induction x with
  | BA l =>
    simp only [params_of_builtin_arg,List.all_cons,List.all_nil,Bool.and_true] at r
    cases l with
    | R r' => simp only [eval_builtin_arg,(h.reg r' (by simpa [readsLoc] using r)).1]
    | S => simp only [eval_builtin_arg,h.slot]
  | BA_splitlong hi lo ihh ihl =>
    simp only [params_of_builtin_arg,List.all_append,Bool.and_eq_true] at r
    simp only [eval_builtin_arg,ihh r.1,ihl r.2]
  | BA_addptr hi lo ihh ihl =>
    simp only [params_of_builtin_arg,List.all_append,Bool.and_eq_true] at r
    simp only [eval_builtin_arg,ihh r.1,ihl r.2]
  | _ => rfl

theorem builtin_args (h : Agree a rs rs') {syms : Symbols} {sp : Val} {m : Mem} (xs : List (BuiltinArg Loc))
    (r : (params_of_builtin_args xs).all (readsLoc a) = true) :
    xs.mapM (eval_builtin_arg cfg syms rs' sp m) = xs.mapM (eval_builtin_arg cfg syms rs sp m) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [params_of_builtin_args,List.flatMap_cons,List.all_append,Bool.and_eq_true] at r ih
    simp only [List.mapM_cons,h.builtin_arg x r.1,ih r.2]

theorem fn (h : Agree a rs rs') {ge : Linear.genv} {ros : Sum Mreg Ident} (r : readsFn a ros = true) :
    find_function ge ros rs' = find_function ge ros rs := by
  cases ros with
  | inl r' => simp only [find_function,(h.reg r' (by simpa [readsFn] using r)).1]
  | inr => rfl

end Agree

/-! ## Calls -/

theorem sameResults_iff {sg sg' : Signature} : sameResults cfg sg sg' = true ↔
    loc_result cfg sg = loc_result cfg sg' ∧ resKind cfg sg = resKind cfg sg' ∧
      (sg.sig_res = .Xvoid ↔ sg'.sig_res = .Xvoid) ∧ Asmexpand.resultCopies cfg sg = Asmexpand.resultCopies cfg sg' := by
  simp [sameResults]

theorem given_same {sg sg' : Signature} (h : sameResults cfg sg sg' = true) : given cfg sg = given cfg sg' := by
  obtain ⟨a,b,c,d⟩ := sameResults_iff.mp h
  funext r
  simp only [given,physical,a,b,c,d]

theorem return_regs {a : Mreg → Kind} {rs rs' p p' : Locmap.t} (h : Agree a rs rs')
    (g : ∀ r, is_callee_save r = true → p' (.R r) = p (.R r)) (gs : ∀ sl ofs ty, p' (.S sl ofs ty) = p (.S sl ofs ty)) :
    Agree (fun r => if is_callee_save r then .any else a r) (LTL.return_regs p rs) (LTL.return_regs p' rs') := by
  refine ⟨fun r n => ?_,fun sl ofs ty => ?_⟩
  · simp only [LTL.return_regs]
    split
    · next e => exact ⟨g r e,rfl⟩
    · next e => exact h.reg r (by simpa [e] using n)
  · cases sl <;> first | rfl | exact gs ..

/-- Registers that the convention filters. -/
theorem filtered {a : Mreg → Kind} {rs rs' : Locmap.t} (h : Agree a rs rs') {k : Mreg → Kind}
    (le : ∀ r, a r = .lost ∨ (a r).le (k r) = true) (keep : ∀ r, a r ≠ .lost → k r ≠ .lost) :
    Agree a rs (Passing.locs k rs') := by
  refine ⟨fun r n => ?_,fun sl ofs ty => h.slot sl ofs ty⟩
  obtain ⟨e,f⟩ := h.reg r n
  refine ⟨?_,f⟩
  simp only [Passing.locs,e]
  exact Kind.le_filter ((le r).resolve_left n) (keep r n) f

theorem expect_args (sg : Signature) {rs rs' : Locmap.t} (h : Agree (expect cfg sg) rs rs') :
    Agree (expect cfg sg) rs (@Passing.argLocs (passing cfg) sg rs') := by
  refine filtered (k := (physical cfg).args sg) h (fun r => ?_) (fun r => ?_)
  · unfold expect
    split
    · next e => right; rw [(physical cfg).args_saved sg r e]; rfl
    · split
      · right; exact Kind.refine_le ..
      · left; rfl
  · unfold expect
    split
    · next e => rw [(physical cfg).args_saved sg r e]; exact id
    · split
      · exact Kind.refine_lost
      · exact fun x => (x rfl).elim

theorem given_results (sg : Signature) {rs rs' : Locmap.t} (h : Agree (given cfg sg) rs rs') :
    Agree (given cfg sg) rs (@Passing.resultLocs (passing cfg) sg rs') := by
  refine filtered (k := (physical cfg).results sg) h (fun r => ?_) (fun r => ?_)
  · unfold given
    split
    · left; rfl
    · split
      · right; exact Kind.refine_le ..
      · left; rfl
  · unfold given
    split
    · exact fun x => (x rfl).elim
    · split
      · exact Kind.refine_lost
      · exact fun x => (x rfl).elim

theorem call_regs {a : Mreg → Kind} {rs rs' : Locmap.t} (h : Agree a rs rs') :
    Agree a (LTL.call_regs rs) (LTL.call_regs rs') := by
  refine ⟨h.reg,fun sl ofs ty => ?_⟩
  cases sl <;> first | rfl | exact h.slot ..

/-! ## States -/

def checked (cfg : Config) (f : Function) : Prop := checkFunction cfg f = true

/-- The kinds at a place in a function. -/
def Here (cfg : Config) (f : Function) (c : Code) (a : Abs) : Prop :=
  walk cfg f (analyse cfg f) c (some a) = true

/-- The callers wait for the result of a call with this signature. -/
inductive Frames (cfg : Config) : List Stackframe → List Stackframe → Signature → Prop where
  | nil {sg} (same : sameResults cfg sg signature_main = true) : Frames cfg [] [] sg
  | cons {f sp rs rs' c s s' sg sg₀} {a : Mreg → Kind} (same : sameResults cfg sg sg₀ = true)
      (rest : Frames cfg s s' f.fn_sig) (saved : ∀ r, is_callee_save r = true → a r ≠ .lost)
      (agree : Agree a rs rs') (ok : checked cfg f) (here : Here cfg f c (.of (after cfg sg₀ a))) :
      Frames cfg (.Stackframe f sp rs c :: s) (.Stackframe f sp rs' c :: s') sg

theorem Frames.trans {s s' : List Stackframe} {sg sg' : Signature} (h : Frames cfg s s' sg')
    (e : sameResults cfg sg sg' = true) : Frames cfg s s' sg := by
  have tr : ∀ {x}, sameResults cfg sg' x = true → sameResults cfg sg x = true := fun k => by
    rw [sameResults_iff] at *; exact ⟨e.1.trans k.1,e.2.1.trans k.2.1,e.2.2.1.trans k.2.2.1,e.2.2.2.trans k.2.2.2⟩
  cases h with
  | nil same => exact .nil (tr same)
  | cons same rest saved agree ok here => exact .cons (tr same) rest saved agree ok here

theorem Frames.parent {s s' : List Stackframe} {sg : Signature} (h : Frames cfg s s' sg) :
    (∀ r, is_callee_save r = true → parent_locset s' (.R r) = parent_locset s (.R r)) ∧
      ∀ sl ofs ty, parent_locset s' (.S sl ofs ty) = parent_locset s (.S sl ofs ty) := by
  cases h with
  | nil => exact ⟨fun _ _ => rfl,fun _ _ _ => rfl⟩
  | cons _ _ saved agree => exact ⟨fun r e => (agree.reg r (saved r e)).1,agree.slot⟩

inductive Match (cfg : Config) : State → State → Prop where
  | state {s s' f sp c rs rs' m} {a : Abs} (stk : Frames cfg s s' f.fn_sig) (ok : checked cfg f)
      (here : Here cfg f c a) (agree : Agree a.get rs rs') :
      Match cfg (.State s f sp c rs m) (.State s' f sp c rs' m)
  | call {s s' fd rs rs' m} (stk : Frames cfg s s' (funsig fd)) (ok : checkFundef cfg fd = true)
      (agree : Agree (expect cfg (funsig fd)) rs rs') :
      Match cfg (.Callstate s fd rs m) (.Callstate s' fd rs' m)
  | ret {s s' sg rs rs' m} (stk : Frames cfg s s' sg) (agree : Agree (given cfg sg) rs rs') :
      Match cfg (.Returnstate s rs m) (.Returnstate s' rs' m)

/-! ## The walk -/

/-- A step to the next instruction, or to a label. -/
theorem walk_inv {f : Function} {t : Table} {i : Instruction} {c : Code} {a : Abs} (ni : ∀ l, i ≠ .Llabel l)
    (h : walk cfg f t (i :: c) (some a) = true) :
    ∃ b, post cfg f i a.get = some b ∧
      (∀ l ∈ targets i, ∃ b', t l = some b' ∧ (Abs.of b).le b' = true) ∧
      (falls i = true → walk cfg f t c (some (.of b)) = true) := by
  have e : walk cfg f t (i :: c) (some a) = match (post cfg f i a.get).map Abs.of with
      | none => false
      | some b =>
          (targets i).all (fun l => match t l with | some b' => b.le b' | none => false) &&
            walk cfg f t c (if falls i then some b else none) := by
    cases i <;> first | rfl | exact (ni _ rfl).elim
  rw [e] at h
  cases p : post cfg f i a.get with
  | none => rw [p] at h; contradiction
  | some b =>
    rw [p] at h
    simp only [Option.map_some,Bool.and_eq_true] at h
    refine ⟨b,rfl,fun l hl => ?_,fun w => ?_⟩
    · have q := List.all_eq_true.mp h.1 l hl
      cases x : t l with
      | none => rw [x] at q; contradiction
      | some b' => rw [x] at q; exact ⟨b',rfl,q⟩
    · have := h.2; rw [if_pos w] at this; exact this

theorem walk_label {f : Function} {t : Table} {l : Label} {b : Abs} (h : t l = some b) :
    ∀ {c c' : Code} {st : Option Abs}, walk cfg f t c st = true → find_label l c = some c' →
      walk cfg f t c' (some b) = true
  | [], _, _, _, e => by contradiction
  | i :: c, c', st, w, e => by
    have next : ∃ st', walk cfg f t c st' = true := by
      cases i with
      | Llabel l' =>
        simp only [walk] at w
        split at w
        · simp only [Bool.and_eq_true] at w; exact ⟨_,w.2⟩
        · simp only [Bool.and_eq_true] at w; exact ⟨_,w.2⟩
      | _ =>
        cases st with
        | none => exact ⟨_,w⟩
        | some a =>
          simp only [walk] at w
          split at w
          · contradiction
          · simp only [Bool.and_eq_true] at w; exact ⟨_,w.2⟩
    simp only [find_label] at e
    split at e
    · next il =>
      cases e
      cases i <;> simp only [is_label,decide_eq_true_eq,Bool.false_eq_true] at il
      subst il
      simp only [walk,h,Bool.and_eq_true] at w
      exact w.2
    · obtain ⟨_,w⟩ := next; exact walk_label h w e

theorem jump {f : Function} (ok : checked cfg f) {l : Label} {c : Code} (e : find_label l f.fn_code = some c)
    {b : Mreg → Kind} {rs rs' : Locmap.t} (ag : Agree b rs rs')
    (t : ∃ b', analyse cfg f l = some b' ∧ (Abs.of b).le b' = true) :
    ∃ a, Here cfg f c a ∧ Agree a.get rs rs' := by
  obtain ⟨b',tl,le⟩ := t
  exact ⟨b',walk_label tl ok e,ag.of_get.weaken (Abs.le_get le)⟩

/-! ## Steps -/

theorem find_checked {ge : Linear.genv} (F : ∀ b fd, ge.find_funct_ptr b = some fd → checkFundef cfg fd = true)
    {ros : Sum Mreg Ident} {rs : Locmap.t} {fd : Linear.Fundef} (h : find_function ge ros rs = some fd) :
    checkFundef cfg fd = true := by
  obtain ⟨b,h,_⟩ := find_function_inv h
  exact F b fd h

/-- The result of an external function has the kind that the check expects. -/
theorem external_result {sg : Signature} (ok : checkExternal cfg sg = true) {v : Val}
    (ty : v.has_type (proj_sig_res sg)) {rs rs' : Locmap.t} (slots : ∀ sl ofs ty, rs' (.S sl ofs ty) = rs (.S sl ofs ty)) :
    Agree (given cfg sg) (Locmap.setpair (loc_result cfg sg) v rs) (Locmap.setpair (loc_result cfg sg) v rs') := by
  unfold checkExternal at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨_,ok⟩ := ok
  have none : Agree (fun _ => .lost) rs rs' := ⟨fun _ n => (n rfl).elim,slots⟩
  cases e : loc_result cfg sg with
  | One r =>
    rw [e] at ok
    refine (none.set (r := r) (Kind.filter_ofTyp ty)).weaken fun r' => ?_
    unfold put
    split
    · next x => subst x; exact ok
    · next x =>
      have : given cfg sg r' = .lost := by unfold given; simp [e,regs_of_rpair,x]
      rw [this]; rfl
  | Twolong a b =>
    rw [e] at ok
    simp only [Bool.and_eq_true] at ok
    refine ((none.set (r := a) (k := .any) rfl).set (r := b) (k := .any) rfl).weaken fun r' => ?_
    unfold put
    split
    · next x => subst x; exact ok.2
    · split
      · next x => subst x; exact ok.1
      · next x y =>
        have : given cfg sg r' = .lost := by unfold given; simp [e,regs_of_rpair,x,y]
        rw [this]; rfl

theorem external_args {sg : Signature} (ok : checkExternal cfg sg = true) {rs rs' : Locmap.t}
    (h : Agree (expect cfg sg) rs rs') :
    (loc_arguments cfg sg).map (fun p => Locmap.getpair p rs') = (loc_arguments cfg sg).map (fun p => Locmap.getpair p rs) := by
  unfold checkExternal at ok
  simp only [Bool.and_eq_true] at ok
  apply List.map_congr_left
  intro p hp
  apply Locmap.getpair_exten
  intro l hl
  cases l with
  | R r =>
    have := List.all_eq_true.mp ok.1 _ (in_regs_of_rpairs hl hp)
    exact (h.reg r (by simpa using this)).1
  | S => exact h.slot ..

theorem step (typed : ExternalTyped ext) {ge : Linear.genv}
    (F : ∀ b fd, ge.find_funct_ptr b = some fd → checkFundef cfg fd = true)
    {s : State} {t : Trace} {s' : State} (st : @Step .direct cfg ext ge s t s') {q : State}
    (h : Match cfg s q) (ws : wt_state cfg s) (wq : wt_state cfg q) :
    ∃ q', @Step (passing cfg) cfg ext ge q t q' ∧ Match cfg s' q' := by
  letI : Passing := passing cfg
  cases st with
  | exec_Lgetstack s f sp sl ofs ty dst c rs m rs₁ hrs =>
    subst hrs
    cases h with | state stk ok here ag =>
    obtain ⟨b,p,_,n⟩ := walk_inv (by intro _ e; cases e) here
    cases p
    refine ⟨_,.exec_Lgetstack _ _ _ _ _ _ _ _ _ _ _ rfl,.state stk ok (n rfl) (Agree.of_get ?_)⟩
    rw [ag.slot]
    cases ws with | state _ _ _ _ _ _ _ _ _ wr =>
    exact (ag.destroy _).set (Kind.filter_ofTyp (wr (.S sl ofs ty)))
  | exec_Lsetstack s f sp src sl ofs ty c rs m rs₁ hrs =>
    subst hrs
    cases h with | state stk ok here ag =>
    obtain ⟨b,p,_,n⟩ := walk_inv (by intro _ e; cases e) here
    simp only [post] at p
    split at p <;> try contradiction
    next r =>
    cases p
    refine ⟨_,.exec_Lsetstack _ _ _ _ _ _ _ _ _ _ _ rfl,.state stk ok (n rfl) (Agree.of_get ?_)⟩
    rw [(ag.reg src (by simpa using r)).1]
    exact (ag.destroy _).set_slot
  | exec_Lop s f sp op args res c rs m v rs₁ ev hrs =>
    subst hrs
    cases h with | state stk ok here ag =>
    obtain ⟨b,p,_,n⟩ := walk_inv (by intro _ e; cases e) here
    simp only [post] at p
    split at p <;> try contradiction
    next r =>
    cases p
    refine ⟨_,.exec_Lop _ _ _ _ _ _ _ _ _ v _ (by rw [ag.reads r]; exact ev) rfl,
      .state stk ok (n rfl) (Agree.of_get ((ag.destroy _).set ?_))⟩
    unfold opKind
    split
    · next r' e =>
      obtain ⟨rfl,rfl⟩ := is_move_operation_correct _ _ _ e
      cases ev
      exact (ag.reg r' (by simpa [reads] using r)).2
    · next e =>
      refine Kind.filter_ofTyp (type_of_operation_sound _ _ _ _ _ _ _ ?_ ev)
      rintro rfl
      rcases args with _|⟨a,_|_⟩ <;> first | contradiction | simp [is_move_operation] at e
  | exec_Lload s f sp chunk addr args dst c rs m a v rs₁ ha ld hrs =>
    subst hrs
    cases h with | state stk ok here ag =>
    obtain ⟨b,p,_,n⟩ := walk_inv (by intro _ e; cases e) here
    simp only [post] at p
    split at p <;> try contradiction
    next r =>
    cases p
    exact ⟨_,.exec_Lload _ _ _ _ _ _ _ _ _ _ a v _ (by rw [ag.reads r]; exact ha) ld rfl,
      .state stk ok (n rfl) (Agree.of_get ((ag.destroy _).set (Kind.filter_ofTyp (Memory.loadv_type ld))))⟩
  | exec_Lstore s f sp chunk addr args src c rs m m₁ a rs₁ ha st hrs =>
    subst hrs
    cases h with | state stk ok here ag =>
    obtain ⟨b,p,_,n⟩ := walk_inv (by intro _ e; cases e) here
    simp only [post] at p
    split at p <;> try contradiction
    next r =>
    cases p
    simp only [reads,List.all_cons,Bool.and_eq_true] at r
    exact ⟨_,.exec_Lstore _ _ _ _ _ _ _ _ _ _ m₁ a _ (by rw [ag.reads r.2]; exact ha)
      (by rw [(ag.reg src (by simpa using r.1)).1]; exact st) rfl,
      .state stk ok (n rfl) (Agree.of_get (ag.destroy _))⟩
  | exec_Lcall s f sp sig ros c rs m fd hf hsig =>
    cases h with | state stk ok here ag =>
    obtain ⟨b,p,_,n⟩ := walk_inv (by intro _ e; cases e) here
    simp only [post] at p
    split at p <;> try contradiction
    next r =>
    cases p
    simp only [Bool.and_eq_true] at r
    have le : ∀ r, (_ : Kind).le _ = true := fun q => List.all_eq_true.mp r.2 q (all_mregs_complete q)
    refine ⟨_,.exec_Lcall _ _ _ _ _ _ _ _ fd (by rw [ag.fn r.1]; exact hf) hsig,?_⟩
    subst hsig
    refine .call (.cons (sg₀ := funsig fd) (sameResults_iff.mpr ⟨rfl,rfl,.rfl,rfl⟩) stk ?_ ag ok (n rfl)) (find_checked F hf)
      (ag.weaken le)
    intro q e
    refine Kind.le_lost (le q) ?_
    simp [expect,e]
  | exec_Ltailcall s f stk₀ sig ros c rs m rs₁ fd m₁ hrs hf hsig free =>
    subst hrs
    cases h with | state stk ok here ag =>
    obtain ⟨b,p,_,_⟩ := walk_inv (by intro _ e; cases e) here
    simp only [post] at p
    split at p <;> try contradiction
    next r =>
    simp only [Bool.and_eq_true] at r
    obtain ⟨⟨⟨r₁,r₂⟩,r₃⟩,r₄⟩ := r
    have ag' := return_regs ag stk.parent.1 stk.parent.2
    subst hsig
    refine ⟨_,.exec_Ltailcall _ _ _ _ _ _ _ _ _ fd m₁ rfl ?_ rfl free,
      .call (stk.trans r₄) (find_checked F hf) (ag'.weaken fun q => ?_)⟩
    · rw [ag'.fn ?_]; exact hf
      cases ros with
      | inl q => simp only [readsFn,callerFn,Bool.not_eq_true'] at r₁ r₂ ⊢; rw [r₂]; exact r₁
      | inr => rfl
    · have := List.all_eq_true.mp r₃ q (all_mregs_complete q)
      by_cases e : is_callee_save q = true
      · simp [e,expect]; rfl
      · simpa [e] using this
  | exec_Lbuiltin s f sp rs m ef args res c vargs t vres rs₁ m₁ ha call hrs =>
    subst hrs
    cases h with | state stk ok here ag =>
    obtain ⟨b,p,_,n⟩ := walk_inv (by intro _ e; cases e) here
    simp only [post] at p
    split at p <;> try contradiction
    next r =>
    cases p
    exact ⟨_,.exec_Lbuiltin _ _ _ _ _ _ _ _ _ vargs t vres _ m₁ (by rw [ag.builtin_args _ r]; exact ha) call rfl,
      .state stk ok (n rfl) (Agree.of_get ((ag.destroy _).setres res (Kind.filter_ofTyp (typed call))))⟩
  | exec_Llabel s f sp lbl c rs m =>
    cases h with | state stk ok here ag =>
    refine ⟨_,.exec_Llabel _ _ _ _ _ _ _,?_⟩
    simp only [Here,walk] at here
    split at here
    · simp only [Bool.and_eq_true] at here
      exact .state stk ok here.2 (ag.weaken (Abs.le_get here.1))
    · simp at here
  | exec_Lgoto s f sp lbl c rs m c' hf =>
    cases h with | state stk ok here ag =>
    obtain ⟨b,p,t,_⟩ := walk_inv (by intro _ e; cases e) here
    cases p
    obtain ⟨a',h',ag'⟩ := jump ok hf ag (t lbl (by simp [targets]))
    exact ⟨_,.exec_Lgoto _ _ _ _ _ _ _ c' hf,.state stk ok h' ag'⟩
  | exec_Lcond_true s f sp cond args lbl c rs m rs₁ c' ev hrs hf =>
    subst hrs
    cases h with | state stk ok here ag =>
    obtain ⟨b,p,t,_⟩ := walk_inv (by intro _ e; cases e) here
    simp only [post] at p
    split at p <;> try contradiction
    next r =>
    cases p
    obtain ⟨a',h',ag'⟩ := jump ok hf (ag.destroy _) (t lbl (by simp [targets]))
    exact ⟨_,.exec_Lcond_true _ _ _ _ _ _ _ _ _ _ c' (by rw [ag.reads r]; exact ev) rfl hf,.state stk ok h' ag'⟩
  | exec_Lcond_false s f sp cond args lbl c rs m rs₁ ev hrs =>
    subst hrs
    cases h with | state stk ok here ag =>
    obtain ⟨b,p,_,n⟩ := walk_inv (by intro _ e; cases e) here
    simp only [post] at p
    split at p <;> try contradiction
    next r =>
    cases p
    exact ⟨_,.exec_Lcond_false _ _ _ _ _ _ _ _ _ _ (by rw [ag.reads r]; exact ev) rfl,
      .state stk ok (n rfl) (ag.destroy _).of_get⟩
  | exec_Ljumptable s f sp arg table c rs m n lbl c' rs₁ ha hn hf hrs =>
    subst hrs
    cases h with | state stk ok here ag =>
    obtain ⟨b,p,t,_⟩ := walk_inv (by intro _ e; cases e) here
    simp only [post] at p
    split at p <;> try contradiction
    next r =>
    cases p
    obtain ⟨a',h',ag'⟩ := jump ok hf (ag.destroy _) (t lbl (List.mem_of_getElem? hn))
    exact ⟨_,.exec_Ljumptable _ _ _ _ _ _ _ _ n lbl c' _
      (by rw [(ag.reg arg (by simpa using r)).1]; exact ha) hn hf rfl,.state stk ok h' ag'⟩
  | exec_Lreturn s f stk₀ c rs m m₁ free =>
    cases h with | state stk ok here ag =>
    obtain ⟨b,p,_,_⟩ := walk_inv (by intro _ e; cases e) here
    simp only [post] at p
    split at p <;> try contradiction
    next r =>
    have ag' := return_regs ag stk.parent.1 stk.parent.2
    refine ⟨_,.exec_Lreturn _ _ _ _ _ _ m₁ free,.ret stk (given_results _ (ag'.weaken fun q => ?_))⟩
    have := List.all_eq_true.mp r q (all_mregs_complete q)
    by_cases e : is_callee_save q = true
    · simp [e,given]; rfl
    · simpa [e] using this
  | exec_function_internal s f rs m rs₁ m₁ stk₀ al hrs =>
    subst hrs
    cases h with | call stk ok ag =>
    refine ⟨_,.exec_function_internal _ _ _ _ _ m₁ stk₀ al rfl,
      .state (a := start cfg f) stk ok ok
        ((call_regs (expect_args f.fn_sig ag)).destroy _).of_get⟩
  | exec_function_external s ef args result rs₁ rs₂ m t m₁ ha call hrs =>
    subst ha hrs
    cases h with | call stk ok ag =>
    have ag' := expect_args (ef_sig ef) ag
    refine ⟨_,.exec_function_external _ ef _ result _ _ _ t m₁ rfl (by rw [external_args ok ag']; exact call) rfl,
      .ret stk (given_results _ (external_result ok (typed call) ?_))⟩
    intro sl ofs ty
    cases sl <;> first | rfl | exact ag'.slot ..
  | exec_return s f sp rs₀ c rs m =>
    cases h with | ret stk ag =>
    cases stk with | cons same rest saved agp ok here =>
    refine ⟨_,.exec_return _ _ _ _ _ _ _,.state rest ok here (Agree.of_get ⟨fun r n => ?_,ag.slot⟩)⟩
    unfold after at n ⊢
    split
    · next e =>
      rw [if_pos e] at n
      cases ws with | ret _ _ _ _ _ cs _ =>
      cases wq with | ret _ _ _ _ _ cs' _ =>
      rw [cs (.R r) e,cs' (.R r) e]
      exact agp.reg r n
    · next e =>
      rw [if_neg e] at n
      rw [← given_same same] at n ⊢
      exact ag.reg r n

/-- Checked kinds make the physical convention unobservable. -/
theorem program_correct {p : Linear.Program} (wp : wt_program cfg p) (ok : checkProgram cfg p = true)
    (typed : ExternalTyped ext) :
    Smallstep.ForwardSimulation (@Linear.semantics .direct cfg ext p) (@Linear.semantics (passing cfg) cfg ext p) := by
  have F : ∀ b fd, (Genv.globalenv p).find_funct_ptr b = some fd → checkFundef cfg fd = true := by
    intro b fd h
    exact Genv.funct_ptr_prop p (fun fd => checkFundef cfg fd = true)
      (fun id fd m => List.all_eq_true.mp ok _ m) h
  refine Smallstep.forward_simulation_step (L₁ := @Linear.semantics .direct cfg ext p)
    (L₂ := @Linear.semantics (passing cfg) cfg ext p) (fun _ => rfl)
    (fun s q => Match cfg s q ∧ wt_state cfg s ∧ wt_state cfg q) ?_ ?_ ?_
  · intro s init
    have w := initial_state wp init
    cases init with | initial_state_intro b f m₀ hm hs hf hsig =>
    refine ⟨_,.initial_state_intro b f m₀ hm hs hf hsig,.call (.nil ?_) (F b f hf) .refl_init,w,w⟩
    rw [hsig]
    exact sameResults_iff.mpr ⟨rfl,rfl,.rfl,rfl⟩
  · rintro s q n ⟨m,_,_⟩ fin
    cases fin with | final_state_intro rs m n res =>
    cases m with | ret stk ag =>
    cases stk with | nil same =>
    refine .final_state_intro _ _ n ?_
    have k : given cfg signature_main .R0 = .any := by
      have : Asmexpand.resultCopies cfg signature_main = [] := by
        unfold Asmexpand.resultCopies; split <;> rfl
      simp [given,physical,this,loc_result,regs_of_rpair,Flat.border]
      rfl
    have : loc_result cfg signature_main = .One .R0 := rfl
    rw [this] at res ⊢
    rw [given_same same] at ag
    exact (ag.reg .R0 (by rw [k]; exact nofun)).1.trans res
  · rintro s _ s' ⟨t,st,rfl⟩ q ⟨m,ws,wq⟩
    obtain ⟨q',st',m'⟩ := step typed F st m ws wq
    exact ⟨q',⟨t,st',rfl⟩,m',@step_preserved cfg .direct ext typed p wp _ _ _ st ws,
      @step_preserved cfg (passing cfg) ext typed p wp _ _ _ st' wq⟩

end LCC.ARM.Kinds
