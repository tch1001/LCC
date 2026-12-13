/-
  A partial executable checker for statements and whole programs. Its
  correctness theorem characterizes all four forms of Csem behavior.
-/
import LCC.Cfrontend.C2CPost

namespace LCC.Cfrontend.C2CProof
open Csem Ctypes Csyntax Cop

def evalDiscard (ge : genv) (e : env) (m : Mem) (a : expr) : Option Mem :=
  match a with
  | .Eassign l x ty => evalAssign ge e m l x ty
  | .Eassignop op l a res ty => evalUpdate ge e m op l a res ty
  | .Epostincr id l ty => evalPost ge e m id l ty
  | _ => do
    let _ ← evalPure ge e m a
    return m

/-- The continuation represented by an outcome depends on the surrounding
    sequence, except when a return escapes the function. -/
inductive Outcome where
  | normal (m : Mem)
  | broken (m : Mem)
  | returned (v : Val) (m : Mem)

def Outcome.resume (f : function) (k : cont) (e : env) : Outcome → state
  | .normal m => .State f .Sskip k e m
  | .broken m => .State f .Sbreak k e m
  | .returned v m => .Returnstate v (call_cont k) m

private theorem default_size (sl : labeled_statements) :
    sizeOf (select_switch_default sl) ≤ sizeOf sl := by
  cases h : sl with
  | LSnil => exact Nat.le_refl _
  | LScons key s tail =>
    cases key with
    | none => exact Nat.le_refl _
    | some n =>
      have ih := default_size tail
      simp only [select_switch_default]
      simp_wf
      omega
termination_by sl
decreasing_by subst sl; simp_wf; omega

private theorem case_size (n : Int) (sl found : labeled_statements)
    (h : select_switch_case n sl = some found) : sizeOf found ≤ sizeOf sl := by
  cases heq : sl <;> rw [heq] at h
  case LSnil => contradiction
  case LScons key s tail =>
    cases key with
    | none =>
      have ih := case_size n tail found h
      simp_wf
      omega
    | some k =>
      simp only [select_switch_case] at h
      split at h
      · cases h; exact Nat.le_refl _
      · have ih := case_size n tail found h
        simp_wf
        omega
termination_by sl
decreasing_by all_goals subst sl; simp_wf; omega

private theorem sequence_size (sl : labeled_statements) :
    sizeOf (seq_of_labeled_statement sl) ≤ sizeOf sl := by
  cases heq : sl with
  | LSnil => exact Nat.le_refl _
  | LScons key s tail =>
    have ih := sequence_size tail
    simp only [seq_of_labeled_statement]
    simp_wf
    omega
termination_by sl
decreasing_by subst sl; simp_wf; omega

private theorem switch_size (a : expr) (n : Int) (sl : labeled_statements) :
    sizeOf (seq_of_labeled_statement (select_switch n sl)) <
      sizeOf (statement.Sswitch a sl) := by
  have le : sizeOf (select_switch n sl) ≤ sizeOf sl := by
    unfold select_switch
    split
    · exact case_size _ _ _ (by assumption)
    · exact default_size _
  have seq := sequence_size (select_switch n sl)
  simp_wf
  omega

def finishSwitch : Outcome → Outcome
  | .broken m => .normal m
  | other => other

def evalStmt (ge : genv) (f : function) (e : env) (m : Mem) :
    statement → Option Outcome
  | .Sskip => some (.normal m)
  | .Sdo a => do return .normal (← evalDiscard ge e m a)
  | .Ssequence a b => do
    match ← evalStmt ge f e m a with
    | .normal m' => evalStmt ge f e m' b
    | out => some out
  | .Sifthenelse a yes no => do
    let v ← evalPure ge e m a
    let b ← bool_val v (typeof a) m
    if b then evalStmt ge f e m yes else evalStmt ge f e m no
  | .Sbreak => some (.broken m)
  | .Sswitch a sl => do
    let v ← evalPure ge e m a
    let n ← sem_switch_arg v (typeof a)
    let out ← evalStmt ge f e m (seq_of_labeled_statement (select_switch n sl))
    return finishSwitch out
  | .Sreturn (some a) => do
    let v ← evalPure ge e m a
    let w ← sem_cast v (typeof a) f.fn_return m
    let m' ← Mem.free_list m (blocks_of_env ge e)
    return .returned w m'
  | _ => none
termination_by s => sizeOf s
decreasing_by
  all_goals first | exact switch_size _ _ _ | simp_wf; omega

variable [ExternalCalls] {ge : genv} {f : function} {k : cont} {e : env} {m : Mem}
  {r : Int32} {a : expr} {s : statement} {s' : state} {v : Val} {ty : Ctypes.type}

theorem Exits.of_statement (hs : sstep ge (.State f s k e m) E0 s')
    (hdet : ∀ t z, sstep ge (.State f s k e m) t z → t = E0 ∧ z = s')
    (h : Exits ge r s') : Exits ge r (.State f s k e m) := by
  refine unique_step (.inr hs) (by intro x hx; cases hx) ?_ h
  intro t z hz
  rcases hz with hz | hz
  · cases hz
  · exact hdet t z hz

theorem Exits.value (hs : sstep ge (.ExprState f (.Eval v ty) k e m) E0 s')
    (hdet : ∀ t z, sstep ge (.ExprState f (.Eval v ty) k e m) t z → t = E0 ∧ z = s')
    (h : Exits ge r s') : Exits ge r (.ExprState f (.Eval v ty) k e m) := by
  refine unique_step (.inr hs) (by intro x hx; cases hx) ?_ h
  intro t z hz
  rcases hz with hz | hz
  · have := Cexec.estep_not_val ge hz
    contradiction
  · exact hdet t z hz

theorem evalDiscard_exits {m' : Mem} (h : evalDiscard ge e m a = some m')
    (next : Exits ge r (.State f .Sskip k e m')) :
    Exits ge r (.ExprState f a (.Kdo k) e m) := by
  have val_exit : ∀ v ty, Exits ge r (.ExprState f (.Eval v ty) (.Kdo k) e m') := by
    intro v ty
    refine Exits.value (.step_do_2 ..) ?_ next
    intro t z hs
    cases hs
    exact ⟨rfl, rfl⟩
  unfold evalDiscard at h
  split at h
  · obtain ⟨w, hw⟩ := evalAssign_inv h
    exact hw.exits (val_exit _ _)
  · exact update_exits h (fun _ => val_exit _ _)
  · exact post_exits h (fun _ => val_exit _ _)
  · simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨v, hv, rfl⟩ := h
    exact evalPure_exits hv (val_exit _ _)

theorem evalStmt_exits {s : statement} {m : Mem} {out : Outcome} {k : cont}
    (h : evalStmt ge f e m s = some out)
    (next : Exits ge r (out.resume f k e)) : Exits ge r (.State f s k e m) := by
  cases heq : s <;> rw [heq] at h
  all_goals try
    simp only [evalStmt, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  all_goals try contradiction
  case Sskip => subst out; exact next
  case Sbreak => subst out; exact next
  case Sdo a =>
    obtain ⟨_, hd, rfl⟩ := h
    refine Exits.of_statement (.step_do_1 ..) ?_ (evalDiscard_exits hd next)
    intro t z hs
    cases hs <;> simp_all
  case Ssequence a b =>
    obtain ⟨oa, ha, hb⟩ := h
    refine Exits.of_statement (.step_seq ..) ?_ (evalStmt_exits (k := .Kseq b k) ha ?_)
    · intro t z hs
      cases hs <;> simp_all
    cases oa with
    | returned w m' =>
      cases hb
      exact next
    | broken m' =>
      cases hb
      refine Exits.of_statement (.step_break_seq ..) ?_ next
      intro t z hs
      cases hs <;> simp_all
    | normal m' =>
      refine Exits.of_statement (.step_skip_seq ..) ?_ (evalStmt_exits hb next)
      intro t z hs
      cases hs <;> simp_all [is_call_cont]
  case Sifthenelse a yes no =>
    obtain ⟨v, hv, b, hb, hbranch⟩ := h
    refine Exits.of_statement (.step_ifthenelse_1 ..) ?_ (evalPure_exits hv ?_)
    · intro t z hs
      cases hs <;> simp_all
    refine Exits.value (.step_ifthenelse_2 _ _ _ _ _ _ _ _ _ hb) ?_ ?_
    · intro t z hs
      cases hs <;> simp_all
    cases b <;> exact evalStmt_exits hbranch next
  case Sswitch a sl =>
    obtain ⟨v, hv, n, hn, out', hs, rfl⟩ := h
    refine Exits.of_statement (.step_switch ..) ?_ (evalPure_exits hv ?_)
    · intro t z hx
      cases hx <;> simp_all
    refine Exits.value (.step_expr_switch _ _ _ _ _ _ _ _ hn) ?_
      (evalStmt_exits (k := .Kswitch2 k) hs ?_)
    · intro t z hx
      cases hx <;> simp_all
    cases out' with
    | returned => exact next
    | normal =>
      refine Exits.of_statement (.step_skip_break_switch _ _ _ _ _ (.inl rfl)) ?_ next
      intro t z hx
      cases hx <;> simp_all [is_call_cont]
    | broken =>
      refine Exits.of_statement (.step_skip_break_switch _ _ _ _ _ (.inr rfl)) ?_ next
      intro t z hx
      cases hx <;> simp_all
  case Sreturn res =>
    cases res <;> simp only [evalStmt, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    · contradiction
    obtain ⟨v, hv, w, hw, m', hm, rfl⟩ := h
    refine Exits.of_statement (.step_return_1 ..) ?_ (evalPure_exits hv ?_)
    · intro t z hs
      cases hs <;> simp_all
    refine Exits.value (.step_return_2 _ _ _ _ _ _ _ _ hw hm) ?_ next
    intro t z hs
    cases hs <;> simp_all
termination_by s
decreasing_by
  all_goals subst s
  all_goals first | exact switch_size _ _ _ | simp_wf; omega


def evalEntry (ge : genv) (m : Mem) (f : function) : Option Int32 :=
  if f.fn_params = [] ∧ (var_names f.fn_vars).Nodup then
    let (e, m') := Cexec.do_alloc_variables ge empty_env m f.fn_vars
    match evalStmt ge f e m' f.fn_body with
    | some (.returned (.Vint r) _) => some r
    | _ => none
  else none

/-- Check global initialization, entry point, ABI and the executed path.
    Cexec's entry-point search is the one used by the interpreter. -/
def evalTarget (p : Csyntax.program) : Option Int32 :=
  match Cexec.do_initial_state p with
  | some (ge, .Callstate (.Internal f) _ _ m) => evalEntry ge m f
  | _ => none

omit [ExternalCalls] in
private theorem norepet {l : List Ident} (h : l.Nodup) : ListNorepet l := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp h
    exact .cons hn (ih ht)

/-- Entering an internal main with no parameters allocates its frame
    deterministically. Any body proof in that frame suffices. -/
theorem Exits.internal (hparams : f.fn_params = []) (hnodup : (var_names f.fn_vars).Nodup)
    (hbody : Exits ge r (.State f f.fn_body .Kstop
      (Cexec.do_alloc_variables ge empty_env m f.fn_vars).1
      (Cexec.do_alloc_variables ge empty_env m f.fn_vars).2)) :
    Exits ge r (.Callstate (.Internal f) [] .Kstop m) := by
  have halloc := Cexec.do_alloc_variables_sound ge f.fn_vars empty_env m
  generalize Cexec.do_alloc_variables ge empty_env m f.fn_vars = p at hbody halloc
  rcases p with ⟨e', m'⟩
  dsimp only at hbody halloc
  have nodup : ListNorepet (var_names f.fn_params ++ var_names f.fn_vars) := by
    rw [hparams]
    exact norepet hnodup
  have alloc : alloc_variables ge empty_env m (f.fn_params ++ f.fn_vars) e' m' := by
    rw [hparams]
    exact halloc
  have bind : bind_parameters ge e' m' f.fn_params [] m' := by
    rw [hparams]
    constructor
  have start := sstep.step_internal_function _ _ .Kstop _ _ _ _ nodup alloc bind
  refine Exits.unique_step (.inr start) (by intro x hx; cases hx) ?_
    hbody
  intro t z hz
  rcases hz with hz | hz
  · cases hz
  cases hz with
  | step_internal_function _ _ _ _ _ _ _ _ ha hb =>
    rw [hparams] at hb
    cases hb
    have heq := (Cexec.do_alloc_variables_complete ge ha).symm.trans
      (Cexec.do_alloc_variables_complete ge alloc)
    cases heq
    exact ⟨rfl, rfl⟩

theorem evalEntry_exits (h : evalEntry ge m f = some r) :
    Exits ge r (.Callstate (.Internal f) [] .Kstop m) := by
  unfold evalEntry at h
  split at h
  case isFalse => contradiction
  rename_i hp
  obtain ⟨hparams, hnodup⟩ := hp
  refine Exits.internal hparams hnodup ?_
  generalize Cexec.do_alloc_variables ge empty_env m f.fn_vars = p at h ⊢
  rcases p with ⟨e', m'⟩
  dsimp only at h ⊢
  split at h
  case h_2 => contradiction
  next result m'' hbody =>
    cases h
    exact evalStmt_exits (k := .Kstop) hbody (.done _)

theorem evalTarget_sound {p : Csyntax.program} (h : evalTarget p = some r) :
    ∀ beh, ProgramBehaves (semantics p) beh ↔ beh = .Terminates E0 r := by
  unfold evalTarget Cexec.do_initial_state at h
  simp only [bind] at h
  cases hm : Genv.init_mem (program_of_program p) <;> simp [hm] at h
  cases hb : Genv.find_symbol (globalenv p).genv_genv p.prog_main <;> simp [hb] at h
  rename_i b
  cases hf : Genv.find_funct_ptr (globalenv p).genv_genv b <;> simp [hf] at h
  rename_i fd
  by_cases htype : type_of_fundef fd = .Tfunction [] type_int32s cc_default
  case neg => simp [htype] at h
  cases fd <;> simp [htype] at h
  exact Exits.program (.initial_state_intro b _ _ hm hb hf htype) (evalEntry_exits h)

end LCC.Cfrontend.C2CProof
