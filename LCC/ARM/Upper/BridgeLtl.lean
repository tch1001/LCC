/- The two semantics of LTL. The programs are the same, and a run above is a
   run below, with the memories and environments of the backend. -/
import LCC.ARM.Upper.Bridge
import LCC.ARM.Upper.LTL

namespace LCC.ARM.Upper.Bridge

variable [Conf]
set_option linter.unusedSectionVars false

theorem builtin_arg_mem {se : Senv.T} {symbols : Symbols} (same : ∀ id, symbols id = se.find_symbol id)
    {A : Type} {e : A → Val} {sp : Val} {m : Mem} {a : BuiltinArg A} {v : Val}
    (h : EvalBuiltinArg se e sp m a v) :
    eval_builtin_arg Conf.cfg symbols e sp (mem m) a = some v := by
  have adr (id ofs) : symbol_address symbols id ofs = Senv.symbol_address se id ofs := by
    unfold symbol_address Senv.symbol_address
    rw [same]
    rfl
  induction h with
  | eval_BA_loadstack c ofs v h => exact loadv_mem h
  | eval_BA_loadglobal c id ofs v h => exact (congrArg _ (adr id ofs)).trans (loadv_mem h)
  | eval_BA_addrglobal id ofs => exact congrArg some (adr id ofs)
  | eval_BA_splitlong hi lo vhi vlo _ _ ih₁ ih₂ => simp only [eval_builtin_arg, ih₁, ih₂]; rfl
  | eval_BA_addptr a b va vb _ _ ih₁ ih₂ => simp only [eval_builtin_arg, ih₁, ih₂]; rfl
  | _ => rfl

theorem builtin_args_mem {se : Senv.T} {symbols : Symbols} (same : ∀ id, symbols id = se.find_symbol id)
    {A : Type} {e : A → Val} {sp : Val} {m : Mem} {al : List (BuiltinArg A)} {vl : List Val}
    (h : EvalBuiltinArgs se e sp m al vl) :
    al.mapM (eval_builtin_arg Conf.cfg symbols e sp (mem m)) = some vl := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp only [List.mapM_cons, builtin_arg_mem same h, ih]; rfl

theorem list_nth {A : Type} {l : List A} {n : Int32} {x : A} (h : list_nth_z l (I32.unsigned n) = some x) :
    l[n.toNat]? = some x := by
  suffices aux : ∀ (l : List A) (k : Nat), list_nth_z l k = l[k]? from (aux l n.toNat).symm.trans h
  intro l
  induction l with
  | nil => intro k; rfl
  | cons a l ih =>
    intro k
    cases k with
    | zero => rfl
    | succ k =>
      rw [List.getElem?_cons_succ, ← ih k, list_nth_z, if_neg (by omega)]
      congr 1
      omega

namespace Ltl

def state : LTL.State → ARM.LTL.State
  | .State s f sp pc ls m => .State s f sp pc ls (mem m)
  | .Block s f sp bb ls m => .Block s f sp bb ls (mem m)
  | .Callstate s f ls m => .Callstate s f ls (mem m)
  | .Returnstate s ls m => .Returnstate s ls (mem m)

theorem find_function_eq (ge : LTL.genv) (ros : Sum mreg Ident) (rs : ARM.LTL.locset) :
    ARM.LTL.find_function (env ge) ros rs = LTL.find_function ge ros rs := by
  unfold ARM.LTL.find_function ARM.Genv.find_callee callee_block LTL.find_function
  cases ros with
  | inr id =>
    show (Genv.find_symbol ge id).bind (env ge).find_funct_ptr =
      match Genv.find_symbol ge id with | none => none | some b => Genv.find_funct_ptr ge b
    cases Genv.find_symbol ge id with
    | none => rfl
    | some b => exact find_funct_ptr_eq ge b
  | inl r =>
    show _ = Genv.find_funct ge (rs (.R r))
    unfold Genv.find_funct
    cases h : rs (.R r) <;> simp only [h] <;> try rfl
    next b ofs =>
    by_cases z : ofs = POfs.zero
    · rw [if_pos z, if_pos (by rw [z]; rfl)]
      exact find_funct_ptr_eq ge b
    · rw [if_neg z, if_neg (fun e => z (I32.same_if_eq _ _ e))]
      rfl

variable [ExternalCalls] {C : ARM.Calls}

theorem step (A : Agree C) (ge : LTL.genv) {s s' : LTL.State} {t : Trace} (h : LTL.Step ge s t s') :
    ARM.LTL.Step Conf.cfg (ARM.Events.external_call Conf.cfg C) (env ge) (state s) t (state s') := by
  have valid (m : Mem) : LCC.Mem.valid_pointer (mem m) = Mem.valid_pointer m := valid_pointer_eq m
  cases h with
  | exec_start_block s f sp pc rs m bb h => exact .start_block _ _ _ _ _ _ _ h
  | exec_Lop s f sp op args res bb rs m v rs' h e =>
    subst e
    exact .Lop _ _ _ _ _ _ _ _ _ _ (by rw [valid]; exact h)
  | exec_Lload s f sp chunk addr args dst bb rs m a v rs' h l e =>
    subst e
    exact .Lload _ _ _ _ _ _ _ _ _ _ _ _ h (loadv_mem l)
  | exec_Lgetstack s f sp sl ofs ty dst bb rs m rs' e => subst e; exact .Lgetstack ..
  | exec_Lsetstack s f sp src sl ofs ty bb rs m rs' e => subst e; exact .Lsetstack ..
  | exec_Lstore s f sp chunk addr args src bb rs m a rs' m' h l e =>
    subst e
    exact .Lstore _ _ _ _ _ _ _ _ _ _ _ _ h (storev_mem l)
  | exec_Lcall s f sp sig ros bb rs m fd h e =>
    subst e
    exact .Lcall _ _ _ _ _ _ _ _ ((find_function_eq ..).trans h)
  | exec_Ltailcall s f stk sig ros bb rs m fd rs' m' e h e' g =>
    subst e e'
    exact .Ltailcall _ _ _ _ _ _ _ _ _ ((find_function_eq ..).trans h) (free_mem g)
  | exec_Lbuiltin s f sp ef args res bb rs m vargs t vres rs' m' h g e =>
    subst e
    exact .Lbuiltin _ _ _ _ _ _ _ _ _ _ _ _ _ (builtin_args_mem (fun _ => rfl) h)
      (external_call_mem A (same_symbols ge) g)
  | exec_Lbranch => exact .Lbranch ..
  | exec_Lcond s f sp cond args pc₁ pc₂ bb rs b pc rs' m h e e' =>
    subst e e'
    exact .Lcond _ _ _ _ _ _ _ _ _ _ _ (by rw [valid]; exact h)
  | exec_Ljumptable s f sp arg table bb rs m n pc rs' h g e =>
    subst e
    exact .Ljumptable _ _ _ _ _ _ _ _ _ _ h (list_nth g)
  | exec_Lreturn s f stk bb rs m m' g => exact .Lreturn _ _ _ _ _ _ _ (free_mem g)
  | exec_function_internal s f rs m m' stk rs' g e =>
    subst e
    exact .function_internal _ _ _ _ _ _ (alloc_mem g)
  | exec_function_external s ef t args v rs m rs' m' e g e' =>
    subst e e'
    exact .function_external _ _ _ _ _ _ _ (external_call_mem A (same_symbols ge) g)
  | exec_return => exact .return ..

theorem forward (A : Agree C) (p : LTL.program) :
    LCC.Smallstep.ForwardSimulation (adapt (LTL.semantics p) (Adapter.symbols p))
      (ARM.LTL.semantics Conf.cfg (ARM.Events.external_call Conf.cfg C) p) := by
  apply LCC.Smallstep.forward_simulation_step (L₁ := adapt (LTL.semantics p) (Adapter.symbols p))
    (L₂ := ARM.LTL.semantics Conf.cfg (ARM.Events.external_call Conf.cfg C) p) (fun _ => rfl)
    (fun s s' => s' = state s)
  · rintro _ ⟨b, f, m, hm, hs, hf, sig⟩
    refine ⟨_, .intro b f (mem m) ((init_mem_eq p).trans (congrArg _ hm)) ?_ ?_ sig, rfl⟩
    · rw [← globalenv_eq]; exact hs
    · rw [← globalenv_eq]; exact (find_funct_ptr_eq ..).trans hf
  · rintro s _ _ rfl h
    cases h
    next h => exact .intro _ _ _ h
  · rintro s _ s' ⟨t, h, rfl⟩ _ rfl
    refine ⟨_, ⟨t, ?_, rfl⟩, rfl⟩
    show ARM.LTL.Step _ _ (ARM.Genv.globalenv p) _ _ _
    rw [← globalenv_eq]
    exact step A _ h

end Ltl
end LCC.ARM.Upper.Bridge
