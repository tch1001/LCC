/- Semantic correctness for every accepted PowerPC integer leaf. -/
import LCC.PowerPC.Leaf

namespace LCC.PowerPC.Leaf

open Asm Asmgen

theorem unary_correct (rs : Regset) (d : GPR) (op : Cminor.UnaryOperation)
    (i : Instruction) (h : unary d op = some i) :
    ∃ v, Cminor.eval_unop op (.Vint (rs d)) = some (.Vint v) ∧ exec rs i = set rs d v := by
  cases op <;> simp only [unary, reduceCtorEq, Option.some.injEq] at h
  all_goals first | contradiction | subst i
  all_goals refine ⟨_, rfl, ?_⟩
  case Ocast8unsigned | Ocast16unsigned => rw [I32.zero_ext_and]; rfl
  case Onegint => exact congrArg (set rs d) (I32.sub_zero_r _)
  case Onotint => simp only [exec, evalX, I32.or_idem]
  all_goals rfl

theorem binary_correct (m : Mem) (rs : Regset) (d r : GPR) (op : Cminor.BinaryOperation)
    (i : Instruction) (h : binary d r op = some i) :
    ∃ v, Cminor.eval_binop op (.Vint (rs d)) (.Vint (rs r)) m = some (.Vint v) ∧
      exec rs i = set rs d v := by
  cases op <;> simp only [binary, transl_binary, reduceCtorEq, Option.some.injEq] at h
  all_goals first | contradiction | (subst i; exact ⟨_, rfl, rfl⟩)

def Agrees (ρ : Bindings) (e : Cminor.env) (rs : Regset) (free : List GPR) : Prop :=
  ∀ id r, ρ id = some r → r ∉ free ∧ PTree.get id e = some (.Vint (rs r))

def Preserves (rs rs' : Regset) (free : List GPR) : Prop :=
  ∀ r, r ∉ free → rs' r = rs r

private theorem Agrees.after_left {ρ : Bindings} {e : Cminor.env} {rs rs' : Regset}
    {d : GPR} {free : List GPR} (h : Agrees ρ e rs (d :: free))
    (hp : Preserves rs rs' (d :: free)) : Agrees ρ e rs' free := by
  intro id r hr
  obtain ⟨no, he⟩ := h id r hr
  rw [hp r no]
  exact ⟨fun mem => no (List.mem_cons_of_mem d mem), he⟩

private theorem Preserves.write {rs rs' : Regset} {d : GPR} {free : List GPR}
    (h : Preserves rs rs' (d :: free)) (v : Int32) : Preserves rs (set rs' d v) (d :: free) := by
  intro r hr
  rw [get_other (fun e => hr (List.mem_cons.mpr (.inl e))), h r hr]

private theorem Preserves.right {rs rs' rs'' : Regset} {d : GPR} {free : List GPR}
    (h : Preserves rs rs' (d :: free)) (h' : Preserves rs' rs'' free) :
    Preserves rs rs'' (d :: free) := by
  intro r hr
  rw [h' r (fun mem => hr (List.mem_cons_of_mem d mem)), h r hr]

/-- The stronger expression invariant preserves every register outside the
    temporary pool and constructs the actual relational Cminor evaluation. -/
theorem compileExpr_correct (ge : Cminor.genv) (sp : Val) (e : Cminor.env) (m : Mem)
    (ρ : Bindings) (expr : Cminor.Expr) (d : GPR) (free : List GPR) (rs : Regset) (code : Code)
    (ha : Agrees ρ e rs (d :: free)) (hn : (d :: free).Nodup)
    (hc : compileExpr ρ d free expr = some code) :
    Cminor.EvalExpr ge sp e m expr (.Vint (run code rs d)) ∧
    Preserves rs (run code rs) (d :: free) := by
  induction expr generalizing d free rs code with
  | Evar id =>
    simp only [compileExpr, Option.map_eq_some_iff] at hc
    obtain ⟨r, hr, rfl⟩ := hc
    simp only [run_cons, run_nil, exec_mr, get_set]
    exact ⟨.eval_Evar (ha _ _ hr).2, Preserves.write (fun _ _ => rfl) _⟩
  | Econst c =>
    cases c <;> simp only [compileExpr, reduceCtorEq, Option.some.injEq] at hc
    all_goals try contradiction
    subst code
    simp only [loadimm_correct, get_set]
    exact ⟨.eval_Econst rfl, Preserves.write (fun _ _ => rfl) _⟩
  | Eunop op a ih =>
    simp only [compileExpr, bind, Option.bind_eq_some_iff, pure,
      Option.some.injEq] at hc
    obtain ⟨i, hi, ca, hca, rfl⟩ := hc
    obtain ⟨he, hp⟩ := ih d free rs ca ha hn hca
    obtain ⟨v, hv, hi'⟩ := unary_correct (run ca rs) d op i hi
    simp only [run_append, run_cons, run_nil, hi', get_set]
    exact ⟨.eval_Eunop he hv, hp.write _⟩
  | Ebinop op a b ihl ihr =>
    cases free with
    | nil => simp [compileExpr] at hc
    | cons r rest =>
      simp only [compileExpr, bind, Option.bind_eq_some_iff, pure,
        Option.some.injEq] at hc
      obtain ⟨i, hi, ca, hca, cb, hcb, rfl⟩ := hc
      obtain ⟨hl, hpl⟩ := ihl d _ rs ca ha hn hca
      obtain ⟨hr, hpr⟩ := ihr r rest _ cb (ha.after_left hpl) (List.nodup_cons.mp hn).2 hcb
      obtain ⟨v, hv, hi'⟩ := binary_correct m (run cb (run ca rs)) d r op i hi
      rw [hpr d (List.nodup_cons.mp hn).1] at hv
      simp only [run_append, run_cons, run_nil, hi', get_set]
      exact ⟨.eval_Ebinop hl hr hv, (hpl.right hpr).write _⟩
  | Eload => simp [compileExpr] at hc

theorem bindParams_agree (ids : List Ident) (regs free : List GPR) (rs : Regset)
    (hn : (regs ++ free).Nodup) :
    Agrees (bindParams ids regs) (Cminor.set_params (inputs rs regs) ids) rs free := by
  induction ids generalizing regs with
  | nil => intro id r h; contradiction
  | cons name ids ih =>
    cases regs with
    | nil => intro id r h; contradiction
    | cons a regs =>
      intro id r h
      simp only [bindParams] at h
      simp only [inputs, List.map_cons, Cminor.set_params]
      have hn' := List.nodup_cons.mp hn
      split at h
      next eq =>
        subst id
        cases h
        exact ⟨fun mem => hn'.1 (List.mem_append.mpr (.inr mem)), PTree.gss ..⟩
      next ne =>
        rw [PTree.gso _ _ _ _ ne]
        exact ih regs hn'.2 id r h

private theorem inputs_typed (rs : Regset) (regs : List GPR) :
    Val.has_argtype_list (inputs rs regs) (List.replicate regs.length .Xint) := by
  induction regs with
  | nil => exact .nil
  | cons r regs ih => exact .cons (by trivial) ih

theorem abi (c : Config) (f : Cminor.Function) (h : supported f) :
    loc_arguments c f.fn_sig =
      ((int_param_regs.take f.fn_params.length).map fun r => .One (.R r)) ∧
    args f = ((int_param_regs.take f.fn_params.length).map fun r => BitVec.ofNat 5 (regno r)) ∧
    loc_result f.fn_sig = .One .R3 := by
  rw [h.1]
  unfold args
  have le := h.2.1
  generalize f.fn_params.length = n at *
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
  rcases this with e|e|e|e|e|e|e|e|e <;> subst n <;> exact ⟨rfl,rfl,rfl⟩

theorem returnExpr_correct [ExternalCalls] {ge : Cminor.genv} {f : Cminor.Function} {sp : Val}
    {e : Cminor.env} {m : Mem} {expr : Cminor.Expr} {v : Val} (s : Cminor.Stmt)
    (hs : returnExpr s = some expr) (he : Cminor.EvalExpr ge sp e m expr v) :
    Cminor.ExecStmt ge f sp e m s E0 e m (.Out_return (some v)) := by
  induction s with
  | Sreturn result =>
    change result = some expr at hs
    subst result
    exact .exec_Sreturn_some _ _ _ _ _ _ he
  | Sseq first second ih₁ ih₂ =>
    simp only [returnExpr] at hs
    split at hs
    next =>
      exact .exec_Sseq_continue _ _ _ _ _ _ E0 _ _ _ E0 _ _ _ (.exec_Sskip ..) (ih₂ hs) rfl
    next => exact .exec_Sseq_stop _ _ _ _ _ _ _ _ _ _ (ih₁ hs) (by intro h; cases h)
  | _ => contradiction

theorem run_finish (rs : Regset) (d : GPR) : run (finish d) rs = set rs 3 (rs d) := by
  unfold finish
  split
  next h =>
    subst d
    funext r
    by_cases hr : r = 3
    · subst r; simp
    · exact (get_other hr rs _).symm
  next => simp

/-- Execution of any accepted leaf from arbitrary incoming register contents
    conserves all non-work registers and produces a result of a silent Cminor
    call with the incoming integer arguments. No expression evaluation or
    existence of a successful call is assumed. -/
theorem compile_correct [ExternalCalls] (ge : Cminor.genv) (m : Mem)
    (f : Cminor.Function) (rs : Regset) (code : Code) (hc : compile f = some code) :
    supported f ∧ Preserves rs (run code rs) workRegs ∧
    ∃ m', Cminor.EvalFuncall ge m (.Internal f) (inputs rs (args f)) E0 m'
      (.Vint (run code rs 3)) := by
  unfold compile at hc
  split at hc
  next h =>
    split at hc
    next expr d free hbody hs =>
      simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hc
      obtain ⟨p, hp, rfl⟩ := hc
      have hw : args f ++ (d :: free) = workRegs := by
        rw [← hs]
        exact List.take_append_drop _ _
      have hn : (args f ++ (d :: free)).Nodup := by rw [hw]; decide
      have ha := bindParams_agree f.fn_params _ _ rs hn
      obtain ⟨m₁, b, hm⟩ : ∃ m₁ b, Mem.alloc m 0 f.fn_stackspace = (m₁,b) :=
        ⟨(Mem.alloc m 0 f.fn_stackspace).1, (Mem.alloc m 0 f.fn_stackspace).2, rfl⟩
      obtain ⟨he, hpres⟩ := compileExpr_correct ge (.Vptr b POfs.zero) _ m₁ _ expr d free rs p
        ha (List.nodup_append.mp hn).2.1 hp
      simp only [run_append, run_finish, get_set]
      refine ⟨h, ?_, ?_⟩
      · intro r hr
        have ne : r ≠ 3 := by intro eq; subst r; exact hr (by decide)
        rw [get_other ne]
        apply hpres
        intro mem
        exact hr (hw ▸ List.mem_append.mpr (.inr mem))
      · obtain ⟨m₂, hf⟩ := Mem.range_perm_free m₁ b 0 f.fn_stackspace (by
          rw [h.2.2.2]
          intro ofs ho
          omega)
        have ht : Val.has_argtype_list (inputs rs (args f)) f.fn_sig.sig_args := by
          have len : (args f).length = f.fn_params.length := by
            simp only [args, List.length_take]
            have := h.2.1
            rw [show workRegs.length = 10 by rfl]
            omega
          have ht' := inputs_typed rs (args f)
          rw [len] at ht'
          rw [h.1]
          exact ht'
        let e := Cminor.set_params (inputs rs (args f)) f.fn_params
        refine ⟨m₂, .eval_funcall_internal m f _ m₁ b e E0 e m₁
          (.Out_return (some (.Vint (run p rs d)))) _ m₂ ht hm ?_ ?_ rfl hf⟩
        · rw [h.2.2.1]; rfl
        · exact returnExpr_correct _ hbody he
    next => contradiction
  next => contradiction

end LCC.PowerPC.Leaf
