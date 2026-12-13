/-
  Word compiler correctness directly against the target-indexed Cminor
  evaluator. The argument and return steps do not use any external calls.
-/
import LCC.PowerPC.Encodingproof
import LCC.Target.CminorRun
import LCC.PowerPC.Caller

namespace LCC.PowerPC.Leaf

open Asm Asmgen Target.Cminor Smallstep

private theorem unary_target (t : Target) (d : GPR) (op : Cminor.UnaryOperation)
    (i : Instruction) (x y : Int32) (h : unary d op = some i)
    (he : Cminor.eval_unop op (.Vint x) = some (.Vint y)) :
    eval_unop op (.int x : Target.Value t) = some (.int y) := by
  cases op <;> simp only [unary, reduceCtorEq] at h
  all_goals first | contradiction | (cases he; rfl)

private theorem binary_target (t : Target) (d r : GPR) (op : Cminor.BinaryOperation)
    (i : Instruction) (x y z : Int32) (m : Mem) (h : binary d r op = some i)
    (he : Cminor.eval_binop op (.Vint x) (.Vint y) m = some (.Vint z)) :
    eval_binop op (.int x : Target.Value t) (.int y) ⟨m⟩ = some (.int z) := by
  cases op <;> simp only [binary, reduceCtorEq] at h
  all_goals first | contradiction | (cases he; rfl)

/-- Register evaluation computes exactly the target's expression value.
    PowerPC is an immediate instance. No restriction on pointer width is
    needed for the accepted scalar operations. -/
theorem compileExpr_target (t : Target) (ge : Cminor.genv) (sp : Target.Value t)
    (e : Cminor.env) (m : Mem) (ρ : Bindings) (expr : Cminor.Expr) (d : GPR)
    (free : List GPR) (rs : Regset) (code : Code)
    (ha : Agrees ρ e rs (d :: free)) (hn : (d :: free).Nodup)
    (hc : compileExpr ρ d free expr = some code) :
    eval (Genv.find_symbol ge) sp (fun i => (PTree.get i e).bind (readValue t))
      ⟨m⟩ expr = some (.int (run code rs d)) := by
  induction expr generalizing d free rs code with
  | Evar id =>
    simp only [compileExpr, Option.map_eq_some_iff] at hc
    obtain ⟨r, hr, rfl⟩ := hc
    simp only [eval, (ha _ _ hr).2, Option.bind_some, run_cons, run_nil, exec_mr, get_set]
    exact (readValue_iff ..).mpr rfl
  | Econst c =>
    cases c <;> simp only [compileExpr, reduceCtorEq, Option.some.injEq] at hc
    all_goals try contradiction
    subst code
    rw [loadimm_correct, get_set]
    rfl
  | Eunop op a ih =>
    simp only [compileExpr, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hc
    obtain ⟨i, hi, ca, hca, rfl⟩ := hc
    obtain ⟨v, hv, hi'⟩ := unary_correct (run ca rs) d op i hi
    simp only [eval, ih d free rs ca ha hn hca, bind, Option.bind_some,
      run_append, run_cons, run_nil, hi', get_set]
    exact unary_target t d op i _ _ hi hv
  | Ebinop op a b ihl ihr =>
    cases free with
    | nil => simp [compileExpr] at hc
    | cons r rest =>
      simp only [compileExpr, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hc
      obtain ⟨i, hi, ca, hca, cb, hcb, rfl⟩ := hc
      have hpl := (compileExpr_correct ge sp.toVal e m ρ a d _ rs ca ha hn hca).2
      have har := ha.after_left hpl
      have hnr := (List.nodup_cons.mp hn).2
      have hpr := (compileExpr_correct ge sp.toVal e m ρ b r _ _ cb har hnr hcb).2
      obtain ⟨v, hv, hi'⟩ := binary_correct m (run cb (run ca rs)) d r op i hi
      rw [hpr d (List.nodup_cons.mp hn).1] at hv
      simp only [eval, ihl d _ rs ca ha hn hca, ihr r rest _ cb har hnr hcb, bind,
        Option.bind_some, run_append, run_cons, run_nil, hi', get_set]
      exact binary_target t d r op i _ _ _ m hi hv
  | Eload => simp [compileExpr] at hc

abbrev steps (t : Target) (eff : Effects) (ge : Cminor.genv) :=
  Star (fun g s => Completes eff (prepare t g s)) ge

theorem returnExpr_target (t : Target) (eff : Effects) (ge : Cminor.genv)
    (f : Cminor.Function) (sp : Val) (e : Cminor.env) (m m' : Mem) (expr : Cminor.Expr)
    (v : Val) (s : Cminor.Stmt) (k : Cminor.Cont)
    (hs : returnExpr s = some expr) (he : evalIn t ge sp e m expr = some v)
    (hf : popFrame m sp f.fn_stackspace = some m') :
    steps t eff ge (.State f s k sp e m) E0 (.Returnstate v (Cminor.call_cont k) m') := by
  induction s generalizing k with
  | Sreturn result =>
    change result = some expr at hs
    subst result
    refine .step (t₁ := E0) ?_ (.refl _) rfl
    simp only [prepare, he, hf, bind, Option.bind_some]
    exact .silent _
  | Sseq first second ih₁ ih₂ =>
    simp only [returnExpr] at hs
    split at hs
    next =>
      refine .step (s₂ := .State f .Sskip (.Kseq second k) sp e m) (t₁ := E0) ?_ (.step (t₁ := E0) ?_ (ih₂ k hs) rfl) rfl
      · exact .silent _
      · exact .silent _
    next =>
      refine .step (t₁ := E0) ?_ (ih₁ (.Kseq second k) hs) rfl
      exact .silent _
  | _ => contradiction

/-- A frame with zero stack bytes can be allocated and released in every
    memory. Reuse the entry proof for all scalar register-only signatures. -/
theorem call_alloc_target (t : Target) (eff : Effects) (ge : Cminor.genv)
    (f : Cminor.Function) (args : List Val) (k : Cminor.Cont) (m : Mem) (v : Val)
    (hvars : f.fn_vars = []) (hstack : f.fn_stackspace = 0)
    (ht : acceptArgs t args f.fn_sig.sig_args = true)
    (hbody : ∀ b m₁ m₂, Mem.alloc m 0 f.fn_stackspace = (m₁,b) →
      popFrame m₁ (.Vptr b POfs.zero) f.fn_stackspace = some m₂ →
      steps t eff ge (.State f f.fn_body k (.Vptr b POfs.zero)
        (Cminor.set_params args f.fn_params) m₁) E0 (.Returnstate v (Cminor.call_cont k) m₂)) :
    ∃ m', Stores.SameCaller m m' m ∧ steps t eff ge (.Callstate (.Internal f) args k m)
      E0 (.Returnstate v (Cminor.call_cont k) m') := by
  obtain ⟨m₁, b, hm⟩ : ∃ m₁ b, Mem.alloc m 0 f.fn_stackspace = (m₁,b) :=
    ⟨(Mem.alloc m 0 f.fn_stackspace).1, (Mem.alloc m 0 f.fn_stackspace).2, rfl⟩
  obtain ⟨m₂, hf⟩ := Mem.range_perm_free m₁ b 0 f.fn_stackspace (by
    rw [hstack]; intro ofs ho; omega)
  refine ⟨m₂, ?_, .step (t₁ := E0) ?_ (hbody b m₁ m₂ hm ?_) rfl⟩
  · rw [hstack] at hm hf
    exact (Stores.same_alloc hm).free (Mem.fresh_block_alloc _ _ _ _ _ hm) hf
  · simp only [prepare, ht, ↓reduceIte, hm, hvars]
    exact .silent _
  · simpa only [popFrame, ↓reduceIte] using hf

theorem call_target (t : Target) (eff : Effects) (ge : Cminor.genv)
    (f : Cminor.Function) (args : List Val) (k : Cminor.Cont) (m : Mem) (v : Val)
    (hvars : f.fn_vars = []) (hstack : f.fn_stackspace = 0)
    (ht : acceptArgs t args f.fn_sig.sig_args = true)
    (hbody : ∀ b m₁ m₂, popFrame m₁ (.Vptr b POfs.zero) f.fn_stackspace = some m₂ →
      steps t eff ge (.State f f.fn_body k (.Vptr b POfs.zero)
        (Cminor.set_params args f.fn_params) m₁) E0 (.Returnstate v (Cminor.call_cont k) m₂)) :
    ∃ m', Stores.SameCaller m m' m ∧ steps t eff ge (.Callstate (.Internal f) args k m)
      E0 (.Returnstate v (Cminor.call_cont k) m') :=
  call_alloc_target t eff ge f args k m v hvars hstack ht (fun b m₁ m₂ _ => hbody b m₁ m₂)

theorem return_target (t : Target) (eff : Effects) (ge : Cminor.genv)
    (f : Cminor.Function) (args : List Val) (k : Cminor.Cont) (m : Mem) (v : Target.Value t)
    (expr : Cminor.Expr) (hvars : f.fn_vars = []) (hstack : f.fn_stackspace = 0)
    (ht : acceptArgs t args f.fn_sig.sig_args = true)
    (hs : returnExpr f.fn_body = some expr)
    (he : ∀ b mem, eval (Genv.find_symbol ge) (.ptr b 0)
      (fun i => (PTree.get i (Cminor.set_params args f.fn_params)).bind (readValue t))
      ⟨mem⟩ expr = some v) :
    ∃ m', Stores.SameCaller m m' m ∧ steps t eff ge (.Callstate (.Internal f) args k m)
      E0 (.Returnstate v.toVal (Cminor.call_cont k) m') := by
  apply call_target t eff ge f args k m v.toVal hvars hstack ht
  intro b m₁ m₂ hf
  apply returnExpr_target t eff ge f _ _ _ _ _ _ _ k hs _ hf
  have hsp : readValue t (.Vptr b POfs.zero) = some (.ptr b 0) :=
    (readValue_iff ..).mpr (by simp [Target.Value.toVal]; rfl)
  simp only [evalIn, hsp, Option.bind_some, he]
  rfl

private theorem accept_inputs (t : Target) (rs : Regset) (regs : List GPR) :
    acceptArgs t (inputs rs regs) (List.replicate regs.length .Xint) = true := by
  induction regs with
  | nil => rfl
  | cons r regs ih =>
    simp only [List.length_cons, List.replicate_succ, inputs, List.map_cons, acceptArgs,
      (readValue_iff t (.Vint (rs r)) (.int (rs r))).mpr rfl, Option.isSome_some, argType,
      Bool.true_and]
    exact ih

/-- Every accepted function has a finite silent run for the selected
    target and arbitrary external semantics. No architecture-independent
    entry state is assumed, including for the stack block. -/
theorem compile_target (c : Config) (eff : Effects) (ge : Cminor.genv) (m : Mem)
    (f : Cminor.Function) (k : Cminor.Cont) (rs : Regset) (code : Code)
    (hc : compile f = some code) :
    supported f ∧ Preserves rs (run code rs) workRegs ∧
    ∃ m', Stores.SameCaller m m' m ∧ steps c.target eff ge (.Callstate (.Internal f) (inputs rs (args f)) k m)
      E0 (.Returnstate (.Vint (run code rs 3)) (Cminor.call_cont k) m') := by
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
      have hpres := (compileExpr_correct ge .Vundef _ m _ expr d free rs p
        ha (List.nodup_append.mp hn).2.1 hp).2
      simp only [run_append, run_finish, get_set]
      refine ⟨h, ?_, ?_⟩
      · intro r hr
        have ne : r ≠ 3 := by intro eq; subst r; exact hr (by decide)
        rw [get_other ne]
        apply hpres
        intro mem
        exact hr (hw ▸ List.mem_append.mpr (.inr mem))
      · refine return_target c.target eff ge f _ k m (.int (run p rs d)) expr
          h.2.2.1 h.2.2.2 ?_ hbody ?_
        · have len : (args f).length = f.fn_params.length := by
            simp only [args, List.length_take]
            have := h.2.1
            rw [show workRegs.length = 10 by rfl]
            omega
          have ht' := accept_inputs c.target rs (args f)
          rw [len] at ht'
          rw [h.1]
          exact ht'
        · intro b mem
          exact compileExpr_target c.target ge (.ptr b 0) _ mem _ expr d free rs p
            ha (List.nodup_append.mp hn).2.1 hp
    next => contradiction
  next => contradiction

end LCC.PowerPC.Leaf

namespace LCC.PowerPC.Encoding
open Asm

theorem compileBytes_target (c : Config) (eff : Target.Cminor.Effects) (ge : Cminor.genv)
    (m : Mem) (f : Cminor.Function) (k : Cminor.Cont) (rs : Regset) (image : List Byte)
    (hc : compileBytes f = some image) :
    Leaf.supported f ∧ ∃ rs', runBytes image rs = some rs' ∧ Leaf.Preserves rs rs' Leaf.workRegs ∧
      ∃ m', Stores.SameCaller m m' m ∧ Leaf.steps c.target eff ge (.Callstate (.Internal f) (Leaf.inputs rs (Leaf.args f)) k m)
        E0 (.Returnstate (.Vint (rs' 3)) (Cminor.call_cont k) m') := by
  obtain ⟨code, hcode, rfl⟩ := Option.map_eq_some_iff.mp hc
  obtain ⟨hs, hp, he⟩ := Leaf.compile_target c eff ge m f k rs code hcode
  exact ⟨hs, run code rs, by simp [runBytes, parse_emit], hp, he⟩

end LCC.PowerPC.Encoding
