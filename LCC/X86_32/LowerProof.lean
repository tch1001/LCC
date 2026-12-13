/-
  LCC — Lean C Compiler
  Semantics of the IA32 scalar lowering. The source relation is Cminor.EvalExpr
  and the target semantics is the explicit word-stack machine in X86_32.Asm.
-/
import LCC.X86_32.FloatCompare
import LCC.X86_32.Product

namespace LCC.X86_32

def Success (c : Code) (s : State) (v : Scalar) : Prop :=
  ∃ s', exec c s = some s' ∧ s'.stack = s.stack ∧ holds s' v

theorem literal_correct (s : State) (v : Scalar) : Success (literal v) s v := by
  cases v <;> simp [Success, literal, exec, step, holds, read32, read64,
    I64.ofwords_recompose, Float.of_to_bits, Float32'.of_to_bits]

theorem load_correct (s : State) (v : Scalar) (n : Nat) (rest : Stack)
    (h : s.stack.drop n = v.encode.map some ++ rest) :
    Success (load n v.typ) s v := by
  have h' : s.stack.drop (n + 1) = (v.encode.map some ++ rest).drop 1 := by
    rw [← h, List.drop_drop]
  cases v <;> simp [Scalar.encode] at h h' <;>
    simp [Success, Scalar.typ, load, exec, step, h, h', read32, read64, holds,
      I64.ofwords_recompose, Float.of_to_bits, Float32'.of_to_bits]

theorem argument_correct {ids : List Ident} {x : Ident} {n : Nat} {t : Typ} {c : Code}
    (s : State) (vs : List Scalar) (rest : Stack)
    (hs : s.stack.drop n = (pack vs).map some ++ rest)
    (h : argument x ids (vs.map Scalar.typ) n = some (t, c)) :
    ∃ v : Scalar, PTree.get x (Cminor.set_params (vs.map Scalar.val) ids) = some v.val ∧
      v.typ = t ∧ Success c s v := by
  induction ids generalizing n vs with
  | nil => simp [argument] at h
  | cons id ids ih =>
    cases vs with
    | nil => simp [argument] at h
    | cons v vs =>
      change s.stack.drop n = (v.encode ++ pack vs).map some ++ rest at hs
      rw [List.map_append, List.append_assoc] at hs
      simp only [List.map_cons, argument] at h
      simp only [List.map_cons, Cminor.set_params]
      split at h
      · rename_i heq
        subst id
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        exact ⟨v, PTree.gss .., rfl, load_correct s v n _ hs⟩
      · rename_i hne
        rw [PTree.gso _ _ _ _ (Ne.symm hne)]
        apply ih _ _ h
        rw [← List.drop_drop, hs]
        have hlen : (slot_typesize v.typ).toNat = (v.encode.map some).length := by
          simp [← encode_length]
        rw [hlen, List.drop_append_length]

/-- Two temporary words. One-word spills leave the unused word unread. -/
def saved : Scalar → Stack
  | .int x => [some x, none]
  | .single x => [some (Float32'.to_bits x), none]
  | .double x =>
    [some (I64.loword (Float.to_bits x)), some (I64.hiword (Float.to_bits x))]
  | .long x => [some (I64.loword x), some (I64.hiword x)]

def holdsRight (s : State) : Scalar → Prop
  | .int x => s.cx = x
  | .long _ => False
  | .single x => s.xmm1 = .Vsingle x
  | .double x => s.xmm1 = .Vfloat x

theorem spill_correct {s : State} {v : Scalar} (hv : holds s v) :
    ∃ s', exec (spill v.typ) s = some s' ∧ s'.stack = saved v ++ s.stack := by
  cases v <;> simp [holds] at hv <;>
    simp [Scalar.typ, spill, exec, step, saved, hv]

theorem reload_correct {s : State} {x y : Scalar} {rest : Stack} (hx : holds s x)
    (ht : y.typ ≠ .Tlong) (hs : s.stack = saved y ++ rest) :
    ∃ s', exec (reload y.typ) s = some s' ∧ s'.stack = rest ∧ holds s' x ∧ holdsRight s' y := by
  cases y <;> simp [Scalar.typ, saved] at hs ht <;>
    simp [Scalar.typ, reload, exec, step, hs, read32, read64, holdsRight,
      I64.ofwords_recompose, Float.of_to_bits, Float32'.of_to_bits] <;>
    cases x <;> exact hx

theorem finish_correct {s : State} {v : Scalar} (hv : holds s v) :
    ∃ s', exec (finish v.typ) s = some s' ∧ s'.stack = s.stack ∧ returned s' v := by
  cases v <;> simp [holds] at hv
  all_goals
    simp [Scalar.typ, finish, exec, step, returned, read32, read64, hv,
      I64.ofwords_recompose, Float.of_to_bits, Float32'.of_to_bits]


theorem Arithmetic.not_long (op : Arithmetic) : op.typ ≠ .Tlong := by
  cases op <;> decide

theorem arithmetic_stack (i : Arithmetic) (s : State) :
    (i.eval s).stack = s.stack := by cases i <;> rfl

set_option maxHeartbeats 1000000 in
theorem arithmetic_correct {x y : Scalar} {i : Arithmetic} {op : Cminor.BinaryOperation}
    (m : Mem) (s : State) (h : select op = some i)
    (hx : holds s x) (hy : holdsRight s y) (tx : x.typ = i.typ) (ty : y.typ = i.typ) :
    ∃ v : Scalar, Cminor.eval_binop op x.val y.val m = some v.val ∧
      v.typ = i.typ ∧ holds (i.eval s) v := by
  cases op <;> simp [select] at h <;> subst i
  all_goals
    cases x <;> simp [Scalar.typ, Arithmetic.typ] at tx
    cases y <;> simp [Scalar.typ, Arithmetic.typ] at ty
    simp [holds, holdsRight] at hx hy
    simp only [Arithmetic.eval, hx, hy]
    first
    | exact ⟨.int _, rfl, rfl, rfl⟩
    | exact ⟨.single _, rfl, rfl, rfl⟩
    | exact ⟨.double _, rfl, rfl, rfl⟩

private theorem flag_value (b : Bool) : Val.of_optbool (some b) = .Vint (flag b) := by
  cases b <;> rfl

private theorem ordinary_result {op : Cminor.BinaryOperation} {i : Arithmetic}
    (h : select op = some i) : binaryResult op i.typ = i.typ := by
  cases op <;> first | rfl | contradiction

private theorem of_pair (x : Int64) : ∃ hi lo, x = I64.ofwords hi lo :=
  ⟨_, _, (I64.ofwords_recompose x).symm⟩

/- Apply the selected operation to the accumulator and a spilled right
    operand, including a split carry or borrow. The spill is consumed. -/
set_option maxHeartbeats 1000000 in
theorem binary_correct {x y : Scalar} {op : Cminor.BinaryOperation} {t : Typ}
    {code : Code} {rest : Stack} (m : Mem) (s : State) (h : binary op = some (t, code))
    (hx : holds s x) (hs : s.stack = saved y ++ rest) (tx : x.typ = t) (ty : y.typ = t) :
    ∃ v : Scalar, Cminor.eval_binop op x.val y.val m = some v.val ∧
      v.typ = binaryResult op t ∧ ∃ s', exec code s = some s' ∧ s'.stack = rest ∧ holds s' v := by
  unfold binary at h
  split at h
  all_goals
    first
    | obtain ⟨i, hi, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      obtain ⟨sr, hs', hsr, hl', hr'⟩ := reload_correct hx (by rw [ty]; exact i.not_long) hs
      rw [ty] at hs'
      obtain ⟨v, hev, tv, hv⟩ := arithmetic_correct m sr hi hl' hr' tx ty
      exact ⟨v, hev, tv.trans (ordinary_result hi).symm, i.eval sr, by rw [exec_append _ _ _ _ hs']; rfl,
        (arithmetic_stack i sr).trans hsr, hv⟩
    | obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      cases x <;> simp [Scalar.typ] at tx
      cases y <;> simp [Scalar.typ] at ty
      rename_i c a b
      obtain ⟨sr, hs', hsr, hl', hr'⟩ := reload_correct hx (by simp [Scalar.typ]) hs
      simp only [Scalar.typ] at hs'
      rw [exec_append _ _ _ _ hs']
      first
      | obtain ⟨r, hrun, hstk, hval⟩ := compare_double sr c a b hl' hr'
        exact ⟨.int (flag (Float.cmp c a b)), congrArg some (flag_value _), rfl,
          r, hrun, hstk.trans hsr, hval⟩
      | obtain ⟨r, hrun, hstk, hval⟩ := compare_single sr c a b hl' hr'
        exact ⟨.int (flag (Float32'.cmp c a b)), congrArg some (flag_value _), rfl,
          r, hrun, hstk.trans hsr, hval⟩
    | obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      cases x <;> simp [Scalar.typ] at tx
      cases y <;> simp [Scalar.typ] at ty
      rename_i c a b
      first
      | refine ⟨.int (flag (I32.cmp c a b)), congrArg some (flag_value _), rfl, ?_⟩
      | refine ⟨.int (flag (I32.cmpu c a b)), congrArg some (flag_value _), rfl, ?_⟩
      simp [holds] at hx
      simp [saved] at hs
      simp [exec, step, read32, hx, hs, holds, signed_flags, unsigned_flags]
    | obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      cases x <;> simp [Scalar.typ] at tx
      cases y <;> simp [Scalar.typ] at ty
      rename_i a b
      obtain ⟨_, _, rfl⟩ := of_pair a
      obtain ⟨_, _, rfl⟩ := of_pair b
      simp [holds, I64.lo_ofwords, I64.hi_ofwords] at hx
      simp [saved, I64.lo_ofwords, I64.hi_ofwords] at hs
      refine ⟨.long _, rfl, rfl, ?_⟩
      simp [splitOp, splitMul, decompose_product, exec, step, holds, read32, hs, hx, Arithmetic.eval,
          I64.decompose_add, I64.decompose_sub, I64.decompose_and, I64.decompose_or,
          I64.decompose_xor, I64.lo_ofwords, I64.hi_ofwords]

private theorem signed_pair (x : Int32) :
    I64.repr (I32.signed x) = I64.ofwords (I32.shr x (I32.repr 31)) x := by
  rw [← I64.repr_signed (I64.ofwords _ x), I64.ofwords_add'', I64.lo_ofwords, I64.hi_ofwords]
  have h : I32.shr x (I32.repr 31) =
      if I32.lt x I32.zero then I32.mone else I32.zero := I32.shr_lt_zero x
  rw [h]
  congr 1
  split <;> rename_i hlt
  all_goals
    simp only [I32.lt, BitVec.slt_eq_decide, decide_eq_true_eq,
      show I32.zero.toInt = 0 by decide] at hlt
    simp only [I32.signed, I32.unsigned, show I32.mone.toInt = -1 by decide,
      show I32.zero.toInt = 0 by decide]
    rw [BitVec.toInt_eq_toNat_cond] at hlt ⊢
    split at * <;> omega

private theorem unsigned_pair (x : Int32) :
    I64.repr (I32.unsigned x) = I64.ofwords I32.zero x := by
  rw [I64.ofwords_add, I32.unsigned_zero]
  simp

private theorem neg_pair (x : Int64) :
    I64.neg x = I64.ofwords
      (I32.neg (I32.add (I64.hiword x) (I32.sub_borrow I32.zero (I64.loword x) I32.zero)))
      (I32.neg (I64.loword x)) := by
  obtain ⟨hi, lo, rfl⟩ := of_pair x
  rw [← I64.sub_zero_r, show I64.zero = I64.ofwords I32.zero I32.zero by decide,
    I64.decompose_sub, I64.hi_ofwords, I64.lo_ofwords, I32.sub_zero_r,
    I32.sub_zero_r, I32.sub_add_opp, I32.neg_add_distr]

private theorem not_pair (x : Int64) :
    I64.not x = I64.ofwords (I32.not (I64.hiword x)) (I32.not (I64.loword x)) := by
  rw [← I64.decompose_not, I64.ofwords_recompose]

set_option maxHeartbeats 1000000 in
theorem convert_correct {x : Scalar} {op : Cminor.UnaryOperation}
    {src dst : Typ} {code : Code} (s : State) (h : convert op = some (src, dst, code))
    (hx : holds s x) (tx : x.typ = src) :
    ∃ v : Scalar, Cminor.eval_unop op x.val = some v.val ∧ v.typ = dst ∧ Success code s v := by
  cases op <;> simp [convert] at h
  all_goals
    obtain ⟨rfl, rfl, rfl⟩ := h
    cases x <;> simp [Scalar.typ] at tx
    simp [holds] at hx
    first
    | refine ⟨.int _, rfl, rfl, ?_⟩
    | refine ⟨.long _, rfl, rfl, ?_⟩
    | refine ⟨.single _, rfl, rfl, ?_⟩
    | refine ⟨.double _, rfl, rfl, ?_⟩
    simp [Success, exec, step, holds, hx, Val.floatofsingle, Val.singleoffloat,
      signed_pair, unsigned_pair, neg_pair, not_pair, I64.lo_ofwords, I64.hi_ofwords]

theorem constant_correct {c : Cminor.Constant} {x : Scalar}
    (ge : Cminor.genv) (sp : Val) (h : constant c = some x) :
    Cminor.eval_constant ge sp c = some x.val := by
  cases c <;> simp [constant] at h <;> subst x <;> rfl

/-- Successful lowering gives both an actual Cminor evaluation and machine
    execution. The initial stack can have any prefix of n temporary words. -/
theorem lower_correct (ge : Cminor.genv) (sp : Val) (m : Mem) (ids : List Ident)
    (vs : List Scalar) (rest : Stack) (e : Cminor.Expr)
    {s : State} {n : Nat} {t : Typ} {c : Code}
    (hs : s.stack.drop n = (pack vs).map some ++ rest)
    (h : lower ids (vs.map Scalar.typ) n e = some (t, c)) :
    ∃ v : Scalar, Cminor.EvalExpr ge sp (Cminor.set_params (vs.map Scalar.val) ids) m e v.val ∧
      v.typ = t ∧ Success c s v := by
  induction e generalizing s n t c with
  | Evar x =>
    obtain ⟨v, hx, ht, hv⟩ := argument_correct s vs rest hs (by simpa [lower] using h :
      argument x ids (vs.map Scalar.typ) n = some (t, c))
    exact ⟨v, .eval_Evar hx, ht, hv⟩
  | Econst k =>
    rw [lower] at h
    obtain ⟨v, hk, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨v, .eval_Econst (constant_correct ge sp hk), rfl, literal_correct s v⟩
  | Eload => simp [lower] at h
  | Eunop op a iha =>
    rw [lower] at h
    obtain ⟨⟨src, dst, insns⟩, hi, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨ta, ca⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h <;> try contradiction
    rename_i he
    subst ta
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    obtain ⟨x, hx, tx, sa, ha', hsa, hl⟩ := iha hs ha
    obtain ⟨y, hy, ty, sy, hy', hsy, hr⟩ := convert_correct sa hi hl tx
    exact ⟨y, .eval_Eunop hx hy, ty, sy, by rw [exec_append _ _ _ _ ha', hy'], hsy.trans hsa, hr⟩
  | Ebinop op a b iha ihb =>
    rw [lower] at h
    obtain ⟨⟨tyop, insns⟩, hi, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨tb, cb⟩, hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨ta, ca⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · rename_i ht
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      obtain ⟨rfl, rfl⟩ := ht
      obtain ⟨y, hy, ty, sb, hb', hsb, hr⟩ := ihb hs hb
      obtain ⟨st, hst, hstk⟩ := spill_correct hr
      rw [ty] at hst
      have hp : st.stack.drop (n + 2) = (pack vs).map some ++ rest := by
        rw [hstk, hsb, Nat.add_comm, ← List.drop_drop]
        have hh : (saved y ++ s.stack).drop 2 = s.stack := by cases y <;> rfl
        rw [hh, hs]
      obtain ⟨x, hx, tx, sa, ha', hsa, hl⟩ := iha hp ha
      obtain ⟨v, hev, tv, sr, hs', hsr, hv⟩ := binary_correct (rest := s.stack) m sa hi hl
        (by rw [hsa, hstk, hsb]) tx ty
      refine ⟨v, .eval_Ebinop hx hy hev, tv, sr, ?_, hsr, hv⟩
      rw [exec_append _ _ _ _ hb', exec_append _ _ _ _ hst,
          exec_append _ _ _ _ ha', hs']
    · contradiction


theorem compile_spec {f : Cminor.Function} {g : Function} (h : compile f = some g) :
    f.fn_sig.sig_args.all scalarType = true ∧ f.fn_vars = [] ∧ f.fn_stackspace = 0 ∧
    g.signature = f.fn_sig ∧ g.body.all Insn.encodable = true ∧
    ∃ e c, f.fn_body = .Sreturn (some e) ∧
      lower f.fn_params (proj_sig_args f.fn_sig) 1 e = some (proj_sig_res f.fn_sig, c) ∧
      g.body = c ++ finish (proj_sig_res f.fn_sig) := by
  unfold compile guard at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i ht
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i hv
  dsimp only [pure, Pure.pure, bind, Bind.bind, Option.bind] at h
  split at h <;> try contradiction
  rename_i e he
  split at h <;> try contradiction
  rename_i pair hp
  rcases pair with ⟨t, c⟩
  dsimp only at h
  split at h <;> try contradiction
  rename_i hr
  split at h <;> try contradiction
  rename_i hc
  split at hr <;> try contradiction
  split at hc <;> try contradiction
  rename_i hc'
  subst t
  have hg := Option.some.inj h
  subst g
  simp at hv
  simp only [Bool.and_eq_true] at ht
  exact ⟨ht.1, hv.1, hv.2, rfl, hc', e, c, he, hp, rfl⟩

theorem scalars_argtype {vs : List Scalar} {ts : List Xtype}
    (ht : ts.all scalarType = true) (h : vs.map Scalar.typ = ts.map proj_xtype) :
    Val.has_argtype_list (vs.map Scalar.val) ts := by
  induction vs generalizing ts with
  | nil =>
    cases ts with
    | nil => exact .nil
    | cons => simp at h
  | cons v vs ih =>
    cases ts with
    | nil => simp at h
    | cons t ts =>
      simp only [List.map_cons, List.cons.injEq] at h
      simp only [List.all_cons, Bool.and_eq_true] at ht
      refine .cons ?_ (ih ht.2 h.2)
      obtain ⟨h, _⟩ := h
      cases t <;> simp [scalarType] at ht <;>
        cases v <;> simp [Scalar.typ, proj_xtype, LCC.proj_xtype] at h <;> trivial

/-- For every accepted leaf and every appropriately typed argument vector,
    the actual two silent Cminor steps and the target execution return the
    same scalar. The machine also returns to the correct PC and preserves
    the complete argument buffer and arbitrary stack tail. -/
theorem compile_correct [ExternalCalls] {f : Cminor.Function} {g : Function}
    (h : compile f = some g) (ge : Cminor.genv) (m : Mem) (k : Cminor.Cont)
    (args : List Scalar) (ha : args.map Scalar.typ = proj_sig_args f.fn_sig)
    (s : State) (ra : Int32) (tail : Stack) (hs : s.stack = initStack args ra tail) :
    ∃ (v : Scalar) (mid : Cminor.State) (m' : Mem) (s' : State),
      Cminor.Step ge (.Callstate (.Internal f) (args.map Scalar.val) k m) E0 mid ∧
      Cminor.Step ge mid E0 (.Returnstate v.val (Cminor.call_cont k) m') ∧
      v.typ = proj_sig_res f.fn_sig ∧ g.run s = some (ra, s') ∧
      s'.stack = (pack args).map some ++ tail ∧ returned s' v := by
  obtain ⟨ht, hv, hz, _, _, e, c, he, hl, hb⟩ := compile_spec h
  obtain ⟨⟨m₁, b⟩, hm⟩ : ∃ p, Mem.alloc m 0 f.fn_stackspace = p := ⟨_, rfl⟩
  obtain ⟨m', hf⟩ := Mem.range_perm_free m₁ b 0 f.fn_stackspace (by
    intro ofs hi; omega)
  rw [← ha] at hl
  obtain ⟨v, hev, hty, se, hex, hse, hold⟩ :=
    lower_correct ge (.Vptr b POfs.zero) m₁ f.fn_params args tail e (s := s) (n := 1)
      (by rw [hs]; rfl) hl
  obtain ⟨sf, hexf, hsf, hr⟩ := finish_correct hold
  rw [hty] at hexf
  refine ⟨v, .State f (.Sreturn (some e)) k (.Vptr b POfs.zero)
    (Cminor.set_params (args.map Scalar.val) f.fn_params) m₁,
    m', {sf with stack := (pack args).map some ++ tail}, ?_, ?_, hty, ?_, rfl, ?_⟩
  · rw [← he]
    exact .step_internal_function _ _ _ _ _ _ _ (scalars_argtype ht ha) hm (by rw [hv]; rfl)
  · exact .step_return_1 _ _ _ _ _ _ _ _ hev hf
  · simp [Function.run, hb, exec_append _ _ _ _ hex, hexf, hsf, hse, hs, initStack]
  · cases v <;> exact hr

end LCC.X86_32
