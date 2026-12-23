/-
  Expressions with calls, under every evaluation order of Csem.

  Den gives an expression one value, with a relation R standing for the
  results of calls. The rules do not mention an order. The theorem says
  that every reduction sequence of the expression, including sequences
  which interleave operands and enter calls at any point allowed by a
  Csem context, silently reaches that value. The argument is that a call
  leaves the caller's blocks as they were (Grows), so the operands not
  yet evaluated keep the value they had.
-/
import LCC.Cfrontend.C2CCallMemory

namespace LCC.Cfrontend.C2CProof.Calls
open Csem Ctypes Csyntax Cop

/-- Possible results of calling a function definition with cast arguments. -/
abbrev Results := fundef → List Val → Val → Prop

mutual
/-- The location or value of an expression in a memory. Operations have to
    be defined independently of the memory, which is true of integers. -/
inductive Den (ge : genv) (e : env) (R : Results) (m : Mem) : kind → expr → Val → Prop where
  | value (v ty) : Den ge e R m .RV (.Eval v ty) v
  | loc (b ty) : Den ge e R m .LV (.Eloc b POfs.zero .Full ty) (.Vptr b POfs.zero)
  | slot {id ty b} : PTree.get id e = some (b, ty) →
      Den ge e R m .LV (.Evar id ty) (.Vptr b POfs.zero)
  | symbol {id ty b} : PTree.get id e = none → Genv.find_symbol ge.genv_genv id = some b →
      Den ge e R m .LV (.Evar id ty) (.Vptr b POfs.zero)
  | load {l ty b chunk v} : Den ge e R m .LV l (.Vptr b POfs.zero) → typeof l = ty →
      plainChunk ty = some chunk → Mem.loadv chunk m (.Vptr b POfs.zero) = some v →
      Den ge e R m .RV (.Evalof l ty) v
  | ref {l ty b} : Den ge e R m .LV l (.Vptr b POfs.zero) → typeof l = ty →
      access_mode ty = .By_reference → Den ge e R m .RV (.Evalof l ty) (.Vptr b POfs.zero)
  | unop {op a ty v w} : Den ge e R m .RV a v →
      (∀ m, sem_unary_operation op v (typeof a) m = some w) →
      Den ge e R m .RV (.Eunop op a ty) w
  | binop {op a b ty v w u} : Den ge e R m .RV a v → Den ge e R m .RV b w →
      (∀ m, sem_binary_operation ge op v (typeof a) w (typeof b) m = some u) →
      Den ge e R m .RV (.Ebinop op a b ty) u
  | cast {a ty v w} : Den ge e R m .RV a v → (∀ m, sem_cast v (typeof a) ty m = some w) →
      Den ge e R m .RV (.Ecast a ty) w
  | paren {a ty ty' v w} : Den ge e R m .RV a v → (∀ m, sem_cast v (typeof a) ty m = some w) →
      Den ge e R m .RV (.Eparen a ty ty') w
  | andTrue {a b ty v w u} : Den ge e R m .RV a v →
      (∀ m, bool_val v (typeof a) m = some true) → Den ge e R m .RV b w →
      (∀ m, sem_cast w (typeof b) type_bool m = some u) → Den ge e R m .RV (.Eseqand a b ty) u
  | andFalse {a b ty v} : Den ge e R m .RV a v →
      (∀ m, bool_val v (typeof a) m = some false) →
      Den ge e R m .RV (.Eseqand a b ty) (.Vint I32.zero)
  | orTrue {a b ty v} : Den ge e R m .RV a v →
      (∀ m, bool_val v (typeof a) m = some true) →
      Den ge e R m .RV (.Eseqor a b ty) (.Vint I32.one)
  | orFalse {a b ty v w u} : Den ge e R m .RV a v →
      (∀ m, bool_val v (typeof a) m = some false) → Den ge e R m .RV b w →
      (∀ m, sem_cast w (typeof b) type_bool m = some u) → Den ge e R m .RV (.Eseqor a b ty) u
  | cond {a b c ty v flag w u} : Den ge e R m .RV a v →
      (∀ m, bool_val v (typeof a) m = some flag) →
      Den ge e R m .RV (if flag then b else c) w →
      (∀ m, sem_cast w (typeof (if flag then b else c)) ty m = some u) →
      Den ge e R m .RV (.Econdition a b c ty) u
  | comma {a b ty v w} : Den ge e R m .RV a v → typeof b = ty → Den ge e R m .RV b w →
      Den ge e R m .RV (.Ecomma a b ty) w
  | call {a args ty vf fd targs tres cc vs v} : Den ge e R m .RV a vf →
      classify_fun (typeof a) = .fun_case_f targs tres cc →
      Genv.find_funct ge.genv_genv vf = some fd →
      type_of_fundef fd = .Tfunction targs tres cc →
      DenArgs ge e R m args targs vs → R fd vs v →
      Den ge e R m .RV (.Ecall a args ty) v

/-- Arguments after conversion to the parameter types. -/
inductive DenArgs (ge : genv) (e : env) (R : Results) (m : Mem) :
    exprlist → List Ctypes.type → List Val → Prop where
  | nil : DenArgs ge e R m .Enil [] []
  | cons {a el t ts v w vs} : Den ge e R m .RV a v →
      (∀ m, sem_cast v (typeof a) t m = some w) → DenArgs ge e R m el ts vs →
      DenArgs ge e R m (.Econs a el) (t :: ts) (w :: vs)
end

variable {ge : genv} {e : env} {R : Results} {m m' : Mem}

mutual
/-- Reads come from blocks that a call cannot touch. -/
theorem Den.grow {K a v} (h : Den ge e R m K a v) (hg : Grows m m') : Den ge e R m' K a v :=
  match h with
  | .value v ty => .value v ty
  | .loc b ty => .loc b ty
  | .slot h => .slot h
  | .symbol h h' => .symbol h h'
  | .load hl ht hc hv => .load (hl.grow hg) ht hc (hg.loadv hv)
  | .ref hl ht hc => .ref (hl.grow hg) ht hc
  | .unop ha hs => .unop (ha.grow hg) hs
  | .binop ha hb hs => .binop (ha.grow hg) (hb.grow hg) hs
  | .cast ha hs => .cast (ha.grow hg) hs
  | .paren ha hs => .paren (ha.grow hg) hs
  | .andTrue ha hv hb hs => .andTrue (ha.grow hg) hv (hb.grow hg) hs
  | .andFalse ha hv => .andFalse (ha.grow hg) hv
  | .orTrue ha hv => .orTrue (ha.grow hg) hv
  | .orFalse ha hv hb hs => .orFalse (ha.grow hg) hv (hb.grow hg) hs
  | .cond ha hv hb hs => .cond (ha.grow hg) hv (hb.grow hg) hs
  | .comma ha ht hb => .comma (ha.grow hg) ht (hb.grow hg)
  | .call ha hc hf ht hs hr => .call (ha.grow hg) hc hf ht (hs.grow hg) hr

theorem DenArgs.grow {el ts vs} (h : DenArgs ge e R m el ts vs) (hg : Grows m m') :
    DenArgs ge e R m' el ts vs :=
  match h with
  | .nil => .nil
  | .cons ha hc hs => .cons (ha.grow hg) hc (hs.grow hg)
end

mutual
/-- Reductions left to perform in this activation, not counting the
    bodies of the called functions. -/
def rank : expr → Nat
  | .Eval .. | .Eloc .. => 0
  | .Evalof a _ | .Eunop _ a _ | .Ecast a _ | .Eparen a _ _ => rank a + 1
  | .Ebinop _ a b _ | .Ecomma a b _ => rank a + rank b + 1
  | .Eseqand a b _ | .Eseqor a b _ => rank a + rank b + 2
  | .Econdition a b c _ => rank a + rank b + rank c + 2
  | .Ecall a el _ => rank a + rankArgs el + 1
  | _ => 1

def rankArgs : exprlist → Nat
  | .Enil => 0
  | .Econs a el => rank a + rankArgs el
end

/-- Any subexpression in an evaluation position has a value. Filling the
    hole with another expression of the same value, in the same or a grown
    memory, does not change the value of the whole. -/
theorem Den.context {K K' : kind} {C : expr → expr} (hc : context K K' C) (a : expr) :
    ∀ x, Den ge e R m K' (C a) x →
    ∃ y, Den ge e R m K a y ∧ ∀ m' z, Grows m m' →
      Den ge e R m' K z y → typeof z = typeof a → rank z < rank a →
      Den ge e R m' K' (C z) x ∧ typeof (C z) = typeof (C a) ∧ rank (C z) < rank (C a) := by
  induction hc using context.rec (motive_2 := fun C _ => ∀ ts vs,
    DenArgs ge e R m (C a) ts vs → ∃ y, Den ge e R m K a y ∧ ∀ m' z, Grows m m' →
      Den ge e R m' K z y → typeof z = typeof a → rank z < rank a →
      DenArgs ge e R m' (C z) ts vs ∧ rankArgs (C z) < rankArgs (C a))
  case ctx_top =>
    intro x h
    exact ⟨x, h, fun _ _ _ hz ht hw => ⟨hz, ht, hw⟩⟩
  case ctx_list_head ih ts vs h =>
    obtain _ | ⟨ha, hcast, hs⟩ := h
    obtain ⟨y, hy, rep⟩ := ih _ ha
    refine ⟨y, hy, fun m' z hg hz ht hw => ?_⟩
    obtain ⟨hn, hty, hlt⟩ := rep m' z hg hz ht hw
    exact ⟨.cons hn (by rw [hty]; exact hcast) (hs.grow hg), by simp only [rankArgs]; omega⟩
  case ctx_list_tail ih ts vs h =>
    obtain _ | ⟨ha, hcast, hs⟩ := h
    obtain ⟨y, hy, rep⟩ := ih _ _ hs
    refine ⟨y, hy, fun m' z hg hz ht hw => ?_⟩
    obtain ⟨hn, hlt⟩ := rep m' z hg hz ht hw
    exact ⟨.cons (ha.grow hg) hcast hn, by simp only [rankArgs]; omega⟩
  all_goals intro x h
  case ctx_rvalof C ty _ ih =>
    cases h with
    | load hl hty hc hv =>
      obtain ⟨y, hy, rep⟩ := ih _ hl
      refine ⟨y, hy, fun m' z hg hz ht hw => ?_⟩
      obtain ⟨hn, hty', hlt⟩ := rep m' z hg hz ht hw
      exact ⟨.load hn (hty'.trans hty) hc (hg.loadv hv), rfl, by simp only [rank]; omega⟩
    | ref hl hty hc =>
      obtain ⟨y, hy, rep⟩ := ih _ hl
      refine ⟨y, hy, fun m' z hg hz ht hw => ?_⟩
      obtain ⟨hn, hty', hlt⟩ := rep m' z hg hz ht hw
      exact ⟨.ref hn (hty'.trans hty) hc, rfl, by simp only [rank]; omega⟩
  case ctx_unop C op ty _ ih =>
    cases h with
    | unop ha hs =>
      obtain ⟨y, hy, rep⟩ := ih _ ha
      refine ⟨y, hy, fun m' z hg hz ht hw => ?_⟩
      obtain ⟨hn, hty, hlt⟩ := rep m' z hg hz ht hw
      exact ⟨.unop hn (by rw [hty]; exact hs), rfl, by simp only [rank]; omega⟩
  case ctx_cast C ty _ ih =>
    cases h with
    | cast ha hs =>
      obtain ⟨y, hy, rep⟩ := ih _ ha
      refine ⟨y, hy, fun m' z hg hz ht hw => ?_⟩
      obtain ⟨hn, hty, hlt⟩ := rep m' z hg hz ht hw
      exact ⟨.cast hn (by rw [hty]; exact hs), rfl, by simp only [rank]; omega⟩
  case ctx_paren C ty ty' _ ih =>
    cases h with
    | paren ha hs =>
      obtain ⟨y, hy, rep⟩ := ih _ ha
      refine ⟨y, hy, fun m' z hg hz ht hw => ?_⟩
      obtain ⟨hn, hty, hlt⟩ := rep m' z hg hz ht hw
      exact ⟨.paren hn (by rw [hty]; exact hs), rfl, by simp only [rank]; omega⟩
  case ctx_binop_left C op b ty _ ih =>
    cases h with
    | binop ha hb hs =>
      obtain ⟨y, hy, rep⟩ := ih _ ha
      refine ⟨y, hy, fun m' z hg hz ht hw => ?_⟩
      obtain ⟨hn, hty, hlt⟩ := rep m' z hg hz ht hw
      exact ⟨.binop hn (hb.grow hg) (by rw [hty]; exact hs), rfl, by simp only [rank]; omega⟩
  case ctx_binop_right C op b ty _ ih =>
    cases h with
    | binop ha hb hs =>
      obtain ⟨y, hy, rep⟩ := ih _ hb
      refine ⟨y, hy, fun m' z hg hz ht hw => ?_⟩
      obtain ⟨hn, hty, hlt⟩ := rep m' z hg hz ht hw
      exact ⟨.binop (ha.grow hg) hn (by rw [hty]; exact hs), rfl, by simp only [rank]; omega⟩
  case ctx_seqand C b ty _ ih =>
    cases h with
    | andTrue ha hv hb hs =>
      obtain ⟨y, hy, rep⟩ := ih _ ha
      refine ⟨y, hy, fun m' z hg hz ht hw => ?_⟩
      obtain ⟨hn, hty, hlt⟩ := rep m' z hg hz ht hw
      exact ⟨.andTrue hn (by rw [hty]; exact hv) (hb.grow hg) hs, rfl, by simp only [rank]; omega⟩
    | andFalse ha hv =>
      obtain ⟨y, hy, rep⟩ := ih _ ha
      refine ⟨y, hy, fun m' z hg hz ht hw => ?_⟩
      obtain ⟨hn, hty, hlt⟩ := rep m' z hg hz ht hw
      exact ⟨.andFalse hn (by rw [hty]; exact hv), rfl, by simp only [rank]; omega⟩
  case ctx_seqor C b ty _ ih =>
    cases h with
    | orFalse ha hv hb hs =>
      obtain ⟨y, hy, rep⟩ := ih _ ha
      refine ⟨y, hy, fun m' z hg hz ht hw => ?_⟩
      obtain ⟨hn, hty, hlt⟩ := rep m' z hg hz ht hw
      exact ⟨.orFalse hn (by rw [hty]; exact hv) (hb.grow hg) hs, rfl, by simp only [rank]; omega⟩
    | orTrue ha hv =>
      obtain ⟨y, hy, rep⟩ := ih _ ha
      refine ⟨y, hy, fun m' z hg hz ht hw => ?_⟩
      obtain ⟨hn, hty, hlt⟩ := rep m' z hg hz ht hw
      exact ⟨.orTrue hn (by rw [hty]; exact hv), rfl, by simp only [rank]; omega⟩
  case ctx_condition C b c ty _ ih =>
    cases h with
    | cond ha hv hb hs =>
      obtain ⟨y, hy, rep⟩ := ih _ ha
      refine ⟨y, hy, fun m' z hg hz ht hw => ?_⟩
      obtain ⟨hn, hty, hlt⟩ := rep m' z hg hz ht hw
      exact ⟨.cond hn (by rw [hty]; exact hv) (hb.grow hg) hs, rfl, by simp only [rank]; omega⟩
  case ctx_comma C b ty _ ih =>
    cases h with
    | comma ha hty' hb =>
      obtain ⟨y, hy, rep⟩ := ih _ ha
      refine ⟨y, hy, fun m' z hg hz ht hw => ?_⟩
      obtain ⟨hn, hty, hlt⟩ := rep m' z hg hz ht hw
      exact ⟨.comma hn hty' (hb.grow hg), rfl, by simp only [rank]; omega⟩
  case ctx_call_left C el ty _ ih =>
    cases h with
    | call ha hc hf hfd hs hr =>
      obtain ⟨y, hy, rep⟩ := ih _ ha
      refine ⟨y, hy, fun m' z hg hz ht hw => ?_⟩
      obtain ⟨hn, hty, hlt⟩ := rep m' z hg hz ht hw
      exact ⟨.call hn (by rw [hty]; exact hc) hf hfd (hs.grow hg) hr, rfl,
        by simp only [rank]; omega⟩
  case ctx_call_right C a₁ ty _ ih =>
    cases h with
    | call ha hc hf hfd hs hr =>
      obtain ⟨y, hy, rep⟩ := ih _ _ hs
      refine ⟨y, hy, fun m' z hg hz ht hw => ?_⟩
      obtain ⟨hn, hlt⟩ := rep m' z hg hz ht hw
      exact ⟨.call (ha.grow hg) hc hf hfd hn hr, rfl, by simp only [rank]; omega⟩
  all_goals cases h

variable [ExternalCalls]

/-- A head reduction of either kind, or a call. -/
inductive Redex (ge : genv) (e : env) (m : Mem) : kind → expr → Prop where
  | left {a a' m'} : lred ge e a m a' m' → Redex ge e m .LV a
  | right {a t a' m'} : rred ge a m t a' m' → Redex ge e m .RV a
  | call {a fd vs ty} : callred ge a m fd vs ty → Redex ge e m .RV a

theorem Redex.safe {K K' : kind} {C : expr → expr} {a : expr} (h : Redex ge e m K a)
    (hc : context K K' C) : imm_safe ge e K' (C a) m := by
  cases h with
  | left hr => exact .imm_safe_lred _ _ _ _ _ _ hr hc
  | right hr => exact .imm_safe_rred _ _ _ _ _ _ _ hr hc
  | call hr => exact .imm_safe_callred _ _ _ _ _ _ _ hr hc

private theorem under {K : kind} {a : expr} {C : expr → expr} (hc : context .RV K C)
    (h : (∃ v ty, a = .Eval v ty) ∨
      ∃ K' D a', context K' .RV D ∧ a = D a' ∧ Redex ge e m K' a')
    (top : ∀ v ty, a = .Eval v ty → ∃ K' D a', context K' K D ∧ C a = D a' ∧ Redex ge e m K' a') :
    ∃ K' D a', context K' K D ∧ C a = D a' ∧ Redex ge e m K' a' := by
  rcases h with ⟨v, ty, rfl⟩ | ⟨K', D, a', hD, rfl, hr⟩
  · exact top v ty rfl
  · exact ⟨K', fun x => C (D x), a', Cstrategy.context_compose _ _ _ hc _ D hD, rfl, hr⟩

mutual
theorem Den.reducible {a : expr} {v : Val} (h : Den ge e R m .RV a v) :
    (∃ v ty, a = .Eval v ty) ∨ ∃ K' C a', context K' .RV C ∧ a = C a' ∧ Redex ge e m K' a' := by
  have here : ∀ {a}, Redex ge e m .RV a →
      ∃ K' C a', context K' .RV C ∧ a = C a' ∧ Redex ge e m K' a' :=
    fun hr => ⟨_, _, _, .ctx_top _, rfl, hr⟩
  match h with
  | .value v ty => exact .inl ⟨_, _, rfl⟩
  | .load hl ht hc hv =>
    refine .inr ?_
    subst ht
    obtain ⟨hmode, hvol⟩ := plainChunk_inv hc
    cases hl with
    | loc => exact here (.right (.red_rvalof _ _ _ _ _ _ _ (.deref_loc_value _ _ hmode hvol hv)))
    | slot hi => exact ⟨_, _, _, .ctx_rvalof _ _ _ (.ctx_top _), rfl, .left (.red_var_local _ _ _ _ hi)⟩
    | symbol hi hs =>
      exact ⟨_, _, _, .ctx_rvalof _ _ _ (.ctx_top _), rfl, .left (.red_var_global _ _ _ _ hi hs)⟩
  | .ref hl ht hmode =>
    refine .inr ?_
    subst ht
    cases hl with
    | loc => exact here (.right (.red_rvalof _ _ _ _ _ _ _ (.deref_loc_reference hmode)))
    | slot hi => exact ⟨_, _, _, .ctx_rvalof _ _ _ (.ctx_top _), rfl, .left (.red_var_local _ _ _ _ hi)⟩
    | symbol hi hs =>
      exact ⟨_, _, _, .ctx_rvalof _ _ _ (.ctx_top _), rfl, .left (.red_var_global _ _ _ _ hi hs)⟩
  | .unop ha hs =>
    refine .inr (under (.ctx_unop _ _ _ _ (.ctx_top _)) ha.reducible ?_)
    rintro v ty rfl
    cases ha
    exact here (.right (.red_unop _ _ _ _ _ _ (hs m)))
  | .cast ha hs =>
    refine .inr (under (.ctx_cast _ _ _ (.ctx_top _)) ha.reducible ?_)
    rintro v ty rfl
    cases ha
    exact here (.right (.red_cast _ _ _ _ _ (hs m)))
  | .paren ha hs =>
    refine .inr (under (.ctx_paren _ _ _ _ (.ctx_top _)) ha.reducible ?_)
    rintro v ty rfl
    cases ha
    exact here (.right (.red_paren _ _ _ _ _ _ (hs m)))
  | .binop ha hb hs =>
    refine .inr (under (.ctx_binop_left _ _ _ _ _ (.ctx_top _)) ha.reducible ?_)
    rintro v ty rfl
    cases ha
    refine under (.ctx_binop_right _ _ _ _ _ (.ctx_top _)) hb.reducible ?_
    rintro w ty' rfl
    cases hb
    exact here (.right (.red_binop _ _ _ _ _ _ _ _ (hs m)))
  | .andTrue ha hv _ _ =>
    refine .inr (under (.ctx_seqand _ _ _ _ (.ctx_top _)) ha.reducible ?_)
    rintro v ty rfl
    cases ha
    exact here (.right (.red_seqand_true _ _ _ _ _ (hv m)))
  | .andFalse ha hv =>
    refine .inr (under (.ctx_seqand _ _ _ _ (.ctx_top _)) ha.reducible ?_)
    rintro v ty rfl
    cases ha
    exact here (.right (.red_seqand_false _ _ _ _ _ (hv m)))
  | .orTrue ha hv =>
    refine .inr (under (.ctx_seqor _ _ _ _ (.ctx_top _)) ha.reducible ?_)
    rintro v ty rfl
    cases ha
    exact here (.right (.red_seqor_true _ _ _ _ _ (hv m)))
  | .orFalse ha hv _ _ =>
    refine .inr (under (.ctx_seqor _ _ _ _ (.ctx_top _)) ha.reducible ?_)
    rintro v ty rfl
    cases ha
    exact here (.right (.red_seqor_false _ _ _ _ _ (hv m)))
  | .cond ha hv _ _ =>
    refine .inr (under (.ctx_condition _ _ _ _ _ (.ctx_top _)) ha.reducible ?_)
    rintro v ty rfl
    cases ha
    exact here (.right (.red_condition _ _ _ _ _ _ _ (hv m)))
  | .comma ha hty _ =>
    refine .inr (under (.ctx_comma _ _ _ _ (.ctx_top _)) ha.reducible ?_)
    rintro v ty rfl
    cases ha
    exact here (.right (.red_comma _ _ _ _ _ hty))
  | .call ha hc hf hfd hs _ =>
    refine .inr (under (.ctx_call_left _ _ _ _ (.ctx_top _)) ha.reducible ?_)
    rintro v ty rfl
    cases ha
    rcases hs.reducible with hargs | ⟨K', C, a', hC, rfl, hr⟩
    · exact here (.call (.red_call _ _ _ _ _ _ _ _ _ _ hf hargs hfd hc))
    · exact ⟨K', _, a', .ctx_call_right _ _ _ _ hC, rfl, hr⟩

theorem DenArgs.reducible {el : exprlist} {ts : List Ctypes.type} {vs : List Val}
    (h : DenArgs ge e R m el ts vs) :
    cast_arguments m el ts vs ∨
      ∃ K' C a', contextlist K' C ∧ el = C a' ∧ Redex ge e m K' a' := by
  match h with
  | .nil => exact .inl .cast_args_nil
  | .cons ha hc hs =>
    rcases ha.reducible with ⟨v, ty, rfl⟩ | ⟨K', C, a', hC, rfl, hr⟩
    · cases ha
      rcases hs.reducible with ht | ⟨K', C, a', hC, rfl, hr⟩
      · exact .inl (.cast_args_cons _ _ _ _ _ _ _ (hc m) ht)
      · exact .inr ⟨K', _, a', .ctx_list_tail _ _ _ hC, rfl, hr⟩
    · exact .inr ⟨K', _, a', .ctx_list_head _ _ _ hC, rfl, hr⟩
end

/-- No hole of an expression with a value is stuck. -/
theorem Den.safe {K : kind} {a : expr} {v : Val} (h : Den ge e R m K a v) :
    imm_safe ge e K a m := by
  cases K with
  | LV =>
    cases h with
    | loc => constructor
    | slot hi => exact .imm_safe_lred _ _ _ _ _ _ (.red_var_local _ _ _ _ hi) (.ctx_top _)
    | symbol hi hs => exact .imm_safe_lred _ _ _ _ _ _ (.red_var_global _ _ _ _ hi hs) (.ctx_top _)
  | RV =>
    rcases h.reducible with ⟨v, ty, rfl⟩ | ⟨K', C, a', hC, rfl, hr⟩
    · constructor
    · exact hr.safe hC

omit [ExternalCalls] in
theorem Den.lred {a a' : expr} {v : Val} (h : Den ge e R m .LV a v) (hr : lred ge e a m a' m') :
    m' = m ∧ Den ge e R m .LV a' v ∧ typeof a' = typeof a ∧ rank a' < rank a := by
  cases h with
  | loc => cases hr
  | slot hi =>
    cases hr with
    | red_var_local _ _ _ _ hi' =>
      cases hi.symm.trans hi'
      exact ⟨rfl, .loc _ _, rfl, by simp [rank]⟩
    | red_var_global _ _ _ _ hn => rw [hi] at hn; contradiction
  | symbol hi hs =>
    cases hr with
    | red_var_local _ _ _ _ hi' => rw [hi] at hi'; contradiction
    | red_var_global _ _ _ _ _ hs' =>
      cases hs.symm.trans hs'
      exact ⟨rfl, .loc _ _, rfl, by simp [rank]⟩

omit [ExternalCalls] in
private theorem deref_inv {b : Block} {ty : Ctypes.type} {t : Trace} {w : Val}
    (hm : access_mode ty = .By_reference) (hd : deref_loc ge ty m b POfs.zero .Full t w) :
    t = E0 ∧ w = .Vptr b POfs.zero := by
  cases hd with
  | deref_loc_value _ _ hm' => rw [hm] at hm'; contradiction
  | deref_loc_volatile _ _ _ hm' => rw [hm] at hm'; contradiction
  | deref_loc_reference | deref_loc_copy => exact ⟨rfl, rfl⟩

/-- Head reductions are silent, leave the memory alone and compute the
    value given by the rules. -/
theorem Den.rred {a a' : expr} {v : Val} {t : Trace} (h : Den ge e R m .RV a v)
    (hr : rred ge a m t a' m') :
    t = E0 ∧ m' = m ∧ Den ge e R m .RV a' v ∧ typeof a' = typeof a ∧ rank a' < rank a := by
  cases hr with
  | red_rvalof b ofs bf ty _ _ w hd =>
    cases h with
    | load hl _ hc hv =>
      cases hl
      obtain ⟨rfl, rfl⟩ := plain_load_inv hc hv hd
      exact ⟨rfl, rfl, .value _ _, rfl, by simp [rank]⟩
    | ref hl _ hc =>
      cases hl
      obtain ⟨rfl, rfl⟩ := deref_inv hc hd
      exact ⟨rfl, rfl, .value _ _, rfl, by simp [rank]⟩
  | red_unop _ _ _ _ _ _ hs' =>
    cases h with
    | unop ha hs =>
      cases ha
      cases (hs m).symm.trans hs'
      exact ⟨rfl, rfl, .value _ _, rfl, by simp [rank]⟩
  | red_binop _ _ _ _ _ _ _ _ hs' =>
    cases h with
    | binop ha hb hs =>
      cases ha; cases hb
      cases (hs m).symm.trans hs'
      exact ⟨rfl, rfl, .value _ _, rfl, by simp [rank]⟩
  | red_cast _ _ _ _ _ hs' =>
    cases h with
    | cast ha hs =>
      cases ha
      cases (hs m).symm.trans hs'
      exact ⟨rfl, rfl, .value _ _, rfl, by simp [rank]⟩
  | red_paren _ _ _ _ _ _ hs' =>
    cases h with
    | paren ha hs =>
      cases ha
      cases (hs m).symm.trans hs'
      exact ⟨rfl, rfl, .value _ _, rfl, by simp [rank]⟩
  | red_seqand_true _ _ _ _ _ hs' =>
    cases h with
    | andTrue ha _ hb hs =>
      cases ha
      exact ⟨rfl, rfl, .paren hb hs, rfl, by simp [rank]⟩
    | andFalse ha hs =>
      cases ha
      cases (hs m).symm.trans hs'
  | red_seqand_false _ _ _ _ _ hs' =>
    cases h with
    | andTrue ha hs =>
      cases ha
      cases (hs m).symm.trans hs'
    | andFalse ha hs =>
      cases ha
      exact ⟨rfl, rfl, .value _ _, rfl, by simp [rank]⟩
  | red_seqor_true _ _ _ _ _ hs' =>
    cases h with
    | orFalse ha hs =>
      cases ha
      cases (hs m).symm.trans hs'
    | orTrue ha hs =>
      cases ha
      exact ⟨rfl, rfl, .value _ _, rfl, by simp [rank]⟩
  | red_seqor_false _ _ _ _ _ hs' =>
    cases h with
    | orFalse ha _ hb hs =>
      cases ha
      exact ⟨rfl, rfl, .paren hb hs, rfl, by simp [rank]⟩
    | orTrue ha hs =>
      cases ha
      cases (hs m).symm.trans hs'
  | red_condition _ _ _ _ _ b _ hs' =>
    cases h with
    | cond ha hv hb hs =>
      cases ha
      cases (hv m).symm.trans hs'
      refine ⟨rfl, rfl, .paren hb hs, rfl, ?_⟩
      cases b <;> simp only [rank, if_true, if_false, Bool.false_eq_true] <;> omega
  | red_comma _ _ _ _ _ hty =>
    cases h with
    | comma ha _ hb => exact ⟨rfl, rfl, hb, hty, by simp only [rank]; omega⟩
  | _ => cases h

omit [ExternalCalls] in
theorem DenArgs.cast_eq {el : exprlist} {ts : List Ctypes.type} {vs ws : List Val}
    (h : DenArgs ge e R m el ts vs) (hc : cast_arguments m el ts ws) : ws = vs := by
  induction hc generalizing vs with
  | cast_args_nil => cases h; rfl
  | cast_args_cons _ _ _ _ _ _ _ hw _ ih =>
    cases h with
    | cons ha hs hr =>
      cases ha
      cases (hs m).symm.trans hw
      rw [ih hr]

omit [ExternalCalls] in
/-- A call redex enters exactly the function and arguments of the rules. -/
theorem Den.callred {a : expr} {v : Val} {fd : fundef} {vs : List Val} {ty : Ctypes.type}
    (h : Den ge e R m .RV a v) (hr : callred ge a m fd vs ty) :
    R fd vs v ∧ typeof a = ty ∧ 0 < rank a := by
  cases hr with
  | red_call _ _ _ _ _ _ _ _ _ _ hf hargs ht hc =>
    cases h with
    | call ha hc' hf' ht' hs hR =>
      cases ha
      cases hf'.symm.trans hf
      cases hc'.symm.trans hc
      rw [hs.cast_eq hargs]
      exact ⟨hR, rfl, by simp [rank]⟩

/-- What a caller may assume about a call: it silently comes back with the
    given result in a grown memory, for any continuation of the caller. -/
def Returns (ge : genv) (R : Results) : Prop :=
  ∀ fd vs v, R fd vs v → ∀ r k m, call_cont k = k →
    (∀ m', Grows m m' → Exits ge r (.Returnstate v k m')) → Exits ge r (.Callstate fd vs k m)

variable {f : function} {k : cont} {r : Int32}

theorem Exits.returned {v : Val} {C : expr → expr} {ty : Ctypes.type}
    (h : Exits ge r (.ExprState f (C (.Eval v ty)) k e m)) :
    Exits ge r (.Returnstate v (.Kcall f e C ty k) m) := by
  refine Exits.unique_step (.inr (.step_returnstate ..)) (by intro x hx; cases hx) ?_ h
  rintro t z (hz | hz) <;> cases hz
  exact ⟨rfl, rfl⟩

/-- One step of an expression that has a value. Either a reduction inside
    this activation, or entry to a call whose return fills the hole. -/
theorem Den.estep {a : expr} {v : Val} {t : Trace} {s : state} (h : Den ge e R m .RV a v)
    (hs : estep ge (.ExprState f a k e m) t s) :
    t = E0 ∧ ((∃ z, s = .ExprState f z k e m ∧ Den ge e R m .RV z v ∧
        typeof z = typeof a ∧ rank z < rank a) ∨
      ∃ fd vs C ty w, s = .Callstate fd vs (.Kcall f e C ty k) m ∧ R fd vs w ∧
        ∀ m', Grows m m' → Den ge e R m' .RV (C (.Eval w ty)) v ∧
          typeof (C (.Eval w ty)) = typeof a ∧ rank (C (.Eval w ty)) < rank a) := by
  cases hs with
  | step_lred C _ x _ _ _ y m' hr hc =>
    obtain ⟨b, hb, rep⟩ := Den.context hc x v h
    obtain ⟨rfl, hy, ht, hw⟩ := hb.lred hr
    exact ⟨rfl, .inl ⟨C y, rfl, rep _ y (.refl _) hy ht hw⟩⟩
  | step_rred C _ x _ _ _ _ y m' hr hc =>
    obtain ⟨w, hw, rep⟩ := Den.context hc x v h
    obtain ⟨rfl, rfl, hy, ht, hl⟩ := hw.rred hr
    exact ⟨rfl, .inl ⟨C y, rfl, rep _ y (.refl _) hy ht hl⟩⟩
  | step_call C _ x _ _ _ fd vs ty hr hc =>
    obtain ⟨w, hw, rep⟩ := Den.context hc x v h
    obtain ⟨hR, ht, hpos⟩ := hw.callred hr
    exact ⟨rfl, .inr ⟨fd, vs, C, ty, w, rfl, hR, fun m' hg =>
      rep m' _ hg (.value _ _) ht.symm (by simpa [rank] using hpos)⟩⟩
  | step_stuck C _ x _ _ _ K hc hn =>
    obtain ⟨w, hw, _⟩ := Den.context hc x v h
    exact (hn hw.safe).elim

theorem Den.progress {a : expr} {v : Val} (f : function) (k : cont) (h : Den ge e R m .RV a v) :
    a = .Eval v (typeof a) ∨ ∃ t z, Csem.step ge (.ExprState f a k e m) t z := by
  rcases h.reducible with ⟨w, ty, rfl⟩ | ⟨K', C, a', hC, rfl, hr⟩
  · cases h; exact .inl rfl
  · refine .inr ?_
    cases hr with
    | left hr => exact ⟨_, _, .inl (.step_lred _ _ _ _ _ _ _ _ hr hC)⟩
    | right hr => exact ⟨_, _, .inl (.step_rred _ _ _ _ _ _ _ _ _ hr hC)⟩
    | call hr => exact ⟨_, _, .inl (.step_call _ _ _ _ _ _ _ _ _ hr hC)⟩

omit [ExternalCalls] in
theorem Den.of_val {a : expr} {v w : Val} {ty : Ctypes.type} (h : Den ge e R m .RV a v)
    (ha : a = .Eval w ty) : a = .Eval v (typeof a) := by
  subst ha; cases h; rfl

/-- Every evaluation order of an expression with calls, nested to any
    depth, reaches its value. The rest of the program is entered with a
    memory in which all blocks of the caller are unchanged. -/
theorem Den.exits {m : Mem} (hR : Returns ge R) {a : expr} {v : Val} (h : Den ge e R m .RV a v)
    (next : ∀ m', Grows m m' → Exits ge r (.ExprState f (.Eval v (typeof a)) k e m')) :
    Exits ge r (.ExprState f a k e m) := by
  by_cases ha : a = .Eval v (typeof a)
  · rw [ha]; exact next m (.refl m)
  obtain ⟨t, z, hz⟩ := (h.progress f k).resolve_left ha
  have inv : ∀ t s, Csem.step ge (.ExprState f a k e m) t s →
      Csem.estep ge (.ExprState f a k e m) t s := by
    rintro t s (hs | hs)
    · exact hs
    · cases hs <;> exact (ha (h.of_val rfl)).elim
  obtain ⟨rfl, _⟩ := h.estep (inv t z hz)
  refine .next (by intro x hx; cases hx) ⟨_, hz⟩ (fun t s hs => (h.estep (inv t s hs)).1) ?_
  intro t s hs
  rcases (h.estep (inv t s hs)).2 with ⟨z, rfl, hz, ht, hl⟩ | ⟨fd, vs, C, ty, w, rfl, hw, rest⟩
  · exact Den.exits hR hz (by rw [ht]; exact next)
  · refine hR fd vs w hw r _ m rfl fun m' hg => Exits.returned ?_
    obtain ⟨hz, ht, hl⟩ := rest m' hg
    exact Den.exits hR hz fun m'' hg' => by rw [ht]; exact next m'' (hg.trans hg')
termination_by rank a

end LCC.Cfrontend.C2CProof.Calls
