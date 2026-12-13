/-
  Validation of pure expressions in the Csyntax output of C2C. This
  executable evaluator uses the actual memory and Cop operations.
  Its soundness theorem treats both orders of reduction under Ebinop.
-/
import LCC.Cfrontend.C2CExit
import LCC.Cfrontend.Cexec

namespace LCC.Cfrontend.C2CProof
open Csem Ctypes Csyntax Cop

/-- A local object, before or after the local-variable reduction. -/
def localBlock (e : env) : expr → Option Block
  | .Evar id ty => do
    let (b, ty') ← PTree.get id e
    if ty = ty' then some b else none
  | .Eloc b ofs .Full _ => if ofs = POfs.zero then some b else none
  | _ => none

/-- Ordinary by-value memory operations only. -/
def plainChunk (ty : Ctypes.type) : Option MemoryChunk :=
  if type_is_volatile ty then none else
    match access_mode ty with
    | .By_value chunk => some chunk
    | _ => none

theorem plainChunk_inv {ty : Ctypes.type} {chunk : MemoryChunk}
    (h : plainChunk ty = some chunk) :
    access_mode ty = .By_value chunk ∧ type_is_volatile ty = false := by
  unfold plainChunk at h
  split at h
  · contradiction
  · split at h <;> simp_all

/-- Evaluate a side-effect-free expression, failing on undefined operations,
    volatile accesses and expressions outside the supported language. -/
def evalPure (ge : genv) (e : env) (m : Mem) : expr → Option Val
  | .Eval v _ => some v
  | .Evalof l ty => do
    if ty ≠ typeof l then none else
      let b ← localBlock e l
      let chunk ← plainChunk ty
      Mem.loadv chunk m (.Vptr b POfs.zero)
  | .Eunop op a _ => do
    let v ← evalPure ge e m a
    sem_unary_operation op v (typeof a) m
  | .Ebinop op a b _ => do
    let v ← evalPure ge e m a
    let w ← evalPure ge e m b
    sem_binary_operation ge op v (typeof a) w (typeof b) m
  | .Eseqand a b _ => do
    let v ← evalPure ge e m a
    let flag ← bool_val v (typeof a) m
    if flag then
      let w ← evalPure ge e m b
      sem_cast w (typeof b) type_bool m
    else some (.Vint I32.zero)
  | .Eseqor a b _ => do
    let v ← evalPure ge e m a
    let flag ← bool_val v (typeof a) m
    if flag then some (.Vint I32.one)
    else
      let w ← evalPure ge e m b
      sem_cast w (typeof b) type_bool m
  | .Econdition a b c ty => do
    let v ← evalPure ge e m a
    let flag ← bool_val v (typeof a) m
    if flag then
      let w ← evalPure ge e m b
      sem_cast w (typeof b) ty m
    else
      let w ← evalPure ge e m c
      sem_cast w (typeof c) ty m
  | .Ecomma a b ty => do
    let _ ← evalPure ge e m a
    if typeof b = ty then evalPure ge e m b else none
  | .Ecast a ty | .Eparen a ty _ => do
    let v ← evalPure ge e m a
    sem_cast v (typeof a) ty m
  | .Esizeof ty _ => some (Vptrofs (POfs.repr (sizeof ge ty)))
  | .Ealignof ty _ => some (Vptrofs (POfs.repr (alignof ge ty)))
  | _ => none

/-- A structural rank which ignores the size of a runtime value. -/
def work : expr → Nat
  | .Eval .. | .Eloc .. => 0
  | .Evalof a _ | .Eunop _ a _ | .Ecast a _ | .Eparen a _ _ => work a + 1
  | .Ebinop _ a b _ | .Ecomma a b _ => work a + work b + 1
  | .Eseqand a b _ | .Eseqor a b _ => work a + work b + 2
  | .Econdition a b c _ => work a + work b + work c + 2
  | _ => 1

variable {ge : genv} {e : env} {m : Mem} {a : expr} {b : Block} {v : Val}

theorem localBlock_inv (h : localBlock e a = some b) :
    a = .Eloc b POfs.zero .Full (typeof a) ∨
    ∃ id ty, a = .Evar id ty ∧ PTree.get id e = some (b, ty) := by
  cases a <;> try contradiction
  case Evar id ty =>
    right
    simp only [localBlock, bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨b', ty'⟩, hp, h⟩ := h
    simp at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨id, _, rfl, hp⟩
  case Eloc b' ofs bf ty =>
    cases bf <;> simp [localBlock] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .inl rfl

theorem evalPure_simple {a : expr} {v : Val} (hsimple : Cstrategy.simple a = true)
    (h : evalPure ge e m a = some v) :
    Cstrategy.eval_simple_rvalue ge e m a v := by
  cases ha : a <;> rw [ha] at h hsimple <;>
    simp only [evalPure, bind, Option.bind_eq_some_iff] at h <;> try contradiction
  case Eval => cases h; constructor
  case Evalof l ty =>
    split at h
    · contradiction
    next heq =>
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨b, hb, chunk, hc, hl⟩ := h
      obtain ⟨hmode, hvol⟩ := plainChunk_inv hc
      refine .esr_rvalof b POfs.zero .Full l ty v ?_ (by exact Classical.byContradiction heq)
        hvol (.deref_loc_value _ _ hmode hvol hl)
      rcases localBlock_inv hb with h | ⟨id, ty', rfl, hget⟩
      · rw [h]; constructor
      · exact .esl_var_local _ _ _ hget
  case Eunop =>
    obtain ⟨v₁, h₁, hs⟩ := h
    exact .esr_unop _ _ _ _ _ (evalPure_simple hsimple h₁) hs
  case Ebinop =>
    obtain ⟨v₁, h₁, v₂, h₂, hs⟩ := h
    simp only [Cstrategy.simple, Bool.and_eq_true] at hsimple
    exact .esr_binop _ _ _ _ _ _ _ (evalPure_simple hsimple.1 h₁)
      (evalPure_simple hsimple.2 h₂) hs
  case Ecast =>
    obtain ⟨v₁, h₁, hs⟩ := h
    exact .esr_cast _ _ _ _ (evalPure_simple hsimple h₁) hs
  case Esizeof => cases h; constructor
  case Ealignof => cases h; constructor
termination_by a
decreasing_by all_goals subst a; simp_wf <;> omega


/-- Give the hole the correct observation, a block for an lvalue and
    a machine value for an rvalue. -/
abbrev Result : kind → Type
  | .LV => Block
  | .RV => Val

def observe (ge : genv) (e : env) (m : Mem) : (K : kind) → expr → Option (Result K)
  | .LV => localBlock e
  | .RV => evalPure ge e m

/-- A successful evaluation checks all active holes. Replacing a hole
    by an equivalent smaller expression preserves the complete evaluation. -/
theorem observe_context {K K' : kind} {C : expr → expr}
    (hc : context K K' C) (a : expr) :
    ∀ x, observe ge e m K' (C a) = some x →
    ∃ y, observe ge e m K a = some y ∧ ∀ z,
      observe ge e m K z = some y → typeof z = typeof a → work z < work a →
      observe ge e m K' (C z) = some x ∧ typeof (C z) = typeof (C a) ∧
        work (C z) < work (C a) := by
  induction hc using context.rec (motive_2 := fun _ _ => True)
  case ctx_top =>
    intro x h
    exact ⟨x, h, fun _ hz ht hw => ⟨hz, ht, hw⟩⟩
  case ctx_list_head | ctx_list_tail => trivial
  all_goals
    intro x h
    simp only [observe, evalPure, bind, Option.bind_eq_some_iff, localBlock] at h
    try contradiction
  case ctx_rvalof C ty _ ih =>
    split at h
    · contradiction
    next heq =>
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨b, hb, h⟩ := h
      obtain ⟨y, hy, rep⟩ := ih b hb
      refine ⟨y, hy, ?_⟩
      intro z hz ht hw
      obtain ⟨hnew, hty, hlt⟩ := rep z hz ht hw
      refine ⟨?_, rfl, by simp [work, hlt]⟩
      simp only [observe, evalPure, hty, heq, ↓reduceIte, bind, Option.bind_eq_some_iff]
      exact ⟨b, hnew, h⟩
  case ctx_unop C op ty _ ih | ctx_cast C ty _ ih | ctx_binop_left C op r ty _ ih
     | ctx_seqand C b ty _ ih | ctx_seqor C b ty _ ih | ctx_condition C b c ty _ ih
     | ctx_comma C b ty _ ih | ctx_paren C ty ty' _ ih =>
    obtain ⟨u, hu, hs⟩ := h
    obtain ⟨y, hy, rep⟩ := ih u hu
    refine ⟨y, hy, ?_⟩
    intro z hz ht hw
    obtain ⟨hnew, hty, hlt⟩ := rep z hz ht hw
    refine ⟨?_, rfl, by simp [work, hlt]⟩
    simp only [observe, evalPure, hty, bind, Option.bind_eq_some_iff]
    exact ⟨u, hnew, hs⟩
  case ctx_binop_right C op l ty _ ih =>
    obtain ⟨u, hu, w, hw, hs⟩ := h
    obtain ⟨y, hy, rep⟩ := ih w hw
    refine ⟨y, hy, ?_⟩
    intro z hz ht hwork
    obtain ⟨hnew, hty, hlt⟩ := rep z hz ht hwork
    refine ⟨?_, rfl, by simp [work, hlt]⟩
    simp only [observe, evalPure, hty, bind, Option.bind_eq_some_iff]
    exact ⟨u, hu, w, hnew, hs⟩

variable [ExternalCalls]

/-- Either reduce the hole, or use the supplied progress certificate once
    it is a value. Csem contexts never enter the skipped operand. -/
private theorem safe_under {C : expr → expr}
    (h : evalPure ge e m a = some v) (safe : imm_safe ge e .RV a m)
    (hc : context .RV .RV C)
    (next : imm_safe ge e .RV (C (.Eval v (typeof a))) m) :
    imm_safe ge e .RV (C a) m := by
  cases safe with
  | imm_safe_val => cases h; exact next
  | imm_safe_lred _ D _ _ _ _ hr hd =>
    exact .imm_safe_lred _ (fun x => C (D x)) _ _ _ _ hr (Cstrategy.context_compose _ _ _ hc _ D hd)
  | imm_safe_rred _ D _ _ _ _ _ hr hd =>
    exact .imm_safe_rred _ (fun x => C (D x)) _ _ _ _ _ hr (Cstrategy.context_compose _ _ _ hc _ D hd)
  | imm_safe_callred _ D _ _ _ _ _ hr hd =>
    exact .imm_safe_callred _ (fun x => C (D x)) _ _ _ _ _ hr (Cstrategy.context_compose _ _ _ hc _ D hd)

private theorem safe_red {a' : expr} (hr : rred ge a m E0 a' m) :
    imm_safe ge e .RV a m :=
  .imm_safe_rred _ _ _ _ _ _ _ hr (.ctx_top _)

theorem evalPure_safe {a : expr} {v : Val} (h : evalPure ge e m a = some v) :
    imm_safe ge e .RV a m := by
  cases ha : a <;> rw [ha] at h <;>
    simp only [evalPure, bind, Option.bind_eq_some_iff] at h <;> try contradiction
  case Eval => constructor
  case Evalof l ty =>
    split at h
    · contradiction
    next heq =>
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨b, hb, chunk, hc, hl⟩ := h
      obtain ⟨hmode, hvol⟩ := plainChunk_inv hc
      have ht := (Classical.byContradiction heq).symm
      rcases localBlock_inv hb with hx | ⟨id, ty', rfl, hget⟩
      · rw [hx, ht]
        exact safe_red (.red_rvalof _ _ _ _ _ _ _ (.deref_loc_value _ _ hmode hvol hl))
      · exact .imm_safe_lred _ _ _ _ _ _ (.red_var_local _ _ _ _ hget)
          (.ctx_rvalof _ _ _ (.ctx_top _))
  case Eunop op x ty =>
    obtain ⟨w, hx, hs⟩ := h
    refine safe_under hx (evalPure_safe hx) (.ctx_unop _ _ op ty (.ctx_top _)) ?_
    exact safe_red (.red_unop _ _ _ _ _ _ hs)
  case Ebinop op x y ty =>
    obtain ⟨u, hx, w, hy, hs⟩ := h
    refine safe_under hx (evalPure_safe hx) (.ctx_binop_left _ _ op y ty (.ctx_top _)) ?_
    refine safe_under hy (evalPure_safe hy) (.ctx_binop_right _ _ op _ ty (.ctx_top _)) ?_
    exact safe_red (.red_binop _ _ _ _ _ _ _ _ hs)
  case Ecast x ty =>
    obtain ⟨w, hx, hs⟩ := h
    refine safe_under hx (evalPure_safe hx) (.ctx_cast _ _ ty (.ctx_top _)) ?_
    exact safe_red (.red_cast _ _ _ _ _ hs)
  case Eparen x ty' ty =>
    obtain ⟨w, hx, hs⟩ := h
    refine safe_under hx (evalPure_safe hx) (.ctx_paren _ _ ty' ty (.ctx_top _)) ?_
    exact safe_red (.red_paren _ _ _ _ _ _ hs)
  case Eseqand x y ty =>
    obtain ⟨w, hx, b, hb, _⟩ := h
    refine safe_under hx (evalPure_safe hx) (.ctx_seqand _ _ y ty (.ctx_top _)) ?_
    cases b
    · exact safe_red (.red_seqand_false _ _ _ _ _ hb)
    · exact safe_red (.red_seqand_true _ _ _ _ _ hb)
  case Eseqor x y ty =>
    obtain ⟨w, hx, b, hb, _⟩ := h
    refine safe_under hx (evalPure_safe hx) (.ctx_seqor _ _ y ty (.ctx_top _)) ?_
    cases b
    · exact safe_red (.red_seqor_false _ _ _ _ _ hb)
    · exact safe_red (.red_seqor_true _ _ _ _ _ hb)
  case Econdition x y z ty =>
    obtain ⟨w, hx, b, hb, _⟩ := h
    refine safe_under hx (evalPure_safe hx) (.ctx_condition _ _ y z ty (.ctx_top _)) ?_
    exact safe_red (.red_condition _ _ _ _ _ _ _ hb)
  case Ecomma x y ty =>
    obtain ⟨w, hx, h⟩ := h
    split at h
    next heq =>
      refine safe_under hx (evalPure_safe hx) (.ctx_comma _ _ y ty (.ctx_top _)) ?_
      exact safe_red (.red_comma _ _ _ _ _ heq)
    · contradiction
  case Esizeof => exact safe_red (.red_sizeof ..)
  case Ealignof => exact safe_red (.red_alignof ..)
termination_by a
decreasing_by all_goals subst a; simp_wf <;> omega

theorem evalPure_progress (f : function) (k : cont) (h : evalPure ge e m a = some v) :
    a = .Eval v (typeof a) ∨ ∃ t z, step ge (.ExprState f a k e m) t z := by
  cases evalPure_safe h with
  | imm_safe_val => cases h; exact .inl rfl
  | imm_safe_lred _ _ _ _ _ _ hr hc =>
    exact .inr ⟨_, _, .inl (.step_lred _ _ _ _ _ _ _ _ hr hc)⟩
  | imm_safe_rred _ _ _ _ _ _ _ hr hc =>
    exact .inr ⟨_, _, .inl (.step_rred _ _ _ _ _ _ _ _ _ hr hc)⟩
  | imm_safe_callred _ _ _ _ _ _ _ hr hc =>
    exact .inr ⟨_, _, .inl (.step_call _ _ _ _ _ _ _ _ _ hr hc)⟩

omit [ExternalCalls] in
theorem localBlock_lred {a' : expr} {m' : Mem}
    (h : localBlock e a = some b) (hr : lred ge e a m a' m') :
    m' = m ∧ localBlock e a' = some b ∧ typeof a' = typeof a ∧ work a' < work a := by
  rcases localBlock_inv h with ha | ⟨id, ty, rfl, hget⟩
  · rw [ha] at hr; cases hr
  cases hr with
  | red_var_local _ _ _ b' hget' =>
    obtain rfl := (Prod.mk.inj (Option.some.inj (hget.symm.trans hget'))).1
    simp [localBlock, typeof, work]
  | red_var_global _ _ _ _ hn => simp [hget] at hn

omit [ExternalCalls] in
theorem plain_load_inv {chunk : MemoryChunk} {ty : Ctypes.type}
    {w : Val} {t : Trace}
    (hc : plainChunk ty = some chunk) (hl : Mem.loadv chunk m (.Vptr b POfs.zero) = some v)
    (hd : deref_loc ge ty m b POfs.zero .Full t w) : t = E0 ∧ w = v := by
  obtain ⟨hmode, hvol⟩ := plainChunk_inv hc
  cases hd with
  | deref_loc_value _ _ hm _ hw =>
    cases hmode.symm.trans hm
    exact ⟨rfl, Option.some.inj (hw.symm.trans hl)⟩
  | deref_loc_volatile _ _ _ _ hv => simp [hvol] at hv
  | deref_loc_reference hm | deref_loc_copy hm => simp [hmode] at hm

theorem evalPure_rred {a' : expr} {m' : Mem} {t : Trace}
    (h : evalPure ge e m a = some v) (hr : rred ge a m t a' m') :
    t = E0 ∧ m' = m ∧ evalPure ge e m a' = some v ∧
      typeof a' = typeof a ∧ work a' < work a := by
  cases hr <;> simp only [evalPure, typeof, bind, Option.bind_some] at h <;> try contradiction
  case red_rvalof =>
    rename_i b ofs bf ty w hd
    cases bf <;> simp [localBlock] at h
    by_cases ho : ofs = POfs.zero
    case neg => simp [ho] at h
    subst ofs
    simp [Option.bind_eq_some_iff] at h
    obtain ⟨chunk, hc, hl⟩ := h
    obtain ⟨rfl, rfl⟩ := plain_load_inv hc hl hd
    simp [evalPure, typeof, work]
  case red_seqand_true _ _ _ _ _ hb | red_seqor_false _ _ _ _ _ hb =>
    simp [hb] at h
    exact ⟨rfl, rfl, h, rfl, by simp [work]⟩
  case red_seqand_false _ _ _ _ _ hb | red_seqor_true _ _ _ _ _ hb =>
    simp [hb] at h
    subst v
    exact ⟨rfl, rfl, rfl, rfl, by simp [work]⟩
  case red_condition _ _ _ _ _ _ b hb =>
    cases b <;> simp [hb] at h ⊢ <;>
      exact ⟨h, rfl, by simp only [work]; omega⟩
  case red_comma =>
    simp at h
    exact ⟨rfl, rfl, h.2, h.1, by simp [work]⟩
  case red_unop _ _ _ _ _ _ hs | red_binop _ _ _ _ _ _ _ _ hs | red_cast _ _ _ _ _ hs
     | red_paren _ _ _ _ _ _ hs =>
    obtain rfl := Option.some.inj (hs.symm.trans h)
    simp [evalPure, typeof, work]
  all_goals cases h <;> simp [evalPure, typeof, work]

theorem evalPure_estep {f : function} {k : cont} {t : Trace} {s : state}
    (h : evalPure ge e m a = some v)
    (hs : estep ge (.ExprState f a k e m) t s) :
    t = E0 ∧ ∃ z, s = .ExprState f z k e m ∧ evalPure ge e m z = some v ∧
      typeof z = typeof a ∧ work z < work a := by
  cases hs with
  | step_lred C _ x _ _ _ y m' hr hc =>
    obtain ⟨b, hb, rep⟩ := observe_context (ge := ge) (e := e) (m := m) hc x v h
    obtain ⟨rfl, hy, ht, hw⟩ := localBlock_lred hb hr
    exact ⟨rfl, C y, rfl, rep y hy ht hw⟩
  | step_rred C _ x _ _ _ _ y m' hr hc =>
    obtain ⟨w, hw, rep⟩ := observe_context (ge := ge) (e := e) (m := m) hc x v h
    obtain ⟨rfl, rfl, hy, ht, hl⟩ := evalPure_rred hw hr
    exact ⟨rfl, C y, rfl, rep y hy ht hl⟩
  | step_call C _ x _ _ _ _ _ _ hr hc =>
    obtain ⟨w, hw, _⟩ := observe_context (ge := ge) (e := e) (m := m) hc x v h
    cases hr
    contradiction
  | step_stuck C _ x _ _ _ K hc hn =>
    obtain ⟨w, hw, _⟩ := observe_context (ge := ge) (e := e) (m := m) hc x v h
    exfalso
    apply hn
    cases K with
    | RV => exact evalPure_safe hw
    | LV =>
      rcases localBlock_inv hw with hx | ⟨id, ty, rfl, hget⟩
      · rw [hx]; constructor
      · exact .imm_safe_lred _ _ _ _ _ _ (.red_var_local _ _ _ _ hget) (.ctx_top _)

/-- All Csem evaluation orders reach the same typed value, silently,
    with the same memory. The continuation is arbitrary. -/
theorem evalPure_exits {f : function} {k : cont} {r : Int32} {a : expr}
    (h : evalPure ge e m a = some v)
    (next : Exits ge r (.ExprState f (.Eval v (typeof a)) k e m)) :
    Exits ge r (.ExprState f a k e m) := by
  by_cases ha : a = .Eval v (typeof a)
  · rwa [ha]
  obtain ⟨t, z, hz⟩ := (evalPure_progress f k h).resolve_left ha
  have inv : ∀ t s, step ge (.ExprState f a k e m) t s →
      t = E0 ∧ ∃ z, s = .ExprState f z k e m ∧ evalPure ge e m z = some v ∧
        typeof z = typeof a ∧ work z < work a := by
    intro t s hs
    rcases hs with hs | hs
    · exact evalPure_estep h hs
    cases hs <;> simp [evalPure] at h <;> cases h <;> exact False.elim (ha rfl)
  obtain ⟨rfl, _⟩ := inv t z hz
  refine .next (by intro x hx; cases hx) ⟨_, hz⟩ (fun t s hs => (inv t s hs).1) ?_
  intro t s hs
  obtain ⟨_, z, rfl, hz, ht, hl⟩ := inv t s hs
  exact evalPure_exits hz (by rw [ht]; exact next)
termination_by work a

end LCC.Cfrontend.C2CProof
