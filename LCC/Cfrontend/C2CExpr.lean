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
  | .Ecast a ty => do
    let v ← evalPure ge e m a
    sem_cast v (typeof a) ty m
  | .Esizeof ty _ => some (Vptrofs (POfs.repr (sizeof ge ty)))
  | .Ealignof ty _ => some (Vptrofs (POfs.repr (alignof ge ty)))
  | _ => none

/-- A structural rank which ignores the size of a runtime value. -/
def work : expr → Nat
  | .Eval .. | .Eloc .. => 0
  | .Evalof a _ | .Eunop _ a _ | .Ecast a _ => work a + 1
  | .Ebinop _ a b _ => work a + work b + 1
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

theorem evalPure_simple {a : expr} {v : Val} (h : evalPure ge e m a = some v) :
    Cstrategy.eval_simple_rvalue ge e m a v := by
  cases ha : a <;> rw [ha] at h <;> simp only [evalPure, bind, Option.bind_eq_some_iff] at h <;> try contradiction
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
    exact .esr_unop _ _ _ _ _ (evalPure_simple h₁) hs
  case Ebinop =>
    obtain ⟨v₁, h₁, v₂, h₂, hs⟩ := h
    exact .esr_binop _ _ _ _ _ _ _ (evalPure_simple h₁) (evalPure_simple h₂) hs
  case Ecast =>
    obtain ⟨v₁, h₁, hs⟩ := h
    exact .esr_cast _ _ _ _ (evalPure_simple h₁) hs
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
  case ctx_unop C op ty _ ih | ctx_cast C ty _ ih | ctx_binop_left C op r ty _ ih =>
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

private theorem stuck_never {f : function} {k : cont} {t : Trace} :
    ¬Smallstep.Star step ge .Stuckstate t (.ExprState f a k e m) := by
  intro hs
  cases hs with
  | step hs => rcases hs with hs | hs <;> cases hs

theorem evalPure_ready (f : function) (k : cont) (h : evalPure ge e m a = some v) :
    imm_safe ge e .RV a m ∧
    (a = .Eval v (typeof a) ∨ ∃ z, step ge (.ExprState f a k e m) E0 z) := by
  have hs := Cstrategy.eval_simple_rvalue_steps ge f k e m a v
    (evalPure_simple h) _ (.ctx_top _)
  rcases Smallstep.star_inv step hs with ⟨heq, _⟩ | hp
  · have ha : a = .Eval v (typeof a) := (state.ExprState.inj heq).2.1.symm
    exact ⟨by rw [ha]; constructor, .inl ha⟩
  cases hp with
  | left hs hstar ht =>
    obtain ⟨rfl, _⟩ := Eapp_E0_inv ht.symm
    refine ⟨?_, .inr ⟨_, hs⟩⟩
    rcases hs with hs | hs
    · cases hs with
      | step_lred _ _ _ _ _ _ _ _ hr hc => exact .imm_safe_lred _ _ _ _ _ _ hr hc
      | step_rred _ _ _ _ _ _ _ _ _ hr hc => exact .imm_safe_rred _ _ _ _ _ _ _ hr hc
      | step_call _ _ _ _ _ _ _ _ _ hr hc => exact .imm_safe_callred _ _ _ _ _ _ _ hr hc
      | step_stuck => exact False.elim (stuck_never hstar)
    · cases hs <;> constructor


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
  case red_unop _ _ _ _ _ _ hs | red_binop _ _ _ _ _ _ _ _ hs | red_cast _ _ _ _ _ hs =>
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
    | RV => exact (evalPure_ready f k hw).1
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
  have progress := (evalPure_ready f k h).2.resolve_left ha
  have inv : ∀ t s, step ge (.ExprState f a k e m) t s →
      t = E0 ∧ ∃ z, s = .ExprState f z k e m ∧ evalPure ge e m z = some v ∧
        typeof z = typeof a ∧ work z < work a := by
    intro t s hs
    rcases hs with hs | hs
    · exact evalPure_estep h hs
    cases hs <;> simp [evalPure] at h <;> cases h <;> exact False.elim (ha rfl)
  refine .next (by intro x hx; cases hx) progress (fun t s hs => (inv t s hs).1) ?_
  intro t s hs
  obtain ⟨_, z, rfl, hz, ht, hl⟩ := inv t s hs
  exact evalPure_exits hz (by rw [ht]; exact next)
termination_by work a

end LCC.Cfrontend.C2CProof
