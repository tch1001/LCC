/-
  Isolated nonvolatile scalar assignments. The left and right operands
  may reduce in either order. Every reduction of an operand preserves the
  input memory, until the final assignment redex commits the store.
-/
import LCC.Cfrontend.C2CExpr

namespace LCC.Cfrontend.C2CProof
open Csem Ctypes Csyntax Cop

def evalAssign (ge : genv) (e : env) (m : Mem) (l a : expr) (ty : Ctypes.type) :
    Option Mem := do
  if typeof l ≠ ty then none else
    let b ← localBlock e l
    let chunk ← plainChunk ty
    let v ← evalPure ge e m a
    let w ← sem_cast v (typeof a) ty m
    Mem.storev chunk m (.Vptr b POfs.zero) w

variable {ge : genv} {e : env} {m m' : Mem} {l a : expr} {ty : Ctypes.type}
  {w : Val} {b : Block} {chunk : MemoryChunk} {t : Trace}

def Writes (ge : genv) (e : env) (m : Mem) (l a : expr) (ty : Ctypes.type)
    (w : Val) (m' : Mem) : Prop :=
  typeof l = ty ∧ ∃ b chunk v,
    localBlock e l = some b ∧ plainChunk ty = some chunk ∧
    evalPure ge e m a = some v ∧ sem_cast v (typeof a) ty m = some w ∧
    Mem.storev chunk m (.Vptr b POfs.zero) w = some m'

theorem evalAssign_inv (h : evalAssign ge e m l a ty = some m') :
    ∃ w, Writes ge e m l a ty w m' := by
  unfold evalAssign at h
  split at h
  · contradiction
  next heq =>
    simp only [bind, Option.bind_eq_some_iff] at h
    obtain ⟨b, hb, ch, hc, v, hv, w, hw, hs⟩ := h
    exact ⟨w, Classical.byContradiction heq, b, ch, v, hb, hc, hv, hw, hs⟩

theorem plain_store_inv {m'' : Mem} {w' : Val}
    (hc : plainChunk ty = some chunk)
    (hs : Mem.storev chunk m (.Vptr b POfs.zero) w = some m')
    (ha : assign_loc ge ty m b POfs.zero .Full w t m'' w') :
    t = E0 ∧ m'' = m' ∧ w' = w := by
  obtain ⟨hmode, hvol⟩ := plainChunk_inv hc
  cases ha with
  | assign_loc_value _ _ _ hm _ hstore =>
    cases hmode.symm.trans hm
    exact ⟨rfl, Option.some.inj (hstore.symm.trans hs), rfl⟩
  | assign_loc_volatile _ _ _ _ _ hv => simp [hvol] at hv
  | assign_loc_copy _ _ _ _ hm => simp [hmode] at hm

variable [ExternalCalls] {f : function} {k : cont} {s : state}

theorem Writes.ready (f : function) (k : cont) (h : Writes ge e m l a ty w m') :
    imm_safe ge e .RV (.Eassign l a ty) m := by
  obtain ⟨ht, b, ch, v, hb, hc, hv, hw, hs⟩ := h
  rcases localBlock_inv hb with hl | ⟨id, ty', rfl, hget⟩
  · rw [hl, ht]
    cases (evalPure_ready f k hv).1 with
    | imm_safe_val v' ty' =>
      simp [evalPure] at hv
      subst v'
      obtain ⟨hm, hvol⟩ := plainChunk_inv hc
      exact .imm_safe_rred _ _ _ _ _ _ _
        (.red_assign _ _ _ _ _ _ _ _ _ _ _ hw (.assign_loc_value _ _ _ hm hvol hs))
        (.ctx_top _)
    | imm_safe_lred _ _ _ _ _ _ hr hc =>
      exact .imm_safe_lred _ _ _ _ _ _ hr (.ctx_assign_right _ _ _ _ hc)
    | imm_safe_rred _ _ _ _ _ _ _ hr hc =>
      exact .imm_safe_rred _ _ _ _ _ _ _ hr (.ctx_assign_right _ _ _ _ hc)
    | imm_safe_callred _ _ _ _ _ _ _ hr hc =>
      exact .imm_safe_callred _ _ _ _ _ _ _ hr (.ctx_assign_right _ _ _ _ hc)
  · exact .imm_safe_lred _ _ _ _ _ _ (.red_var_local _ _ _ _ hget)
      (.ctx_assign_left _ _ _ _ (.ctx_top _))

theorem Writes.progress (f : function) (k : cont) (h : Writes ge e m l a ty w m') :
    ∃ t s, estep ge (.ExprState f (.Eassign l a ty) k e m) t s := by
  have safe := h.ready f k
  generalize ha : expr.Eassign l a ty = x at safe
  cases safe with
  | imm_safe_val => contradiction
  | imm_safe_lred _ _ _ _ _ _ hr hc =>
    exact ⟨_, _, .step_lred _ _ _ _ _ _ _ _ hr hc⟩
  | imm_safe_rred _ _ _ _ _ _ _ hr hc =>
    exact ⟨_, _, .step_rred _ _ _ _ _ _ _ _ _ hr hc⟩
  | imm_safe_callred _ _ _ _ _ _ _ hr hc =>
    exact ⟨_, _, .step_call _ _ _ _ _ _ _ _ _ hr hc⟩

theorem Writes.red {z : expr} {m'' : Mem}
    (h : Writes ge e m l a ty w m') (hr : rred ge (.Eassign l a ty) m t z m'') :
    t = E0 ∧ m'' = m' ∧ z = .Eval w ty := by
  obtain ⟨ht, b, ch, v, hb, hc, hv, hw, hs⟩ := h
  cases hr with
  | red_assign =>
    rename_i b' ofs bf v' ty' w' w'' hcast hstore
    simp [evalPure] at hv
    subst v'
    obtain rfl := Option.some.inj (hcast.symm.trans hw)
    cases bf <;> simp [localBlock] at hb
    obtain ⟨rfl, rfl⟩ := hb
    obtain ⟨rfl, rfl, rfl⟩ := plain_store_inv hc hs hstore
    exact ⟨rfl, rfl, rfl⟩


theorem Writes.estep_inv (h : Writes ge e m l a ty w m')
    (hs : estep ge (.ExprState f (.Eassign l a ty) k e m) t s) :
    t = E0 ∧ (s = .ExprState f (.Eval w ty) k e m' ∨
      ∃ l' a', s = .ExprState f (.Eassign l' a' ty) k e m ∧
        Writes ge e m l' a' ty w m' ∧ work l' + work a' < work l + work a) := by
  have right {t' s'} (hs' : estep ge (.ExprState f a k e m) t' s') :
      t' = E0 ∧ ∃ a', s' = .ExprState f a' k e m ∧
        Writes ge e m l a' ty w m' ∧ work l + work a' < work l + work a := by
    obtain ⟨ht, b, ch, v, hb, hc, hv, hw, hst⟩ := h
    obtain ⟨ht', a', heq, hv', ha, hlt⟩ := evalPure_estep hv hs'
    rw [← ha] at hw
    exact ⟨ht', a', heq, ⟨ht, b, ch, v, hb, hc, hv', hw, hst⟩, Nat.add_lt_add_left hlt _⟩
  generalize ha : expr.Eassign l a ty = y at hs
  cases hs with
  | step_lred C _ x _ _ _ z m'' hr hc =>
    cases hc <;> cases ha
    case ctx_assign_left.refl =>
      rename_i hc
      cases hc <;> try contradiction
      case ctx_top =>
        obtain ⟨ht, b, ch, v, hb, rest⟩ := h
        obtain ⟨rfl, hb', ht', hw⟩ := localBlock_lred hb hr
        exact ⟨rfl, .inr ⟨z, _, rfl, ⟨ht'.trans ht, b, ch, v, hb', rest⟩,
          Nat.add_lt_add_right hw _⟩⟩
      all_goals obtain ⟨_, _, _, _, hb, _⟩ := h; contradiction
    case ctx_assign_right.refl =>
      rename_i hc
      obtain ⟨_, a', heq, rest⟩ := right (.step_lred _ _ _ _ _ _ _ _ hr hc)
      cases heq
      exact ⟨rfl, .inr ⟨_, _, rfl, rest⟩⟩
  | step_rred C _ x _ _ _ _ z m'' hr hc =>
    cases hc <;> cases ha
    case ctx_top.refl =>
      obtain ⟨rfl, rfl, rfl⟩ := h.red hr
      exact ⟨rfl, .inl rfl⟩
    case ctx_assign_left.refl =>
      rename_i hc
      cases hc <;> obtain ⟨_, _, _, _, hb, _⟩ := h <;> contradiction
    case ctx_assign_right.refl =>
      rename_i hc
      obtain ⟨ht, a', heq, rest⟩ := right (.step_rred _ _ _ _ _ _ _ _ _ hr hc)
      cases heq
      exact ⟨ht, .inr ⟨_, _, rfl, rest⟩⟩
  | step_call C _ x _ _ _ _ _ _ hr hc =>
    cases hc <;> cases ha
    case ctx_top.refl => cases hr
    case ctx_assign_left.refl =>
      rename_i hc
      cases hc <;> obtain ⟨_, _, _, _, hb, _⟩ := h <;> contradiction
    case ctx_assign_right.refl =>
      rename_i hc
      obtain ⟨_, _, heq, _⟩ := right (.step_call _ _ _ _ _ _ _ _ _ hr hc)
      contradiction
  | step_stuck C _ x _ _ _ K hc hn =>
    cases hc <;> cases ha
    case ctx_top.refl => exact False.elim (hn (h.ready f k))
    case ctx_assign_left.refl =>
      rename_i hc
      obtain ⟨_, b, _, _, hb, _⟩ := h
      cases hc <;> try contradiction
      exfalso
      apply hn
      rcases localBlock_inv hb with hx | ⟨id, ty, rfl, hget⟩
      · dsimp only at hx; rw [hx]; constructor
      · exact .imm_safe_lred _ _ _ _ _ _ (.red_var_local _ _ _ _ hget) (.ctx_top _)
    case ctx_assign_right.refl =>
      rename_i hc
      obtain ⟨_, _, heq, _⟩ := right (.step_stuck _ _ _ _ _ _ _ hc hn)
      contradiction


theorem Writes.exits {l a : expr} {r : Int32}
    (h : Writes ge e m l a ty w m')
    (next : Exits ge r (.ExprState f (.Eval w ty) k e m')) :
    Exits ge r (.ExprState f (.Eassign l a ty) k e m) := by
  obtain ⟨t, z, hz⟩ := h.progress f k
  obtain ⟨rfl, _⟩ := h.estep_inv hz
  have inv : ∀ t z, step ge (.ExprState f (.Eassign l a ty) k e m) t z →
      estep ge (.ExprState f (.Eassign l a ty) k e m) t z := by
    rintro _ _ (hs | hs)
    · exact hs
    · cases hs
  refine .next (by intro x hx; cases hx) ⟨_, .inl hz⟩
    (fun t z hs => (h.estep_inv (inv t z hs)).1) ?_
  intro t z hs
  rcases (h.estep_inv (inv t z hs)).2 with rfl | ⟨l', a', rfl, h', hlt⟩
  · exact next
  · exact Writes.exits h' next
termination_by work l + work a

end LCC.Cfrontend.C2CProof
