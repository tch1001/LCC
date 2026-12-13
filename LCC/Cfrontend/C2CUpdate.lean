/-
  Validate compound assignment and prefix increment/decrement. Csem reads
  the destination after both operands have reduced, then constructs a
  regular assignment whose RHS uses that value.
-/
import LCC.Cfrontend.C2CAssign

namespace LCC.Cfrontend.C2CProof
open Csem Ctypes Csyntax Cop

def evalUpdate (ge : genv) (e : env) (m : Mem) (op : binary_operation)
    (l a : expr) (res ty : Ctypes.type) : Option Mem := do
  if typeof l ≠ ty then none else
    let b ← localBlock e l
    let ch ← plainChunk ty
    let v ← evalPure ge e m a
    let old ← Mem.loadv ch m (.Vptr b POfs.zero)
    evalAssign ge e m (.Eloc b POfs.zero .Full ty)
      (.Ebinop op (.Eval old ty) (.Eval v (typeof a)) res) ty

variable {ge : genv} {e : env} {m m' : Mem} {l a : expr} {ty res : Ctypes.type}
  {op : binary_operation} {t : Trace} {f : function} {k : cont} {s : state} {r : Int32}

theorem update_iff :
    evalUpdate ge e m op l a res ty = some m' ↔
    typeof l = ty ∧ ∃ b ch v old,
      localBlock e l = some b ∧ plainChunk ty = some ch ∧ evalPure ge e m a = some v ∧
      Mem.loadv ch m (.Vptr b POfs.zero) = some old ∧
      evalAssign ge e m (.Eloc b POfs.zero .Full ty)
        (.Ebinop op (.Eval old ty) (.Eval v (typeof a)) res) ty = some m' := by
  unfold evalUpdate
  split
  next h => simp [h]
  next h =>
    simp only [bind, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨b, hb, ch, hc, v, hv, old, hl, ha⟩
      exact ⟨Classical.byContradiction h, b, ch, v, old, hb, hc, hv, hl, ha⟩
    · rintro ⟨_, b, ch, v, old, hb, hc, hv, hl, ha⟩
      exact ⟨b, hb, ch, hc, v, hv, old, hl, ha⟩

variable [ExternalCalls]

theorem update_safe (h : evalUpdate ge e m op l a res ty = some m') :
    imm_safe ge e .RV (.Eassignop op l a res ty) m := by
  obtain ⟨ht, b, ch, v, old, hb, hc, hv, hl, _⟩ := update_iff.mp h
  rcases localBlock_inv hb with hx | ⟨id, ty', rfl, hget⟩
  · rw [hx, ht]
    obtain ⟨hm, hvol⟩ := plainChunk_inv hc
    refine safe_under hv (evalPure_safe hv)
      (.ctx_assignop_right _ _ op _ res ty (.ctx_top _)) ?_
    exact .imm_safe_rred _ _ _ _ _ _ _
      (.red_assignop _ _ _ _ _ _ _ _ _ _ _
        (.deref_loc_value _ _ hm hvol hl)) (.ctx_top _)
  · exact .imm_safe_lred _ _ _ _ _ _ (.red_var_local _ _ _ _ hget)
      (.ctx_assignop_left _ _ _ _ _ _ (.ctx_top _))

theorem nonvalue_progress {x : expr} (f : function) (k : cont)
    (hval : Cexec.is_val x = none) (hsafe : imm_safe ge e .RV x m) :
    ∃ t s, estep ge (.ExprState f x k e m) t s := by
  cases hsafe with
  | imm_safe_val => contradiction
  | imm_safe_lred _ _ _ _ _ _ hr hc =>
    exact ⟨_, _, .step_lred _ _ _ _ _ _ _ _ hr hc⟩
  | imm_safe_rred _ _ _ _ _ _ _ hr hc =>
    exact ⟨_, _, .step_rred _ _ _ _ _ _ _ _ _ hr hc⟩
  | imm_safe_callred _ _ _ _ _ _ _ hr hc =>
    exact ⟨_, _, .step_call _ _ _ _ _ _ _ _ _ hr hc⟩

theorem update_red {z : expr} {m'' : Mem}
    (h : evalUpdate ge e m op l a res ty = some m')
    (next : ∀ w, Exits ge r (.ExprState f (.Eval w ty) k e m'))
    (hr : rred ge (.Eassignop op l a res ty) m t z m'') :
    t = E0 ∧ Exits ge r (.ExprState f z k e m'') := by
  obtain ⟨_, b, ch, v, old, hb, hc, hv, hl, ha⟩ := update_iff.mp h
  cases hr with
  | red_assignop =>
    rename_i b' ofs bf v' ty' old' htype hd
    simp [evalPure] at hv
    subst v'
    cases bf <;> simp [localBlock] at hb
    obtain ⟨rfl, rfl⟩ := hb
    obtain ⟨rfl, rfl⟩ := plain_load_inv hc hl hd
    obtain ⟨w, hw⟩ := evalAssign_inv ha
    exact ⟨rfl, hw.exits (next w)⟩

theorem update_estep (h : evalUpdate ge e m op l a res ty = some m')
    (next : ∀ w, Exits ge r (.ExprState f (.Eval w ty) k e m'))
    (hs : estep ge (.ExprState f (.Eassignop op l a res ty) k e m) t s) :
    t = E0 ∧ (Exits ge r s ∨
      ∃ l' a', s = .ExprState f (.Eassignop op l' a' res ty) k e m ∧
        evalUpdate ge e m op l' a' res ty = some m' ∧ work l' + work a' < work l + work a) := by
  have right {t' s'} (hs' : estep ge (.ExprState f a k e m) t' s') :
      t' = E0 ∧ ∃ a', s' = .ExprState f a' k e m ∧
        evalUpdate ge e m op l a' res ty = some m' ∧ work l + work a' < work l + work a := by
    obtain ⟨ht, b, ch, v, old, hb, hc, hv, hl, ha⟩ := update_iff.mp h
    obtain ⟨ht', a', heq, hv', hty, hlt⟩ := evalPure_estep hv hs'
    rw [← hty] at ha
    exact ⟨ht', a', heq, update_iff.mpr ⟨ht, b, ch, v, old, hb, hc, hv', hl, ha⟩,
      Nat.add_lt_add_left hlt _⟩
  generalize ha : expr.Eassignop op l a res ty = y at hs
  cases hs with
  | step_lred C _ x _ _ _ z m'' hr hc =>
    cases hc <;> cases ha
    case ctx_assignop_left.refl =>
      rename_i hc
      obtain ⟨ht, b, ch, v, old, hb, rest⟩ := update_iff.mp h
      cases hc <;> try contradiction
      obtain ⟨rfl, hb', ht', hw⟩ := localBlock_lred hb hr
      exact ⟨rfl, .inr ⟨z, _, rfl, update_iff.mpr ⟨ht'.trans ht, b, ch, v, old, hb', rest⟩,
        Nat.add_lt_add_right hw _⟩⟩
    case ctx_assignop_right.refl =>
      rename_i hc
      obtain ⟨_, _, heq, rest⟩ := right (.step_lred _ _ _ _ _ _ _ _ hr hc)
      cases heq
      exact ⟨rfl, .inr ⟨_, _, rfl, rest⟩⟩
  | step_rred C _ x _ _ _ _ z m'' hr hc =>
    cases hc <;> cases ha
    case ctx_top.refl =>
      obtain ⟨rfl, done⟩ := update_red h next hr
      exact ⟨rfl, .inl done⟩
    case ctx_assignop_left.refl =>
      rename_i hc
      obtain ⟨_, _, _, _, _, hb, _⟩ := update_iff.mp h
      cases hc <;> contradiction
    case ctx_assignop_right.refl =>
      rename_i hc
      obtain ⟨ht, _, heq, rest⟩ := right (.step_rred _ _ _ _ _ _ _ _ _ hr hc)
      cases heq
      exact ⟨ht, .inr ⟨_, _, rfl, rest⟩⟩
  | step_call C _ x _ _ _ _ _ _ hr hc =>
    cases hc <;> cases ha
    case ctx_top.refl => cases hr
    case ctx_assignop_left.refl =>
      rename_i hc
      obtain ⟨_, _, _, _, _, hb, _⟩ := update_iff.mp h
      cases hc <;> contradiction
    case ctx_assignop_right.refl =>
      rename_i hc
      obtain ⟨_, _, heq, _⟩ := right (.step_call _ _ _ _ _ _ _ _ _ hr hc)
      contradiction
  | step_stuck C _ x _ _ _ K hc hn =>
    cases hc <;> cases ha
    case ctx_top.refl => exact False.elim (hn (update_safe h))
    case ctx_assignop_left.refl =>
      rename_i hc
      obtain ⟨_, b, _, _, _, hb, _⟩ := update_iff.mp h
      cases hc <;> try contradiction
      exfalso
      apply hn
      rcases localBlock_inv hb with hx | ⟨id, ty, rfl, hget⟩
      · dsimp only at hx; rw [hx]; constructor
      · exact .imm_safe_lred _ _ _ _ _ _ (.red_var_local _ _ _ _ hget) (.ctx_top _)
    case ctx_assignop_right.refl =>
      rename_i hc
      obtain ⟨_, _, heq, _⟩ := right (.step_stuck _ _ _ _ _ _ _ hc hn)
      contradiction

theorem update_exits {l a : expr} (h : evalUpdate ge e m op l a res ty = some m')
    (next : ∀ w, Exits ge r (.ExprState f (.Eval w ty) k e m')) :
    Exits ge r (.ExprState f (.Eassignop op l a res ty) k e m) := by
  obtain ⟨t, z, hz⟩ := nonvalue_progress f k rfl (update_safe h)
  obtain ⟨rfl, _⟩ := update_estep h next hz
  have inv : ∀ t z, step ge (.ExprState f (.Eassignop op l a res ty) k e m) t z →
      estep ge (.ExprState f (.Eassignop op l a res ty) k e m) t z := by
    rintro _ _ (hs | hs)
    · exact hs
    · cases hs
  refine .next (by intro x hx; cases hx) ⟨_, .inl hz⟩
    (fun t z hs => (update_estep h next (inv t z hs)).1) ?_
  intro t z hs
  rcases (update_estep h next (inv t z hs)).2 with done | ⟨l', a', rfl, h', hlt⟩
  · exact done
  · exact update_exits h' next
termination_by work l + work a

end LCC.Cfrontend.C2CProof
