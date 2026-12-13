/-
  Postfix updates retain the old value in the second branch of a comma.
  Before reaching it all reductions are those of the residual write.
-/
import LCC.Cfrontend.C2CUpdate

namespace LCC.Cfrontend.C2CProof
open Csem Ctypes Csyntax Cop

variable {ge : genv} {e : env} {m m' : Mem} {l a : expr} {ty : Ctypes.type}
  {w v : Val} {t : Trace} {f : function} {k : cont} {s : state} {r : Int32}
  [ExternalCalls]

theorem Writes.comma_safe (h : Writes ge e m l a ty w m') (y : expr) :
    imm_safe ge e .RV (.Ecomma (.Eassign l a ty) y ty) m := by
  have hs := h.ready
  generalize ha : expr.Eassign l a ty = x at hs ⊢
  cases hs with
  | imm_safe_val => contradiction
  | imm_safe_lred _ D _ _ _ _ hr hd =>
    exact .imm_safe_lred _ _ _ _ _ _ hr (.ctx_comma _ _ _ _ hd)
  | imm_safe_rred _ D _ _ _ _ _ hr hd =>
    exact .imm_safe_rred _ _ _ _ _ _ _ hr (.ctx_comma _ _ _ _ hd)
  | imm_safe_callred _ D _ _ _ _ _ hr hd =>
    exact .imm_safe_callred _ _ _ _ _ _ _ hr (.ctx_comma _ _ _ _ hd)

theorem Writes.comma_inv {y : expr} (h : Writes ge e m l a ty w m')
    (hs : estep ge (.ExprState f (.Ecomma (.Eassign l a ty) y ty) k e m) t s) :
    t = E0 ∧ (s = .ExprState f (.Ecomma (.Eval w ty) y ty) k e m' ∨
      ∃ l' a', s = .ExprState f (.Ecomma (.Eassign l' a' ty) y ty) k e m ∧
        Writes ge e m l' a' ty w m' ∧ work l' + work a' < work l + work a) := by
  have lift := fun {u t z} (hw : expr.Eassign l a ty = u)
    (hz : estep ge (.ExprState f u k e m) t z) => h.estep_inv (show
      estep ge (.ExprState f (.Eassign l a ty) k e m) t z by rw [hw]; exact hz)
  generalize hw : expr.Eassign l a ty = u at hs
  generalize ha : expr.Ecomma u y ty = z at hs
  cases hs with
  | step_lred C _ x _ _ _ z m'' hr hc =>
    cases hc <;> cases ha
    case ctx_comma.refl =>
      rename_i hc
      obtain ⟨_, heq⟩ := lift hw (.step_lred _ f _ k _ _ _ _ hr hc)
      rcases heq with heq | ⟨l', a', heq, rest⟩
      · injection heq with _ h₁ _ _ h₂
        dsimp only
        rw [h₁, h₂]
        exact ⟨rfl, .inl rfl⟩
      · injection heq with _ h₁ _ _ h₂
        dsimp only
        rw [h₁, h₂]
        exact ⟨rfl, .inr ⟨_, _, rfl, rest⟩⟩
  | step_rred C _ x _ _ _ _ z m'' hr hc =>
    cases hc <;> cases ha
    case ctx_top.refl => cases hw; cases hr
    case ctx_comma.refl =>
      rename_i hc
      obtain ⟨ht, heq⟩ := lift hw (.step_rred _ f _ k _ _ _ _ _ hr hc)
      rcases heq with heq | ⟨l', a', heq, rest⟩
      · injection heq with _ h₁ _ _ h₂
        dsimp only
        rw [h₁, h₂]
        exact ⟨ht, .inl rfl⟩
      · injection heq with _ h₁ _ _ h₂
        dsimp only
        rw [h₁, h₂]
        exact ⟨ht, .inr ⟨_, _, rfl, rest⟩⟩
  | step_call C _ x _ _ _ _ _ _ hr hc =>
    cases hc <;> cases ha
    case ctx_top.refl => cases hw; cases hr
    case ctx_comma.refl =>
      rename_i hc
      obtain ⟨_, heq⟩ := lift hw (.step_call _ f _ k _ _ _ _ _ hr hc)
      rcases heq with heq | ⟨_, _, heq, _⟩ <;> contradiction
  | step_stuck C _ x _ _ _ K hc hn =>
    cases hc <;> cases ha
    case ctx_top.refl => cases hw; exact False.elim (hn (h.comma_safe _))
    case ctx_comma.refl =>
      rename_i hc
      obtain ⟨_, heq⟩ := lift hw (.step_stuck _ f _ k _ _ _ hc hn)
      rcases heq with heq | ⟨_, _, heq, _⟩ <;> contradiction

theorem Writes.comma_exits {l a y : expr} (h : Writes ge e m l a ty w m')
    (next : Exits ge r (.ExprState f (.Ecomma (.Eval w ty) y ty) k e m')) :
    Exits ge r (.ExprState f (.Ecomma (.Eassign l a ty) y ty) k e m) := by
  obtain ⟨t, z, hz⟩ := nonvalue_progress f k rfl (h.comma_safe y)
  obtain ⟨rfl, _⟩ := h.comma_inv hz
  have inv : ∀ t z, step ge (.ExprState f (.Ecomma (.Eassign l a ty) y ty) k e m) t z →
      estep ge (.ExprState f (.Ecomma (.Eassign l a ty) y ty) k e m) t z := by
    rintro _ _ (hs | hs)
    · exact hs
    · cases hs
  refine .next (by intro x hx; cases hx) ⟨_, .inl hz⟩
    (fun t z hs => (h.comma_inv (inv t z hs)).1) ?_
  intro t z hs
  rcases (h.comma_inv (inv t z hs)).2 with rfl | ⟨l', a', rfl, h', hlt⟩
  · exact next
  · exact Writes.comma_exits h' next
termination_by work l + work a

variable {id : incr_or_decr}

/-- Postfix updates and compound assignment perform the same memory
    operation. The return value differs, but is discarded by Sdo. -/
def evalPost (ge : genv) (e : env) (m : Mem) (id : incr_or_decr)
    (l : expr) (ty : Ctypes.type) : Option Mem :=
  evalUpdate ge e m (match id with | .Incr => .Oadd | .Decr => .Osub)
    l (.Eval (.Vint I32.one) type_int32s) (incrdecr_type ty) ty

theorem post_safe (h : evalPost ge e m id l ty = some m') :
    imm_safe ge e .RV (.Epostincr id l ty) m := by
  unfold evalPost at h
  obtain ⟨ht, b, ch, v, old, hb, hc, _, hl, _⟩ := update_iff.mp h
  rcases localBlock_inv hb with hx | ⟨x, ty', rfl, hget⟩
  · rw [hx, ht]
    obtain ⟨hm, hvol⟩ := plainChunk_inv hc
    exact .imm_safe_rred _ _ _ _ _ _ _
      (.red_postincr _ _ _ _ _ _ _ _ _
        (.deref_loc_value _ _ hm hvol hl) rfl) (.ctx_top _)
  · exact .imm_safe_lred _ _ _ _ _ _ (.red_var_local _ _ _ _ hget)
      (.ctx_postincr _ _ _ _ (.ctx_top _))

theorem post_red {z : expr} {m'' : Mem}
    (h : evalPost ge e m id l ty = some m')
    (next : ∀ w, Exits ge r (.ExprState f (.Eval w ty) k e m'))
    (hr : rred ge (.Epostincr id l ty) m t z m'') :
    t = E0 ∧ Exits ge r (.ExprState f z k e m'') := by
  unfold evalPost at h
  obtain ⟨_, b, ch, v, old, hb, hc, hv, hl, ha⟩ := update_iff.mp h
  simp [evalPure] at hv
  subst v
  cases hr with
  | red_postincr =>
    rename_i b' ofs bf old' op hop ht hd
    subst op
    cases bf <;> simp [localBlock] at hb
    obtain ⟨rfl, rfl⟩ := hb
    obtain ⟨rfl, rfl⟩ := plain_load_inv hc hl hd
    obtain ⟨w, hw⟩ := evalAssign_inv ha
    refine ⟨rfl, hw.comma_exits ?_⟩
    exact evalPure_exits (by simp [evalPure, typeof]) (next old')

theorem post_estep (h : evalPost ge e m id l ty = some m')
    (next : ∀ w, Exits ge r (.ExprState f (.Eval w ty) k e m'))
    (hs : estep ge (.ExprState f (.Epostincr id l ty) k e m) t s) :
    t = E0 ∧ (Exits ge r s ∨
      ∃ l', s = .ExprState f (.Epostincr id l' ty) k e m ∧
        evalPost ge e m id l' ty = some m' ∧ work l' < work l) := by
  have h' := h
  unfold evalPost at h'
  obtain ⟨ht, b, ch, v, old, hb, rest⟩ := update_iff.mp h'
  generalize ha : expr.Epostincr id l ty = y at hs
  cases hs with
  | step_lred C _ x _ _ _ z m'' hr hc =>
    cases hc <;> cases ha
    case ctx_postincr.refl =>
      rename_i hc
      cases hc <;> try contradiction
      obtain ⟨rfl, hb', ht', hw⟩ := localBlock_lred hb hr
      refine ⟨rfl, .inr ⟨z, rfl, ?_, hw⟩⟩
      unfold evalPost
      exact update_iff.mpr ⟨ht'.trans ht, b, ch, v, old, hb', rest⟩
  | step_rred C _ x _ _ _ _ z m'' hr hc =>
    cases hc <;> cases ha
    case ctx_top.refl =>
      obtain ⟨rfl, done⟩ := post_red h next hr
      exact ⟨rfl, .inl done⟩
    case ctx_postincr.refl =>
      rename_i hc
      cases hc <;> contradiction
  | step_call C _ x _ _ _ _ _ _ hr hc =>
    cases hc <;> cases ha
    case ctx_top.refl => cases hr
    case ctx_postincr.refl =>
      rename_i hc
      cases hc <;> contradiction
  | step_stuck C _ x _ _ _ K hc hn =>
    cases hc <;> cases ha
    case ctx_top.refl => exact False.elim (hn (post_safe h))
    case ctx_postincr.refl =>
      rename_i hc
      cases hc <;> try contradiction
      exfalso
      apply hn
      rcases localBlock_inv hb with hx | ⟨x, ty', rfl, hget⟩
      · dsimp only at hx; rw [hx]; constructor
      · exact .imm_safe_lred _ _ _ _ _ _ (.red_var_local _ _ _ _ hget) (.ctx_top _)

theorem post_exits {l : expr} (h : evalPost ge e m id l ty = some m')
    (next : ∀ w, Exits ge r (.ExprState f (.Eval w ty) k e m')) :
    Exits ge r (.ExprState f (.Epostincr id l ty) k e m) := by
  obtain ⟨t, z, hz⟩ := nonvalue_progress f k rfl (post_safe h)
  obtain ⟨rfl, _⟩ := post_estep h next hz
  have inv : ∀ t z, step ge (.ExprState f (.Epostincr id l ty) k e m) t z →
      estep ge (.ExprState f (.Epostincr id l ty) k e m) t z := by
    rintro _ _ (hs | hs)
    · exact hs
    · cases hs
  refine .next (by intro x hx; cases hx) ⟨_, .inl hz⟩
    (fun t z hs => (post_estep h next (inv t z hs)).1) ?_
  intro t z hs
  rcases (post_estep h next (inv t z hs)).2 with done | ⟨l', rfl, h', hlt⟩
  · exact done
  · exact post_exits h' next
termination_by work l

end LCC.Cfrontend.C2CProof
