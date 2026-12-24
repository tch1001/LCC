/-- `NeedDomain.sub_sound`. The hypothesis is that of `NeedDomain.v`. -/
theorem sub_sound {v₁ w₁ v₂ w₂ : Val} {x : nval}
    (_h₁ : vagree v₁ w₁ (modarith x))
    (_h₂ : vagree v₂ w₂ (modarith x)) (hptr : Archi.ptr64 = true) :
    vagree (Val.sub v₁ v₂) (Val.sub w₁ w₂) x := by
  cases hptr

/-- `NeedDomain.subl_sound`. -/
theorem subl_sound {v₁ w₁ v₂ w₂ : Val} {x : nval}
    (h₁ : vagree v₁ w₁ (modarith x))
    (h₂ : vagree v₂ w₂ (modarith x)) (_hptr : Archi.ptr64 = false) :
    vagree (Val.subl v₁ v₂) (Val.subl w₁ w₂) x := by
  cases x with
  | Nothing => trivial
  | I _ => cases v₁ <;> cases v₂ <;> simp [Val.subl, vagree, Archi.ptr64]
  | L m =>
      cases v₁ with
      | Vlong p₁ =>
          cases w₁ with
          | Vlong q₁ =>
              cases v₂ with
              | Vlong p₂ =>
                  cases w₂ <;> simp only [modarith, vagree, Val.subl] at h₁ h₂ ⊢
                  all_goals try contradiction
                  rw [sub_repr64, sub_repr64]
                  exact eqmod_lagree (Zbits.eqmod_sub (lagree_eqmod h₁) (lagree_eqmod h₂))
              | Vundef | Vint _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
                  cases w₂ <;> simp [modarith, Val.subl, vagree, Archi.ptr64] at h₂ ⊢
          | Vundef | Vint _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
              simp [modarith, vagree] at h₁
      | Vundef | Vint _ | Vfloat _ | Vsingle _ | Vptr _ _ =>
          cases v₂ <;> simp [modarith, Val.subl, vagree, Archi.ptr64] at h₁ ⊢
  | All =>
      exact binary_lessdef (f := Val.subl) (by intro v; cases v <;> rfl)
        (by intro v; cases v <;> rfl) h₁ h₂

