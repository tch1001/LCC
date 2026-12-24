/- Linking of the passes above LTL agrees with linking in the backend, which
   takes ARM programs for common programs (LCC.ARM.Linking). -/
import LCC.ARM.Linking
import LCC.ARM.Upper.VerifiedPass

namespace LCC.ARM.Upper.Bridge

variable [Conf]
set_option linter.unusedSectionVars false

variable {F : Type}

private abbrev Common (F : Type) := LCC.Globdef F (List InitData)

private def common : Globdef F Unit → Common F
  | .Gfun f => .Gfun f
  | .Gvar v => .Gvar ⟨v.gvar_init, [], v.gvar_readonly, v.gvar_volatile⟩

private theorem viewDef_eq (d : Ident × Globdef F Unit) : Program.viewDef d = (d.1, common d.2) := by
  obtain ⟨i, g⟩ := d
  cases g <;> rfl

private theorem defmap_view (p : Program F Unit) (id : Ident) :
    PTree.get id (LCC.prog_defmap p.view) = (PTree.get id (prog_defmap p)).map common := by
  have aux : ∀ (l : List (Ident × Globdef F Unit)) (m : PTree.t (Globdef F Unit)) (n : PTree.t (Common F)),
      (∀ id, PTree.get id n = (PTree.get id m).map common) →
      PTree.get id ((l.map Program.viewDef).foldl (fun m kv => PTree.set kv.1 kv.2 m) n) =
        (PTree.get id (l.foldl (fun m kv => PTree.set kv.1 kv.2 m) m)).map common := by
    intro l
    induction l with
    | nil => exact fun _ _ h => h id
    | cons d l ih =>
      intro m n h
      refine ih _ _ fun id => ?_
      rw [viewDef_eq, PTree.gsspec, PTree.gsspec, h]
      split <;> rfl
  exact aux _ _ _ fun _ => rfl

private theorem elements_map {A B : Type} (f : A → B) {m : PTree.t A} {n : PTree.t B}
    (h : ∀ id, PTree.get id n = (PTree.get id m).map f) :
    PTree.elements n = (PTree.elements m).map fun d => (d.1, f d.2) := by
  have r := PTree.elements_canonical_order' (fun x y => y = f x) m n (by
    intro id
    rw [h]
    cases PTree.get id m <;> constructor
    rfl)
  generalize PTree.elements n = ys at r
  generalize PTree.elements m = xs at r
  induction r with
  | nil => rfl
  | @cons x y xs ys d _ ih =>
    obtain ⟨i, x⟩ := x
    obtain ⟨j, y⟩ := y
    obtain ⟨rfl, rfl⟩ : i = j ∧ y = f x := d
    rw [ih, List.map_cons]

theorem fundef_eq (f g : Fundef F) : LCC.link f g = link f g := by
  change LCC.link_fundef f g = link_fundef f g
  unfold LCC.link_fundef link_fundef
  rfl

private theorem size_eq (l : List InitData) : ARM.init_data_list_size l = init_data_list_size l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change (i :: l |>.map init_data_size).sum = _
    rw [List.map_cons, List.sum_cons]
    exact congrArg (init_data_size i + ·) ih

private theorem classify (l : List InitData) : l = [] ∨ (∃ s, l = [.Init_space s]) ∨
    (classify_init l = .definitive l ∧ ARM.classify_init l = .definitive) := by
  rcases l with _ | ⟨i, _ | ⟨j, l⟩⟩
  · exact .inl rfl
  · cases i <;> first | exact .inr (.inl ⟨_, rfl⟩) | exact .inr (.inr ⟨rfl, rfl⟩)
  · exact .inr (.inr ⟨by cases i <;> rfl, by cases i <;> rfl⟩)

private theorem init_eq (a b : List InitData) : LCC.link a b = link a b := by
  change ARM.link_varinit a b = link_varinit a b
  have e₀ : classify_init [] = .extern := rfl
  have e₁ (s) : classify_init [.Init_space s] = .common s := rfl
  have e₂ : ARM.classify_init [] = .extern := rfl
  have e₃ (s) : ARM.classify_init [.Init_space s] = .common s := rfl
  rcases classify a with rfl | ⟨s, rfl⟩ | ⟨a₁, a₂⟩ <;> rcases classify b with rfl | ⟨s', rfl⟩ | ⟨b₁, b₂⟩ <;>
    unfold ARM.link_varinit link_varinit <;>
    simp [size_eq, *]

private theorem def_eq (g h : Globdef (Fundef F) Unit) :
    LCC.link (common g) (common h) = (link g h).map common := by
  change LCC.link_def (common g) (common h) = (link_def g h).map common
  cases g with
  | Gfun f =>
    cases h with
    | Gfun f' =>
      simp only [common, LCC.link_def, link_def, fundef_eq, Option.map_map]
      rfl
    | Gvar => rfl
  | Gvar v =>
    cases h with
    | Gfun => rfl
    | Gvar v' =>
      simp only [common, LCC.link_def, link_def, Option.map_map]
      change (LCC.link_vardef _ _).map _ = (link_vardef v v').map _
      unfold LCC.link_vardef link_vardef
      rw [show link v.gvar_info v'.gvar_info = some () from rfl, init_eq]
      cases link v.gvar_init v'.gvar_init with
      | none => rfl
      | some i =>
        rw [show LCC.link ([] : List LCC.InitData) [] = some [] from rfl]
        dsimp only
        split <;> rfl

theorem link_eq {p q r : Program (Fundef F) Unit} (h : link p q = some r) : LCC.link p q = some r := by
  obtain ⟨main, compat, rfl⟩ := link_prog_inv p q r h
  rw [Program.link_view]
  refine (LCC.link_prog_succeeds p.view q.view main ?_).trans ?_
  · intro id g₁ g₂ h₁ h₂
    rw [defmap_view] at h₁ h₂
    obtain ⟨d₁, e₁, rfl⟩ := Option.map_eq_some_iff.mp h₁
    obtain ⟨d₂, e₂, rfl⟩ := Option.map_eq_some_iff.mp h₂
    obtain ⟨p₁, p₂, d, l⟩ := compat id d₁ d₂ e₁ e₂
    refine ⟨p₁, p₂, ?_⟩
    rw [def_eq, l]
    simp
  · refine congrArg some ?_
    refine congrArg (fun d => (⟨d, _, _⟩ : LCC.Program _ _)) ?_
    refine (elements_map common ?_).trans (List.map_congr_left fun d _ => (viewDef_eq d).symm)
    intro id
    rw [PTree.gcombine _ rfl, PTree.gcombine _ rfl, defmap_view, defmap_view]
    cases PTree.get id (prog_defmap p) with
    | none => cases PTree.get id (prog_defmap q) <;> rfl
    | some a =>
      cases PTree.get id (prog_defmap q) with
      | none => rfl
      | some b => exact def_eq a b

theorem link_list_eq {ps : NList (Program (Fundef F) Unit)} {p : Program (Fundef F) Unit}
    (h : link_list ps = some p) : LCC.link_list ps = some p := by
  induction ps generalizing p with
  | nbase => exact h
  | ncons a l ih =>
    obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [LCC.link_list, ih hq, Option.bind_some, link_eq h]

end LCC.ARM.Upper.Bridge
