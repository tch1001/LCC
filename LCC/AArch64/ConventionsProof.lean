/-
  Argument allocation correctness for both variants of aarch64/Conventions1.v.
  In addition to acceptability, prove type compatibility and pairwise separation
  for arbitrary mixed signatures including the Apple variadic tail.
-/
import LCC.AArch64.Conventions1

namespace LCC.AArch64
open Archi

private def Cursor.regs (s : Cursor) := s.ir ++ s.fr

private structure Valid (s : Cursor) : Prop where
  nn : 0 ≤ s.ofs
  distinct : s.regs.Nodup
  caller : ∀ r ∈ s.regs, is_callee_save r = false

private def Available (s : Cursor) : Loc → Prop
  | .R r => r ∈ s.regs
  | .S .Outgoing ofs _ => s.ofs ≤ ofs
  | _ => False

private structure StepOK (s : Cursor) (ty : Typ) (step : Loc × Cursor) : Prop where
  valid : Valid step.2
  fresh : Available s step.1
  ok : loc_argument_acceptable step.1
  typed : subtype ty step.1.type = true
  disjoint : ∀ l, Available step.2 l → Available s l ∧ step.1.diff l

private theorem reg_step {s t : Cursor} (v : Valid s) (ty : Typ) (r : Mreg)
    (eq : t.ofs = s.ofs) (p : s.regs.Perm (r :: t.regs)) :
    StepOK s ty (.R r, t) := by
  have h := List.nodup_cons.mp (p.nodup_iff.mp v.distinct)
  have hr : r ∈ s.regs := p.mem_iff.mpr (by simp)
  have inc : ∀ x ∈ t.regs, x ∈ s.regs :=
    fun x hx => p.mem_iff.mpr (List.mem_cons_of_mem r hx)
  refine ⟨⟨eq.symm ▸ v.nn, h.2, fun x hx => v.caller x (inc x hx)⟩,
    hr, v.caller r hr, ?_, ?_⟩
  · cases ty <;> rfl
  · intro l hl
    cases l with
    | R x =>
        exact ⟨inc x hl, fun e => h.1 (e.symm ▸ (show x ∈ t.regs from hl))⟩
    | S sl ofs ty =>
        cases sl <;> simp [Available, eq, Loc.diff] at hl ⊢
        exact hl

private theorem stack_step {s : Cursor} (v : Valid s) (a : AbiKind) (ty arg : Typ)
    (ht : subtype ty arg = true) : StepOK s ty (stack_arg a arg s) := by
  let width := match a with
    | .AAPCS64 => (2 : Int)
    | .Apple => slot_typesize arg
  have hw : 0 < width ∧ typealign arg ∣ width ∧ slot_typesize arg ≤ width := by
    cases a <;> cases arg <;> decide
  have h := align_le s.ofs width hw.1
  have div := Int.dvd_trans hw.2.1 (align_divides s.ofs width hw.1)
  have nn := Int.le_trans v.nn h
  change StepOK s ty (.S .Outgoing (align s.ofs width) arg,
    {s with ofs := align s.ofs width + width})
  refine ⟨⟨Int.add_nonneg nn (Int.le_of_lt hw.1), v.distinct, v.caller⟩, h,
    ⟨nn, div⟩, ht, ?_⟩
  intro l hl
  cases l with
  | R r => exact ⟨hl, trivial⟩
  | S sl ofs t =>
      cases sl <;> simp only [Available] at hl ⊢
      · exact ⟨Int.le_trans h (Int.le_trans (Int.le_add_of_nonneg_right
          (Int.le_of_lt hw.1)) hl), Or.inr (Or.inl (Int.le_trans
            (Int.add_le_add_left hw.2.2 _) hl))⟩

private theorem next_ok {s : Cursor} (v : Valid s) (a : AbiKind) (ty : Typ) (n : Int) :
    StepOK s ty (next_arg a ty n s) := by
  unfold next_arg
  split
  · exact stack_step v _ _ _ (by cases ty <;> rfl)
  · split
    · split
      · apply reg_step v
        · rfl
        simp only [Cursor.regs, *]
        exact List.perm_middle
      · exact stack_step v _ _ _ (by cases ty <;> rfl)
    · split
      · apply reg_step v
        · rfl
        simp only [Cursor.regs, *, List.cons_append]
        exact List.Perm.refl _
      · exact stack_step v _ _ _ (by cases ty <;> rfl)

private structure Layout (s : Cursor) (tys : List Typ) (ls : List Loc) : Prop where
  ok : ∀ l ∈ ls, Available s l ∧ loc_argument_acceptable l
  disjoint : ls.Pairwise Loc.diff
  typed : subtype_list tys (ls.map Loc.type) = true
  count : ls.length = tys.length

private theorem layout (a : AbiKind) (tys : List Typ) (n : Int) (s : Cursor) (v : Valid s) :
    Layout s tys (loc_arguments_rec a tys n s) := by
  induction tys generalizing n s with
  | nil => exact ⟨by simp [loc_arguments_rec], .nil, rfl, rfl⟩
  | cons ty tys ih =>
      have h := next_ok v a ty n
      have rest := ih (n - 1) _ h.valid
      simp only [loc_arguments_rec]
      refine ⟨?_, List.pairwise_cons.mpr ⟨?_, rest.disjoint⟩, ?_, ?_⟩
      · intro l hl
        rcases List.mem_cons.mp hl with rfl | hl
        · exact ⟨h.fresh, h.ok⟩
        · have hl' := rest.ok l hl
          exact ⟨(h.disjoint l hl'.1).1, hl'.2⟩
      · exact fun l hl => (h.disjoint l (rest.ok l hl).1).2
      · simp only [List.map_cons, subtype_list, h.typed, rest.typed, Bool.and_self]
      · exact congrArg Nat.succ rest.count

private theorem sig_layout (a : AbiKind) (s : Signature) :
    Layout start (proj_sig_args s) (arg_locations a s) :=
  layout _ _ _ _ ⟨by decide, by decide, by decide⟩

theorem loc_arguments_acceptable (a : AbiKind) (s : Signature) (p : Rpair Loc)
    (hp : p ∈ loc_arguments a s) : forall_rpair loc_argument_acceptable p := by
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hp
  exact ((sig_layout a s).ok l hl).2

theorem regs_of_loc_arguments (a : AbiKind) (s : Signature) :
    regs_of_rpairs (loc_arguments a s) = arg_locations a s := by
  unfold loc_arguments
  induction arg_locations a s <;> simp_all [regs_of_rpairs, regs_of_rpair]

theorem loc_arguments_disjoint (a : AbiKind) (s : Signature) :
    (regs_of_rpairs (loc_arguments a s)).Pairwise Loc.diff := by
  rw [regs_of_loc_arguments]
  exact (sig_layout a s).disjoint

theorem loc_arguments_type (a : AbiKind) (s : Signature) :
    subtype_list (proj_sig_args s) ((loc_arguments a s).map (typ_rpair Loc.type)) = true := by
  rw [loc_arguments, List.map_map]
  exact (sig_layout a s).typed

theorem loc_arguments_length (a : AbiKind) (s : Signature) :
    (loc_arguments a s).length = s.sig_args.length := by
  rw [loc_arguments, List.length_map, (sig_layout a s).count, proj_sig_args, List.length_map]

end LCC.AArch64
