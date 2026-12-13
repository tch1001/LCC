/-
  LCC — Lean C Compiler
  CompCert x86/{Machregs,Conventions1}.v and backend/{Locations,Conventions}.v.
  Reuse the shared location data and placement algorithms. IA32 alignment,
  result type, physical registers and pointer projection are target specific.
-/
import LCC.X86_32.Archi
import LCC.Backend.Conventions

namespace LCC.X86_32

def typealign : Typ → Int
  | .Tlong => Archi.align_int64 / 4
  | .Tfloat => Archi.align_float64 / 4
  | .Tany64 => max Archi.align_int64 Archi.align_float64 / 4
  | _ => 1

theorem typealign_one (t : Typ) : typealign t = 1 := by cases t <;> decide

def allocatable : alloc_regs :=
  { preferred_int_regs := [.AX, .CX, .DX]
    remaining_int_regs := [.BX, .SI, .DI, .BP]
    preferred_float_regs := [.X0, .X1, .X2, .X3, .X4, .X5, .X6, .X7]
    remaining_float_regs := [] }

def available : Mreg → Bool
  | .AX | .CX | .DX | .BX | .SI | .DI | .BP
  | .X0 | .X1 | .X2 | .X3 | .X4 | .X5 | .X6 | .X7 | .FP0 => true
  | _ => false

def mreg_type : Mreg → Typ
  | .AX | .CX | .DX | .BX | .SI | .DI | .BP => .Tany32
  | _ => .Tany64

def is_callee_save : Mreg → Bool
  | .BX | .BP | .SI | .DI | .R12 | .R13 | .R14 | .R15 => true
  | _ => false

theorem register_partition (r : Mreg) :
    ((r ∈ allocatable.preferred_int_regs ++ allocatable.preferred_float_regs) ↔
      available r = true ∧ is_callee_save r = false ∧ r ≠ .FP0) ∧
    ((r ∈ allocatable.remaining_int_regs ++ allocatable.remaining_float_regs) ↔
      available r = true ∧ is_callee_save r = true) := by
  cases r <;> decide

/-- Feed the already projected result to the shared 32-bit algorithm.
    Calling it directly on Xptr would split a pointer into EDX:EAX. -/
def loc_result (s : Signature) : Rpair Mreg :=
  loc_result_32 {s with sig_res := inj_type (proj_sig_res s)}

theorem loc_result_spec (s : Signature) :
    subtype (proj_sig_res s) (typ_rpair mreg_type (loc_result s)) = true ∧
    forall_rpair (fun r => available r = true ∧ is_callee_save r = false) (loc_result s) ∧
    match loc_result s with
    | .One _ => proj_sig_res s ≠ .Tlong
    | .Twolong hi lo => hi = .DX ∧ lo = .AX ∧ proj_sig_res s = .Tlong := by
  unfold loc_result loc_result_32 LCC.proj_sig_res
  simp only [LCC.proj_inj_type]
  cases proj_sig_res s <;> simp [subtype, typ_rpair, mreg_type, forall_rpair, available, is_callee_save]

def loc_arguments (s : Signature) : List (Rpair Loc) :=
  loc_arguments_32 (proj_sig_args s) 0

def loc_parameters (s : Signature) : List (Rpair Loc) :=
  (loc_arguments s).map (map_rpair parameter_of_argument)

def size_arguments (s : Signature) : Int :=
  (loc_arguments s).foldl max_outgoing_2 0

theorem arguments_acceptable (s : Signature) (l : Loc)
    (h : l ∈ regs_of_rpairs (loc_arguments s)) :
    ∃ n t, l = .S .Outgoing n t ∧ 0 ≤ n ∧ typealign t ∣ n := by
  obtain ⟨p, hp, hl⟩ := in_regs_of_rpairs_inv h
  have hc := loc_arguments_32_charact (proj_sig_args s) 0 p hp
  have hc' : loc_argument_32_charact 0 l := by
    cases p with
    | One x =>
      simp [regs_of_rpair] at hl
      subst l; exact hc
    | Twolong x y =>
      simp [regs_of_rpair] at hl
      rcases hl with rfl | rfl
      · exact hc.1
      · exact hc.2
  cases l with
  | R _ => cases hc'
  | S sl n t =>
    cases sl with
    | Outgoing => exact ⟨n, t, rfl, hc', by simp [typealign_one]⟩
    | _ => cases hc'

def words : List Typ → Int
  | [] => 0
  | t :: ts => slot_typesize t + words ts

private theorem size_aux (ts : List Typ) (ofs : Int) :
    (loc_arguments_32 ts ofs).foldl max_outgoing_2 ofs = ofs + words ts := by
  induction ts generalizing ofs with
  | nil => simp [loc_arguments_32, words]
  | cons t ts ih =>
    simp only [loc_arguments_32, List.foldl_cons, words]
    rw [← Int.add_assoc, ← ih]
    congr 1
    cases t <;> simp [max_outgoing_2, max_outgoing_1, slot_typesize] <;> omega

/-- The shared stack-size calculation is exact, including unaligned
    double arguments and split 64-bit integers. -/
theorem size_exact (s : Signature) : size_arguments s = words (proj_sig_args s) := by
  simpa [size_arguments, loc_arguments] using size_aux (proj_sig_args s) 0

theorem arguments_typed (ts : List Typ) (ofs : Int) :
    (loc_arguments_32 ts ofs).map (typ_rpair Loc.type) = ts := by
  induction ts generalizing ofs with
  | nil => rfl
  | cons t ts ih =>
    simp only [loc_arguments_32, List.map_cons, ih]
    cases t <;> rfl

private theorem before_tail {ts : List Typ} {base off : Int} {t : Typ}
    (h : off + slot_typesize t ≤ base) (l : Loc)
    (hl : l ∈ regs_of_rpairs (loc_arguments_32 ts base)) :
    Loc.diff (.S .Outgoing off t) l := by
  obtain ⟨p, hp, hm⟩ := in_regs_of_rpairs_inv hl
  have hc := loc_arguments_32_charact ts base p hp
  have ht : loc_argument_32_charact base l := by
    cases p with
    | One x =>
      simp [regs_of_rpair] at hm
      subst l; exact hc
    | Twolong x y =>
      simp [regs_of_rpair] at hm
      rcases hm with rfl | rfl
      · exact hc.1
      · exact hc.2
  cases l with
  | R _ => cases ht
  | S sl n t' =>
    cases sl with
    | Outgoing => exact Or.inr (Or.inl (Int.le_trans h ht))
    | _ => cases ht

/-- Every occupied interval is disjoint from every other interval.
    For Tlong this also separates the two individual halves. -/
theorem arguments_disjoint (ts : List Typ) (ofs : Int) :
    (regs_of_rpairs (loc_arguments_32 ts ofs)).Pairwise Loc.diff := by
  induction ts generalizing ofs with
  | nil => exact List.Pairwise.nil
  | cons t ts ih =>
    cases t <;> simp only [loc_arguments_32, regs_of_rpairs, regs_of_rpair,
      List.cons_append, List.nil_append, List.pairwise_cons, ih, and_true]
    all_goals
      first
      | apply before_tail; exact Int.le_refl _
      | rw [List.forall_mem_cons]
        exact ⟨⟨Or.inr (Or.inr (Int.le_refl _)),
          before_tail (by simp [slot_typesize]; omega)⟩,
          before_tail (by simp [slot_typesize])⟩

end LCC.X86_32
