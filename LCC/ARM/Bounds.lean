/- Linear resource bounds from CompCert backend/Bounds.v. Enumerate
   allocatable registers in indexed order to collect the callee-save set. -/
import LCC.ARM.Linear

namespace LCC.ARM.Bounds
open Linear

def recorded : Instruction → List Mreg
  | .Lgetstack _ _ _ r | .Lsetstack r _ _ _ | .Lop _ _ r | .Lload _ _ _ r => [r]
  | .Lbuiltin ef _ res => params_of_builtin_res res ++ destroyed_by_builtin ef
  | _ => []

def slots : Instruction → List Loc
  | .Lgetstack sl ofs ty _ | .Lsetstack _ sl ofs ty => [.S sl ofs ty]
  | .Lbuiltin _ args _ => params_of_builtin_args args
  | _ => []

def slotEnd (sl : Slot) : Loc → Int
  | .S s ofs ty => if s = sl then ofs + slot_typesize ty else 0
  | _ => 0

def maximum (xs : List Int) : Int := xs.foldr max 0

theorem maximum_pos (xs : List Int) : 0 ≤ maximum xs := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons a xs ih => exact Int.le_trans ih (Int.le_max_right a _)

theorem le_maximum {x : Int} {xs : List Int} (h : x ∈ xs) : x ≤ maximum xs := by
  induction xs with
  | nil => cases h
  | cons a xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact Int.le_max_left _ _
    · exact Int.le_trans (ih h) (Int.le_max_right _ _)

def outgoing (cfg : Config) : Instruction → Int
  | .Lcall sig _ => size_arguments cfg sig
  | _ => 0

def saved (f : Linear.Function) :=
  let regs := f.fn_code.flatMap recorded
  all_mregs.filter (fun r => is_callee_save r && decide (r ∈ regs))

def stackBound (f : Linear.Function) (sl : Slot) :=
  maximum ((f.fn_code.flatMap slots).map (slotEnd sl))

def function_bounds (cfg : Config) (f : Linear.Function) : Bounds where
  used_callee_save := saved f
  bound_local := stackBound f .Local
  bound_outgoing := max (maximum (f.fn_code.map (outgoing cfg))) (stackBound f .Outgoing)
  bound_stack_data := max f.fn_stacksize 0
  bound_local_pos := maximum_pos _
  bound_outgoing_pos := Int.le_trans (maximum_pos _) (Int.le_max_right _ _)
  bound_stack_data_pos := Int.le_max_right _ _
  used_callee_save_norepet := by
    dsimp [saved]
    exact (by decide : all_mregs.Nodup).filter _
  used_callee_save_prop := fun _ h => (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp h).2).1

def slot_within_bounds (b : Bounds) (sl : Slot) (ofs : Int) (ty : Typ) : Prop :=
  match sl with
  | .Local => ofs + slot_typesize ty ≤ b.bound_local
  | .Outgoing => ofs + slot_typesize ty ≤ b.bound_outgoing
  | .Incoming => True

def instr_within_bounds (cfg : Config) (b : Bounds) (i : Instruction) : Prop :=
  (∀ r ∈ recorded i, is_callee_save r = true → r ∈ b.used_callee_save) ∧
  (∀ sl ofs ty, Loc.S sl ofs ty ∈ slots i → slot_within_bounds b sl ofs ty) ∧
  outgoing cfg i ≤ b.bound_outgoing

theorem function_is_within_bounds (cfg : Config) (f : Linear.Function) :
    ∀ i ∈ f.fn_code, instr_within_bounds cfg (function_bounds cfg f) i := by
  intro i hi
  refine ⟨?_,?_,?_⟩
  · intro r hr hs
    apply List.mem_filter.mpr
    exact ⟨all_mregs_complete r,Bool.and_eq_true _ _ |>.mpr
      ⟨hs,decide_eq_true (List.mem_flatMap.mpr ⟨i,hi,hr⟩)⟩⟩
  · intro sl ofs ty h
    have bound : ofs + slot_typesize ty ≤ stackBound f sl := by
      apply le_maximum
      exact List.mem_map.mpr ⟨_,List.mem_flatMap.mpr ⟨i,hi,h⟩,by simp [slotEnd]⟩
    cases sl with
    | Incoming => trivial
    | Local => exact bound
    | Outgoing => exact Int.le_trans bound (Int.le_max_right _ _)
  · exact Int.le_trans (le_maximum (List.mem_map.mpr ⟨i,hi,rfl⟩)) (Int.le_max_left _ _)

theorem call_area (cfg : Config) (f : Linear.Function) (sg : Signature) (callee : Sum Mreg Ident)
    (h : .Lcall sg callee ∈ f.fn_code) :
    size_arguments cfg sg ≤ (function_bounds cfg f).bound_outgoing :=
  (function_is_within_bounds cfg f _ h).2.2

end LCC.ARM.Bounds
