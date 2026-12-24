/- The relations between values of the passes above LTL and those of the
   backend are the same relations. -/
import LCC.ARM.Injection
import LCC.ARM.Simulation
import LCC.ARM.Upper.Values

namespace LCC.ARM.Upper.OpInject

variable {f : Val.Meminj} {v v' : Val} {vl vl' : List Val}

theorem down (h : Val.inject f v v') : ARM.Val.inject f v v' := by
  cases h <;> constructor <;> assumption

theorem up (h : ARM.Val.inject f v v') : Val.inject f v v' := by
  cases h
  case ptr => exact .inject_ptr _ _ _ _ _ ‹_› ‹_›
  all_goals constructor

theorem downs (h : Val.inject_list f vl vl') : ARM.Val.inject_list f vl vl' := by
  induction h with
  | inject_list_nil => exact .nil
  | inject_list_cons h _ ih => exact .cons (down h) ih

theorem ups (h : ARM.Val.inject_list f vl vl') : Val.inject_list f vl vl' := by
  induction h with
  | nil => exact .inject_list_nil
  | cons h _ ih => exact .inject_list_cons (up h) ih

theorem less_down (h : Val.lessdef v v') : Asmgen.Lessdef v v' := by
  cases h
  · exact .inr rfl
  · exact .inl rfl

theorem less_up (h : Asmgen.Lessdef v v') : Val.lessdef v v' := by
  rcases h with rfl|rfl
  · exact .lessdef_undef _
  · exact .lessdef_refl _

theorem less_ups (h : ListForall2 Asmgen.Lessdef vl vl') : Val.lessdef_list vl vl' := by
  induction h with
  | nil => exact .lessdef_list_nil
  | cons h _ ih => exact .lessdef_list_cons (less_up h) ih

end LCC.ARM.Upper.OpInject
