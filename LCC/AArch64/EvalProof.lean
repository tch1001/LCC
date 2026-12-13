/- Semantic laws for CompCert aarch64/Op.v. -/
import LCC.AArch64.Eval

namespace LCC.AArch64
universe u v
variable {F V : Type u} (ge : Genv.T F V)

private theorem double_not (x : Option Bool) : (x.map Bool.not).map Bool.not = x := by
  cases x with
  | none => rfl
  | some b => cases b <;> rfl

private theorem eq_ne (a b : Val) :
    Val.cmp_bool .Cne a b = (Val.cmp_bool .Ceq a b).map Bool.not :=
  Val.negate_cmp_bool .Ceq a b

private theorem eq_ne_long (a b : Val) :
    Val.cmpl_bool .Cne a b = (Val.cmpl_bool .Ceq a b).map Bool.not :=
  Val.negate_cmpl_bool .Ceq a b

theorem eval_negate_condition (c : Condition) (xs : List Val) (m : Mem) :
    eval_condition (negate_condition c) xs m = (eval_condition c xs m).map Bool.not := by
  rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩ <;> cases c <;>
    simp only [eval_condition, negate_condition, Val.negate_cmp_bool, Val.negate_cmpu_bool,
      Val.negate_cmpl_bool, Val.negate_cmplu_bool, eq_ne, eq_ne_long, double_not, Option.map_none]

private theorem cmpu_irrel (m n : Mem) (c : Comparison) (x y : Val) :
    Val.cmpu_bool (Mem.valid_pointer m) c x y = Val.cmpu_bool (Mem.valid_pointer n) c x y := by
  cases x <;> cases y <;> rfl

theorem cond_depends_on_memory_correct (c : Condition) (args : List Val) (m n : Mem)
    (h : cond_depends_on_memory c = false) :
    eval_condition c args m = eval_condition c args n := by
  cases c <;> first | contradiction | rfl |
    (rcases args with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩ <;> first | rfl | apply cmpu_irrel)

theorem op_depends_on_memory_correct (sp : Val) (op : Operation) (args : List Val) (m n : Mem)
    (h : op_depends_on_memory op = false) :
    eval_operation ge sp op args m = eval_operation ge sp op args n := by
  cases op <;> try rfl
  case Ocmp c => simp only [eval_operation, cond_depends_on_memory_correct c args m n h]
  case Osel c ty =>
    rcases args with _ | ⟨x, _ | ⟨y, ys⟩⟩ <;> try rfl
    simp only [eval_operation, cond_depends_on_memory_correct c ys m n h]

theorem eval_addressing_Ainstack_inv (sp : Val) (ofs : Ptrofs) (args : List Val) (v : Val)
    (h : eval_addressing ge sp (.Ainstack ofs) args = some v) :
    args = [] ∧ v = Val.offset_ptr sp ofs := by
  cases args <;> simp_all [eval_addressing]

private theorem shifted (sp : Block) (ofs : Ptrofs) (d : Int) :
    Val.offset_ptr (.Vptr sp POfs.zero) (I64.add ofs (I64.repr d)) =
    Val.offset_ptr (.Vptr sp (POfs.repr d)) ofs := by
  change Val.Vptr sp (POfs.add POfs.zero (POfs.add ofs (POfs.repr d))) =
    Val.Vptr sp (POfs.add (POfs.repr d) ofs)
  rw [POfs.add_commut POfs.zero, POfs.add_zero, POfs.add_commut ofs]

theorem eval_shift_stack_addressing (sp : Block) (a : Addressing) (xs : List Val) (d : Int) :
    eval_addressing ge (.Vptr sp POfs.zero) (shift_stack_addressing d a) xs =
    eval_addressing ge (.Vptr sp (POfs.repr d)) a xs := by
  rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩ <;> cases a <;>
    first | rfl | exact congrArg some (shifted _ _ _)

theorem eval_shift_stack_operation (sp : Block) (op : Operation) (xs : List Val) (m : Mem) (d : Int) :
    eval_operation ge (.Vptr sp POfs.zero) (shift_stack_operation d op) xs m =
    eval_operation ge (.Vptr sp (POfs.repr d)) op xs m := by
  cases op <;> try rfl
  simp only [shift_stack_operation, eval_operation, shifted]

section Symbols
variable {F' V' : Type v} (ge' : Genv.T F' V')
  (agree : ∀ s, Genv.find_symbol ge' s = Genv.find_symbol ge s)
include agree

theorem eval_addressing_preserved (sp : Val) (a : Addressing) (xs : List Val) :
    eval_addressing ge' sp a xs = eval_addressing ge sp a xs := by
  cases a <;> cases xs <;> first | rfl | simp only [eval_addressing, Genv.symbol_address, agree]

theorem eval_operation_preserved (sp : Val) (op : Operation) (xs : List Val) (m : Mem) :
    eval_operation ge' sp op xs m = eval_operation ge sp op xs m := by
  cases op <;> try rfl
  simp only [eval_operation, Genv.symbol_address, agree]

end Symbols

/-- The 64-bit offset law used for folding constant address increments. -/
theorem eval_offset_addressing (sp : Val) (a a' : Addressing) (xs : List Val) (d : Int) (v : Val)
    (ha : offset_addressing a d = some a') (hv : eval_addressing ge sp a xs = some v) :
    eval_addressing ge sp a' xs = some (Val.addl v (.Vlong (I64.repr d))) := by
  cases a <;> simp only [offset_addressing] at ha <;> try contradiction
  all_goals cases ha
  case Aindexed n =>
    rcases xs with _ | ⟨x, _ | xs⟩ <;> try contradiction
    cases hv
    exact congrArg some (Val.addl_assoc x (.Vlong n) (.Vlong (I64.repr d))).symm
  case Aglobal id ofs =>
    cases xs <;> try contradiction
    cases hv
    simpa only [eval_addressing, POfs.of_int64_eq, POfs.add] using
      congrArg some (Genv.shift_symbol_address_64 ge id ofs (I64.repr d) rfl)
  case Ainstack ofs =>
    cases xs <;> try contradiction
    cases hv
    cases sp <;> try rfl
    simp only [eval_addressing, Val.offset_ptr, Val.addl, LCC.Archi.ptr64, if_true,
      POfs.of_int64_eq, POfs.add, I64.add_assoc]

end LCC.AArch64
