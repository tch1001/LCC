/- Successful comparisons and address calculations commute with
   injection, including pointer tests in the two different memories. -/
import LCC.AArch64.EvalInjectScalar

namespace LCC.AArch64
open EvalInject
universe u v

/-- The pointer-validity premises of the EVAL_COMPAT section of Op.v.
    Both a memory injection and a memory extension supply them. -/
structure EvalInject.PointerCompat (j : Meminj) (m m' : Mem) : Prop where
  valid : ∀ b₁ ofs b₂ delta, j b₁ = some (b₂, delta) →
    Mem.valid_pointer m b₁ (POfs.unsigned ofs) = true →
    Mem.valid_pointer m' b₂ (POfs.unsigned (POfs.add ofs (POfs.repr delta))) = true
  weak : ∀ b₁ ofs b₂ delta, j b₁ = some (b₂, delta) →
    Mem.weak_valid_pointer m b₁ (POfs.unsigned ofs) = true →
    Mem.weak_valid_pointer m' b₂ (POfs.unsigned (POfs.add ofs (POfs.repr delta))) = true
  no_overflow : ∀ b₁ ofs b₂ delta, j b₁ = some (b₂, delta) →
    Mem.weak_valid_pointer m b₁ (POfs.unsigned ofs) = true →
    0 ≤ POfs.unsigned ofs + POfs.unsigned (POfs.repr delta) ∧
      POfs.unsigned ofs + POfs.unsigned (POfs.repr delta) ≤ POfs.max_unsigned
  different : ∀ b₁ ofs₁ b₂ ofs₂ b₁' delta₁ b₂' delta₂,
    b₁ ≠ b₂ → Mem.valid_pointer m b₁ (POfs.unsigned ofs₁) = true →
    Mem.valid_pointer m b₂ (POfs.unsigned ofs₂) = true →
    j b₁ = some (b₁', delta₁) → j b₂ = some (b₂', delta₂) →
    b₁' ≠ b₂' ∨ POfs.unsigned (POfs.add ofs₁ (POfs.repr delta₁)) ≠
      POfs.unsigned (POfs.add ofs₂ (POfs.repr delta₂))

theorem EvalInject.PointerCompat.inject {j : Meminj} {m m' : Mem} (hmem : Mem.inject j m m') :
    PointerCompat j m m' where
  valid b₁ ofs b₂ delta hf hp := Mem.valid_pointer_inject_val hmem hp
    (.inject_ptr b₁ ofs b₂ (POfs.add ofs (POfs.repr delta)) delta hf rfl)
  weak b₁ ofs b₂ delta hf hp := Mem.weak_valid_pointer_inject_val hmem hp
    (.inject_ptr b₁ ofs b₂ (POfs.add ofs (POfs.repr delta)) delta hf rfl)
  no_overflow _ _ _ _ hf hp := Mem.weak_valid_pointer_inject_no_overflow hmem hp hf
  different _ _ _ _ _ _ _ _ hne hp₁ hp₂ hf₁ hf₂ :=
    Mem.different_pointers_inject hmem hne hp₁ hp₂ hf₁ hf₂

theorem EvalInject.PointerCompat.extends {m m' : Mem} (hmem : Mem.extends m m') :
    PointerCompat inject_id m m' where
  valid b₁ ofs b₂ delta hf hp := by
    cases hf
    rw [show POfs.repr (0 : Int) = POfs.zero from rfl, POfs.add_zero]
    exact Mem.valid_pointer_extends hmem hp
  weak b₁ ofs b₂ delta hf hp := by
    cases hf
    rw [show POfs.repr (0 : Int) = POfs.zero from rfl, POfs.add_zero]
    exact Mem.weak_valid_pointer_extends hmem hp
  no_overflow b₁ ofs b₂ delta hf _ := by
    cases hf
    rw [show POfs.unsigned (POfs.repr (0 : Int)) = 0 from rfl]
    simpa [POfs.unsigned, POfs.max_unsigned] using I64.unsigned_range_2 ofs
  different b₁ ofs₁ b₂ ofs₂ b₁' delta₁ b₂' delta₂ hne _ _ hf₁ hf₂ := by
    cases hf₁
    cases hf₂
    exact .inl hne

private theorem cmpu_bool_inject_mem {j : Meminj} {m m' : Mem}
    {c : Comparison} {v₁ v₂ v₁' v₂' : Val} {b : Bool}
    (hmem : PointerCompat j m m') (h₁ : Val.inject j v₁ v₁')
    (h₂ : Val.inject j v₂ v₂')
    (heval : Val.cmpu_bool (Mem.valid_pointer m) c v₁ v₂ = some b) :
    Val.cmpu_bool (Mem.valid_pointer m') c v₁' v₂' = some b :=
  Val.cmpu_bool_inject j (Mem.valid_pointer m) (Mem.valid_pointer m') c v₁ v₂ v₁' v₂' b
    hmem.valid hmem.weak hmem.no_overflow hmem.different h₁ h₂ heval

private theorem cmplu_bool_inject_mem {j : Meminj} {m m' : Mem}
    {c : Comparison} {v₁ v₂ v₁' v₂' : Val} {b : Bool}
    (hmem : PointerCompat j m m') (h₁ : Val.inject j v₁ v₁')
    (h₂ : Val.inject j v₂ v₂')
    (heval : Val.cmplu_bool (Mem.valid_pointer m) c v₁ v₂ = some b) :
    Val.cmplu_bool (Mem.valid_pointer m') c v₁' v₂' = some b :=
  Val.cmplu_bool_inject j (Mem.valid_pointer m) (Mem.valid_pointer m') c v₁ v₂ v₁' v₂' b
    hmem.valid hmem.weak hmem.no_overflow hmem.different h₁ h₂ heval

private theorem cmpl_bool_inj {j : Meminj} (c : Comparison) {b : Bool} {x x' y y' : Val}
    (hx : Val.inject j x x') (hy : Val.inject j y y')
    (h : Val.cmpl_bool c x y = some b) : Val.cmpl_bool c x' y' = some b := by
  cases hx <;> cases hy <;> first | exact h | contradiction

theorem EvalInject.condition {j : Meminj} {c : Condition} {xs ys : List Val}
    {b : Bool} {m m' : Mem}
    (args : Val.inject_list j xs ys) (mem : PointerCompat j m m')
    (ev : eval_condition c xs m = some b) : eval_condition c ys m' = some b := by
  cases args with
  | inject_list_nil => cases c <;> contradiction
  | inject_list_cons hx tail =>
    cases tail with
    | inject_list_nil =>
      cases c <;> simp only [eval_condition] at ev ⊢ <;> try contradiction
      case Ccompimm c n => exact Val.cmp_bool_inject j c _ _ _ _ b hx (.inject_int n) ev
      case Ccompuimm c n => exact cmpu_bool_inject_mem mem hx (.inject_int n) ev
      case Cmaskzero n | Cmasknotzero n =>
        exact Val.cmp_bool_inject j _ _ _ _ _ b (and_inj hx (.inject_int n)) (.inject_int _) ev
      case Ccomplimm c n => exact cmpl_bool_inj c hx (.inject_long n) ev
      case Ccompluimm c n => exact cmplu_bool_inject_mem mem hx (.inject_long n) ev
      case Cmasklzero n | Cmasklnotzero n =>
        exact cmpl_bool_inj _ (andl_inj hx (.inject_long n)) (.inject_long _) ev
      all_goals cases hx <;> first | exact ev | contradiction
    | inject_list_cons hy tail =>
      cases tail with
      | inject_list_nil =>
        cases c <;> simp only [eval_condition] at ev ⊢ <;> try contradiction
        case Ccomp c => exact Val.cmp_bool_inject j c _ _ _ _ b hx hy ev
        case Ccompu => exact cmpu_bool_inject_mem mem hx hy ev
        case Ccompshift c s n =>
          exact Val.cmp_bool_inject j c _ _ _ _ b hx (shift_inj s n hy) ev
        case Ccompushift c s n => exact cmpu_bool_inject_mem mem hx (shift_inj s n hy) ev
        case Ccompl c => exact cmpl_bool_inj c hx hy ev
        case Ccomplu => exact cmplu_bool_inject_mem mem hx hy ev
        case Ccomplshift c s n => exact cmpl_bool_inj c hx (shiftl_inj s n hy) ev
        case Ccomplushift c s n => exact cmplu_bool_inject_mem mem hx (shiftl_inj s n hy) ev
        all_goals cases hx <;> cases hy <;> first | exact ev | contradiction
      | inject_list_cons => cases c <;> contradiction

theorem eval_condition_inject {j : Meminj} {c : Condition} {xs ys : List Val}
    {b : Bool} {m m' : Mem}
    (args : Val.inject_list j xs ys) (mem : Mem.inject j m m')
    (ev : eval_condition c xs m = some b) : eval_condition c ys m' = some b :=
  EvalInject.condition args (.inject mem) ev

theorem EvalInject.addressing {F V : Type u} {F' V' : Type v}
    {ge : Genv.T F V} {ge' : Genv.T F' V'} {j : Meminj} {sp sp' : Val}
    {a : Addressing} {xs ys : List Val} {v : Val}
    (sym : ∀ id ofs, id ∈ globals_addressing a →
      Val.inject j (Genv.symbol_address ge id ofs) (Genv.symbol_address ge' id ofs))
    (stack : Val.inject j sp sp') (args : Val.inject_list j xs ys)
    (ev : eval_addressing ge sp a xs = some v) :
    ∃ w, eval_addressing ge' sp' a ys = some w ∧ Val.inject j v w := by
  apply Result.get _ ev
  cases args with
  | inject_list_nil =>
    cases a <;> try exact .none
    case Aglobal => exact .some (sym _ _ (.head _))
    case Ainstack => exact .some (Val.offset_ptr_inject _ _ _ _ stack)
  | inject_list_cons hx tail =>
    cases tail with
    | inject_list_nil =>
      cases a <;> try exact .none
      exact .some (Val.addl_inject _ _ _ _ _ hx (.inject_long _))
    | inject_list_cons hy tail =>
      cases tail with
      | inject_list_nil =>
        cases a <;> try exact .none
        case Aindexed2 => exact .some (Val.addl_inject _ _ _ _ _ hx hy)
        case Aindexed2shift =>
          exact .some (Val.addl_inject _ _ _ _ _ hx (shll_inj hy (.inject_int _)))
        case Aindexed2ext =>
          exact .some (Val.addl_inject _ _ _ _ _ hx (extend_inj _ _ hy))
      | inject_list_cons => cases a <;> exact .none

theorem eval_addressing_inject {F V : Type u} {F' V' : Type v}
    {ge : Genv.T F V} {ge' : Genv.T F' V'} {j : Meminj} {sp sp' : Val}
    {a : Addressing} {xs ys : List Val} {v : Val}
    (sym : ∀ id ofs, Val.inject j (Genv.symbol_address ge id ofs)
      (Genv.symbol_address ge' id ofs))
    (stack : Val.inject j sp sp') (args : Val.inject_list j xs ys)
    (ev : eval_addressing ge sp a xs = some v) :
    ∃ w, eval_addressing ge' sp' a ys = some w ∧ Val.inject j v w :=
  EvalInject.addressing (fun id ofs _ => sym id ofs) stack args ev

end LCC.AArch64
