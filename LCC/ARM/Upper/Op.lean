/- `arm/Op.v` for the passes above LTL: the evaluation of ARM conditions,
   operators and addressing modes over the global environments and memories of
   `LCC.ARM.Upper`. The meaning is that of the backend (`LCC.ARM.OpEval`); names
   and statements follow `LCC/X86/Op.lean`. -/
import LCC.ARM.EvalInject
import LCC.ARM.OpTyping
import LCC.ARM.Upper.Globalenvs

namespace LCC.ARM.Upper

universe u

variable [Conf]
set_option linter.unusedSectionVars false

def eq_condition (x y : Condition) : Decidable (x = y) := inferInstance
def eq_addressing (x y : Addressing) : Decidable (x = y) := inferInstance
def eq_operation (x y : Operation) : Decidable (x = y) := inferInstance

/-- `Op.eval_condition`. -/
def eval_condition (cond : Condition) (vl : List Val) (m : Mem) : Option Bool :=
  ARM.eval_condition cond vl (Mem.valid_pointer m)

/-- `Op.eval_addressing`. No ARM addressing mode names a global symbol. -/
def eval_addressing {F V : Type u} (_ge : Genv.T F V) (sp : Val) (addr : Addressing)
    (vl : List Val) : Option Val := ARM.eval_addressing sp addr vl

/-- `Op.eval_operation`. -/
def eval_operation {F V : Type u} (ge : Genv.T F V) (sp : Val) (op : Operation)
    (vl : List Val) (m : Mem) : Option Val :=
  ARM.eval_operation Conf.cfg (Genv.find_symbol ge) sp op vl (Mem.valid_pointer m)

/-! ## Typing -/

/-- `Op.type_of_operation_sound`. -/
theorem type_of_operation_sound {F V : Type u} (ge : Genv.T F V)
    (op : Operation) (vl : List Val) (sp v : Val) (m : Mem) (hne : op ≠ .Omove)
    (h : eval_operation ge sp op vl m = some v) :
    Val.has_type v (type_of_operation op).2 :=
  ARM.type_of_operation_sound _ _ _ _ _ _ _ hne h

/-! ## Transformations of operators -/

theorem eval_negate_condition (cond : Condition) (vl : List Val) (m : Mem) :
    eval_condition (negate_condition cond) vl m =
      (eval_condition cond vl m).map Bool.not :=
  ARM.eval_negate_condition cond vl _

theorem eval_shift_stack_addressing {F V : Type u} (ge : Genv.T F V)
    (sp : Block) (addr : Addressing) (vl : List Val) (delta : Int) :
    eval_addressing ge (.Vptr sp POfs.zero) (shift_stack_addressing delta addr) vl =
      eval_addressing ge (.Vptr sp (POfs.repr delta)) addr vl :=
  ARM.eval_shift_stack_addressing sp addr vl delta

theorem eval_shift_stack_operation {F V : Type u} (ge : Genv.T F V)
    (sp : Block) (op : Operation) (vl : List Val) (m : Mem) (delta : Int) :
    eval_operation ge (.Vptr sp POfs.zero) (shift_stack_operation delta op) vl m =
      eval_operation ge (.Vptr sp (POfs.repr delta)) op vl m :=
  ARM.eval_shift_stack_operation _ _ sp op vl _ delta

theorem eval_offset_addressing {F V : Type u} (ge : Genv.T F V)
    (sp : Val) (addr : Addressing) (args : List Val) (delta : Int)
    (addr' : Addressing) (v : Val)
    (hoffset : offset_addressing addr delta = some addr')
    (heval : eval_addressing ge sp addr args = some v)
    (_hptr : Archi.ptr64 = false) :
    eval_addressing ge sp addr' args = some (Val.add v (.Vint (I32.repr delta))) :=
  ARM.eval_offset_addressing sp addr args delta addr' v hoffset heval

/-! ## Dependence on the memory and on the global environment -/

theorem condition_depends_on_memory_correct (c : Condition) (args : List Val)
    (m₁ m₂ : Mem) (h : condition_depends_on_memory c = false) :
    eval_condition c args m₁ = eval_condition c args m₂ :=
  ARM.condition_depends_on_memory_correct c args _ _ h

theorem op_depends_on_memory_correct {F V : Type u} (ge : Genv.T F V)
    (sp : Val) (op : Operation) (args : List Val) (m₁ m₂ : Mem)
    (h : op_depends_on_memory op = false) :
    eval_operation ge sp op args m₁ = eval_operation ge sp op args m₂ :=
  ARM.op_depends_on_memory_correct _ _ sp op args _ _ h

theorem eval_addressing_preserved {F₁ F₂ V₁ V₂ : Type u}
    (ge₁ : Genv.T F₁ V₁) (ge₂ : Genv.T F₂ V₂)
    (_agreeOnSymbols : ∀ id, Genv.find_symbol ge₂ id = Genv.find_symbol ge₁ id)
    (sp : Val) (addr : Addressing) (vl : List Val) :
    eval_addressing ge₂ sp addr vl = eval_addressing ge₁ sp addr vl := rfl

theorem eval_operation_preserved {F₁ F₂ V₁ V₂ : Type u}
    (ge₁ : Genv.T F₁ V₁) (ge₂ : Genv.T F₂ V₂)
    (agreeOnSymbols : ∀ id, Genv.find_symbol ge₂ id = Genv.find_symbol ge₁ id)
    (sp : Val) (op : Operation) (vl : List Val) (m : Mem) :
    eval_operation ge₂ sp op vl m = eval_operation ge₁ sp op vl m := by
  unfold eval_operation
  rw [funext agreeOnSymbols]

/-! ## Compatibility with injections and with the less-defined relation -/

namespace OpInject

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

end OpInject

section Injection
variable {f : Val.Meminj} {m₁ m₂ : Mem}
    (validPointer : ∀ b₁ ofs b₂ delta, f b₁ = some (b₂, delta) →
      Mem.valid_pointer m₁ b₁ (POfs.unsigned ofs) = true →
      Mem.valid_pointer m₂ b₂
        (POfs.unsigned (POfs.add ofs (POfs.repr delta))) = true)
    (weakPointer : ∀ b₁ ofs b₂ delta, f b₁ = some (b₂, delta) →
      Mem.weak_valid_pointer m₁ b₁ (POfs.unsigned ofs) = true →
      Mem.weak_valid_pointer m₂ b₂
        (POfs.unsigned (POfs.add ofs (POfs.repr delta))) = true)
    (noOverflow : ∀ b₁ ofs b₂ delta, f b₁ = some (b₂, delta) →
      Mem.weak_valid_pointer m₁ b₁ (POfs.unsigned ofs) = true →
      0 ≤ POfs.unsigned ofs + POfs.unsigned (POfs.repr delta) ∧
        POfs.unsigned ofs + POfs.unsigned (POfs.repr delta) ≤
          POfs.max_unsigned)
    (differentPointers : ∀ b₁ ofs₁ b₂ ofs₂ b₁' delta₁ b₂' delta₂,
      b₁ ≠ b₂ → Mem.valid_pointer m₁ b₁ (POfs.unsigned ofs₁) = true →
      Mem.valid_pointer m₁ b₂ (POfs.unsigned ofs₂) = true →
      f b₁ = some (b₁', delta₁) → f b₂ = some (b₂', delta₂) →
      b₁' ≠ b₂' ∨ POfs.unsigned (POfs.add ofs₁ (POfs.repr delta₁)) ≠
        POfs.unsigned (POfs.add ofs₂ (POfs.repr delta₂)))
include validPointer weakPointer noOverflow differentPointers

theorem OpInject.compares :
    ComparesInjected f (Mem.valid_pointer m₁) (Mem.valid_pointer m₂) :=
  fun h hu hv => Val.cmpu_bool_inject f _ _ _ _ _ _ _ _ validPointer weakPointer noOverflow
    differentPointers (OpInject.up hu) (OpInject.up hv) h

/-- `Op.eval_condition_inj`. -/
theorem eval_condition_inj {cond : Condition} {vl₁ vl₂ : List Val} {b : Bool}
    (hvals : Val.inject_list f vl₁ vl₂)
    (heval : eval_condition cond vl₁ m₁ = some b) :
    eval_condition cond vl₂ m₂ = some b :=
  eval_condition_inject_of
    (OpInject.compares validPointer weakPointer noOverflow differentPointers)
    (OpInject.downs hvals) heval

end Injection

/-- `Op.eval_operation_inj`. -/
theorem eval_operation_inj {F₁ F₂ V₁ V₂ : Type u}
    (ge₁ : Genv.T F₁ V₁) (ge₂ : Genv.T F₂ V₂) {f : Val.Meminj} {m₁ m₂ : Mem}
    (validPointer : ∀ b₁ ofs b₂ delta, f b₁ = some (b₂, delta) →
      Mem.valid_pointer m₁ b₁ (POfs.unsigned ofs) = true →
      Mem.valid_pointer m₂ b₂
        (POfs.unsigned (POfs.add ofs (POfs.repr delta))) = true)
    (weakPointer : ∀ b₁ ofs b₂ delta, f b₁ = some (b₂, delta) →
      Mem.weak_valid_pointer m₁ b₁ (POfs.unsigned ofs) = true →
      Mem.weak_valid_pointer m₂ b₂
        (POfs.unsigned (POfs.add ofs (POfs.repr delta))) = true)
    (noOverflow : ∀ b₁ ofs b₂ delta, f b₁ = some (b₂, delta) →
      Mem.weak_valid_pointer m₁ b₁ (POfs.unsigned ofs) = true →
      0 ≤ POfs.unsigned ofs + POfs.unsigned (POfs.repr delta) ∧
        POfs.unsigned ofs + POfs.unsigned (POfs.repr delta) ≤
          POfs.max_unsigned)
    (differentPointers : ∀ b₁ ofs₁ b₂ ofs₂ b₁' delta₁ b₂' delta₂,
      b₁ ≠ b₂ → Mem.valid_pointer m₁ b₁ (POfs.unsigned ofs₁) = true →
      Mem.valid_pointer m₁ b₂ (POfs.unsigned ofs₂) = true →
      f b₁ = some (b₁', delta₁) → f b₂ = some (b₂', delta₂) →
      b₁' ≠ b₂' ∨ POfs.unsigned (POfs.add ofs₁ (POfs.repr delta₁)) ≠
        POfs.unsigned (POfs.add ofs₂ (POfs.repr delta₂)))
    {op : Operation} {sp₁ sp₂ : Val} {vl₁ vl₂ : List Val} {v₁ : Val}
    (hsymbol : ∀ id ofs, id ∈ globals_operation op →
      Val.inject f (Genv.symbol_address ge₁ id ofs)
        (Genv.symbol_address ge₂ id ofs))
    (hsp : Val.inject f sp₁ sp₂) (hvals : Val.inject_list f vl₁ vl₂)
    (heval : eval_operation ge₁ sp₁ op vl₁ m₁ = some v₁) :
    ∃ v₂, eval_operation ge₂ sp₂ op vl₂ m₂ = some v₂ ∧ Val.inject f v₁ v₂ := by
  obtain ⟨w, h, hw⟩ := eval_operation_inject_of (ge' := Genv.find_symbol ge₂)
    (fun id o hin => OpInject.down (hsymbol id o hin))
    (OpInject.compares validPointer weakPointer noOverflow differentPointers)
    (OpInject.down hsp) (OpInject.downs hvals) heval
  exact ⟨w, h, OpInject.up hw⟩

/-- `Op.eval_addressing_inj`. -/
theorem eval_addressing_inj {F₁ F₂ V₁ V₂ : Type u}
    (ge₁ : Genv.T F₁ V₁) (ge₂ : Genv.T F₂ V₂) {f : Val.Meminj}
    {sp₁ sp₂ : Val} {addr : Addressing} {vl₁ vl₂ : List Val} {v₁ : Val}
    (_hsymbol : ∀ id ofs, id ∈ globals_addressing addr →
      Val.inject f (Genv.symbol_address ge₁ id ofs)
        (Genv.symbol_address ge₂ id ofs))
    (hsp : Val.inject f sp₁ sp₂) (hvals : Val.inject_list f vl₁ vl₂)
    (heval : eval_addressing ge₁ sp₁ addr vl₁ = some v₁) :
    ∃ v₂, eval_addressing ge₂ sp₂ addr vl₂ = some v₂ ∧ Val.inject f v₁ v₂ := by
  obtain ⟨w, h, hw⟩ := eval_addressing_inject (OpInject.down hsp) (OpInject.downs hvals) heval
  exact ⟨w, h, OpInject.up hw⟩

section Lessdef
variable {vl₁ vl₂ : List Val} (hvals : Val.lessdef_list vl₁ vl₂)
include hvals

omit hvals in
private theorem compares_extends {m₁ m₂ : Mem} (hext : Mem.extends m₁ m₂) :
    ComparesInjected inject_id (Mem.valid_pointer m₁) (Mem.valid_pointer m₂) :=
  fun h hu hv => Val.cmpu_bool_lessdef _ _ _ _ _ _ _ _
    (fun _ _ => Mem.valid_pointer_extends hext)
    ((val_inject_id _ _).mp (OpInject.up hu)) ((val_inject_id _ _).mp (OpInject.up hv)) h

/-- `Op.eval_condition_lessdef`. -/
theorem eval_condition_lessdef {cond : Condition} {b : Bool} {m₁ m₂ : Mem}
    (hext : Mem.extends m₁ m₂)
    (heval : eval_condition cond vl₁ m₁ = some b) :
    eval_condition cond vl₂ m₂ = some b :=
  eval_condition_inject_of (compares_extends hext)
    (OpInject.downs ((val_inject_list_lessdef _ _).mp hvals)) heval

/-- `Op.eval_operation_lessdef`. -/
theorem eval_operation_lessdef {F V : Type u} {ge : Genv.T F V}
    {sp : Val} {op : Operation} {v₁ : Val} {m₁ m₂ : Mem}
    (hext : Mem.extends m₁ m₂)
    (heval : eval_operation ge sp op vl₁ m₁ = some v₁) :
    ∃ v₂, eval_operation ge sp op vl₂ m₂ = some v₂ ∧ Val.lessdef v₁ v₂ := by
  obtain ⟨w, h, hw⟩ := eval_operation_inject_of (ge' := Genv.find_symbol ge)
    (fun _ _ _ => OpInject.down ((val_inject_id _ _).mpr (.lessdef_refl _)))
    (compares_extends hext) (OpInject.down ((val_inject_id _ _).mpr (.lessdef_refl sp)))
    (OpInject.downs ((val_inject_list_lessdef _ _).mp hvals)) heval
  exact ⟨w, h, (val_inject_id _ _).mp (OpInject.up hw)⟩

/-- `Op.eval_addressing_lessdef`. -/
theorem eval_addressing_lessdef {F V : Type u} {ge : Genv.T F V}
    {sp : Val} {addr : Addressing} {v₁ : Val}
    (heval : eval_addressing ge sp addr vl₁ = some v₁) :
    ∃ v₂, eval_addressing ge sp addr vl₂ = some v₂ ∧ Val.lessdef v₁ v₂ := by
  obtain ⟨w, h, hw⟩ := eval_addressing_inject
    (OpInject.down ((val_inject_id _ _).mpr (.lessdef_refl sp)))
    (OpInject.downs ((val_inject_list_lessdef _ _).mp hvals)) heval
  exact ⟨w, h, (val_inject_id _ _).mp (OpInject.up hw)⟩

end Lessdef

end LCC.ARM.Upper
