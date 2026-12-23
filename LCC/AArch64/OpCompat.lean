/- The architecture interface used by the backend passes that are specialised
   from LCC/Backend. Names and statements follow LCC/X86/Op.lean, i.e. the
   EVAL_COMPAT, EVAL_LESSDEF and EVAL_INJECT sections of aarch64/Op.v. -/
import LCC.AArch64.EvalInject
import LCC.AArch64.EvalProof
import LCC.AArch64.OpTyping

namespace LCC.AArch64
universe u

def eq_condition (x y : Condition) : Decidable (x = y) := inferInstance
def eq_addressing (x y : Addressing) : Decidable (x = y) := inferInstance
def eq_operation (x y : Operation) : Decidable (x = y) := inferInstance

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

/-- `Op.eval_condition_inj`. -/
theorem eval_condition_inj {cond : Condition} {vl₁ vl₂ : List Val} {b : Bool}
    (hvals : Val.inject_list f vl₁ vl₂)
    (heval : eval_condition cond vl₁ m₁ = some b) :
    eval_condition cond vl₂ m₂ = some b :=
  EvalInject.condition hvals ⟨validPointer, weakPointer, noOverflow, differentPointers⟩ heval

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
    ∃ v₂, eval_operation ge₂ sp₂ op vl₂ m₂ = some v₂ ∧
      Val.inject f v₁ v₂ :=
  EvalInject.operation hsymbol ⟨validPointer, weakPointer, noOverflow, differentPointers⟩
    hsp hvals heval

/-- `Op.eval_addressing_inj`. -/
theorem eval_addressing_inj {F₁ F₂ V₁ V₂ : Type u}
    (ge₁ : Genv.T F₁ V₁) (ge₂ : Genv.T F₂ V₂) {f : Val.Meminj}
    {sp₁ sp₂ : Val} {addr : Addressing} {vl₁ vl₂ : List Val} {v₁ : Val}
    (hsymbol : ∀ id ofs, id ∈ globals_addressing addr →
      Val.inject f (Genv.symbol_address ge₁ id ofs)
        (Genv.symbol_address ge₂ id ofs))
    (hsp : Val.inject f sp₁ sp₂) (hvals : Val.inject_list f vl₁ vl₂)
    (heval : eval_addressing ge₁ sp₁ addr vl₁ = some v₁) :
    ∃ v₂, eval_addressing ge₂ sp₂ addr vl₂ = some v₂ ∧
      Val.inject f v₁ v₂ :=
  EvalInject.addressing hsymbol hsp hvals heval

section Lessdef
variable {vl₁ vl₂ : List Val} (hvals : Val.lessdef_list vl₁ vl₂)
include hvals

/-- `Op.eval_condition_lessdef`. -/
theorem eval_condition_lessdef {cond : Condition} {b : Bool} {m₁ m₂ : Mem}
    (hext : Mem.extends m₁ m₂)
    (heval : eval_condition cond vl₁ m₁ = some b) :
    eval_condition cond vl₂ m₂ = some b :=
  EvalInject.condition ((val_inject_list_lessdef _ _).mp hvals) (.extends hext) heval

/-- `Op.eval_operation_lessdef`. -/
theorem eval_operation_lessdef {F V : Type u} {ge : Genv.T F V}
    {sp : Val} {op : Operation} {v₁ : Val} {m₁ m₂ : Mem}
    (hext : Mem.extends m₁ m₂)
    (heval : eval_operation ge sp op vl₁ m₁ = some v₁) :
    ∃ v₂, eval_operation ge sp op vl₂ m₂ = some v₂ ∧ Val.lessdef v₁ v₂ := by
  obtain ⟨v₂, h, hv⟩ := EvalInject.operation (ge' := ge)
    (fun _ _ _ => (val_inject_lessdef _ _).mp (.lessdef_refl _)) (.extends hext)
    ((val_inject_lessdef _ _).mp (.lessdef_refl _))
    ((val_inject_list_lessdef _ _).mp hvals) heval
  exact ⟨v₂, h, (val_inject_lessdef _ _).mpr hv⟩

/-- `Op.eval_addressing_lessdef`. -/
theorem eval_addressing_lessdef {F V : Type u} {ge : Genv.T F V}
    {sp : Val} {addr : Addressing} {v₁ : Val}
    (heval : eval_addressing ge sp addr vl₁ = some v₁) :
    ∃ v₂, eval_addressing ge sp addr vl₂ = some v₂ ∧ Val.lessdef v₁ v₂ := by
  obtain ⟨v₂, h, hv⟩ := EvalInject.addressing (ge' := ge)
    (fun _ _ _ => (val_inject_lessdef _ _).mp (.lessdef_refl _))
    ((val_inject_lessdef _ _).mp (.lessdef_refl _))
    ((val_inject_list_lessdef _ _).mp hvals) heval
  exact ⟨v₂, h, (val_inject_lessdef _ _).mpr hv⟩

end Lessdef

/-- `Op.eval_offset_addressing` for 32-bit pointers, as used by the passes
    that split 64-bit accesses. There are none on this target. -/
theorem eval_offset_addressing_32 {F V : Type u} (ge : Genv.T F V)
    (sp : Val) (addr : Addressing) (args : List Val) (delta : Int)
    (addr' : Addressing) (v : Val)
    (_ : offset_addressing addr delta = some addr')
    (_ : eval_addressing ge sp addr args = some v)
    (hptr : Archi.ptr64 = false) :
    eval_addressing ge sp addr' args = some (Val.add v (.Vint (I32.repr delta))) :=
  absurd hptr (by decide)

end LCC.AArch64
