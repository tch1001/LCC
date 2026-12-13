/- Preservation of all conditions across memory extension and register
   refinement. A failed source comparison puts no constraint on the flags. -/
import LCC.AArch64.AsmFlags

namespace LCC.AArch64.Asmgen
open Asm

private theorem cmp_refine (f : Val → Val → Option Bool)
    (left : ∀ y, f .Vundef y = none) (right : ∀ x, f x .Vundef = none)
    {x x' y y' : Val} {b : Bool} (lx : Val.lessdef x x') (ly : Val.lessdef y y')
    (h : f x y = some b) : f x' y' = some b := by
  cases lx
  · cases ly
    · exact h
    · rw [right] at h; contradiction
  · rw [left] at h; contradiction

private theorem signed_refine (c : Comparison) {x x' y y' : Val} {b : Bool}
    (lx : Val.lessdef x x') (ly : Val.lessdef y y') (h : Val.cmp_bool c x y = some b) :
    Val.cmp_bool c x' y' = some b :=
  cmp_refine _ (by intro v; cases v <;> rfl) (by intro v; cases v <;> rfl) lx ly h

private theorem signedl_refine (c : Comparison) {x x' y y' : Val} {b : Bool}
    (lx : Val.lessdef x x') (ly : Val.lessdef y y') (h : Val.cmpl_bool c x y = some b) :
    Val.cmpl_bool c x' y' = some b :=
  cmp_refine _ (by intro v; cases v <;> rfl) (by intro v; cases v <;> rfl) lx ly h

set_option maxHeartbeats 800000 in
theorem condition_refine (c : Condition) {ms : Mach.regset} {rs : Regset} {m tm : Mem}
    {args : List Mreg} {b : Bool} (agree : Agree ms rs) (ext : Mem.«extends» m tm)
    (ev : eval_condition c (Mach.reglist ms args) m = some b) :
    eval_condition c (Mach.reglist (rs ∘ preg_of) args) tm = some b := by
  have mono : ∀ b ofs, Mem.valid_pointer m b ofs = true → Mem.valid_pointer tm b ofs = true :=
    fun _ _ hp => Mem.valid_pointer_extends ext hp
  match args with
  | [] => cases c <;> contradiction
  | _ :: _ :: _ :: _ => cases c <;> contradiction
  | [a] =>
    cases c with
    | Ccompimm cmp n => exact signed_refine cmp (agree a) (.lessdef_refl _) ev
    | Ccompuimm cmp n => exact Val.cmpu_bool_lessdef _ _ cmp _ _ _ _ _ mono (agree a) (.lessdef_refl _) ev
    | Ccomplimm cmp n => exact signedl_refine cmp (agree a) (.lessdef_refl _) ev
    | Ccompluimm cmp n => exact Val.cmplu_bool_lessdef _ _ cmp _ _ _ _ _ mono (agree a) (.lessdef_refl _) ev
    | Cmaskzero n =>
      exact signed_refine .Ceq (BinaryInt.eval_lessdef .Oand (agree a) (.lessdef_refl _)) (.lessdef_refl _) ev
    | Cmasknotzero n =>
      exact signed_refine .Cne (BinaryInt.eval_lessdef .Oand (agree a) (.lessdef_refl _)) (.lessdef_refl _) ev
    | Cmasklzero n =>
      exact signedl_refine .Ceq (BinaryInt.eval_lessdef .Oandl (agree a) (.lessdef_refl _)) (.lessdef_refl _) ev
    | Cmasklnotzero n =>
      exact signedl_refine .Cne (BinaryInt.eval_lessdef .Oandl (agree a) (.lessdef_refl _)) (.lessdef_refl _) ev
    | Ccompfzero cmp | Cnotcompfzero cmp | Ccompfszero cmp | Cnotcompfszero cmp =>
      simp only [Mach.reglist, List.map_cons, List.map_nil, Function.comp_apply, eval_condition] at ev ⊢
      have ha := agree a
      generalize ms a = x at ha ev
      cases ha <;> first | exact ev | contradiction
    | _ => contradiction
  | [a,d] =>
    cases c with
    | Ccomp cmp => exact signed_refine cmp (agree a) (agree d) ev
    | Ccompu cmp => exact Val.cmpu_bool_lessdef _ _ cmp _ _ _ _ _ mono (agree a) (agree d) ev
    | Ccompl cmp => exact signedl_refine cmp (agree a) (agree d) ev
    | Ccomplu cmp => exact Val.cmplu_bool_lessdef _ _ cmp _ _ _ _ _ mono (agree a) (agree d) ev
    | Ccompshift cmp s n => exact signed_refine cmp (agree a) (shift_le s n (agree d)) ev
    | Ccompushift cmp s n =>
      exact Val.cmpu_bool_lessdef _ _ cmp _ _ _ _ _ mono (agree a) (shift_le s n (agree d)) ev
    | Ccomplshift cmp s n => exact signedl_refine cmp (agree a) (shiftl_le s n (agree d)) ev
    | Ccomplushift cmp s n =>
      exact Val.cmplu_bool_lessdef _ _ cmp _ _ _ _ _ mono (agree a) (shiftl_le s n (agree d)) ev
    | Ccompf cmp | Cnotcompf cmp | Ccompfs cmp | Cnotcompfs cmp =>
      simp only [Mach.reglist, List.map_cons, List.map_nil, Function.comp_apply, eval_condition] at ev ⊢
      have ha := agree a
      have hd := agree d
      generalize ms a = x at ha ev
      generalize ms d = y at hd ev
      cases ha <;> cases hd <;> first | exact ev | contradiction | (cases h : rs (preg_of a) <;> rw [h] at ev <;> contradiction)
    | _ => contradiction

end LCC.AArch64.Asmgen
