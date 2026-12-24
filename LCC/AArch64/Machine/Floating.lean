/- Floating-point instructions. -/
import LCC.AArch64.Machine.Compare

namespace LCC.AArch64.Machine
open Asm

variable {A : Place} {zones : Zones} {rs rs' : Regset} {m : Mem} {s : MState} {e : Env}
  {l : List Inst} {rel : Relocation} {ge : Genv} {f : Function} {i : Instruction} {v v₁ v₂ v₃ : Val} {w w₁ w₂ w₃ : BitVec 64}

/-! ## Values -/

theorem Rep.dbl {x : Float} (h : Rep A (.Vfloat x) w) : dbl w = x := by
  rw [show w = _ from h, Machine.dbl, Float.of_to_bits]

theorem Rep.sgl {x : Float32'} (h : Rep A (.Vsingle x) w) : sgl w = x := by
  rw [Machine.sgl, show w.setWidth 32 = _ from h, Float32'.of_to_bits]

theorem Rep.ofDbl (x : Float) : Rep A (.Vfloat x) (ofDbl x) := rfl
theorem Rep.ofSgl (x : Float32') : Rep A (.Vsingle x) (ofSgl x) := low_low _

theorem sim_fmov {rd r : Freg} (st : Start A zones rs m s) (h : lower e s.pc (.Pfmov rd r) = some l) :
    Sim A zones (.Pfmov rd r) l rs s (Expanded.exec rel ge f (.Pfmov rd r) rs m) :=
  .d st rd (Option.some.inj h).symm rfl (st.regs.d r) rfl (fun _ => rfl)

theorem sim_fmovi {sz : Fsize} {rd : Freg} {r : Ireg0} (st : Start A zones rs m s)
    (h : lower e s.pc (.Pfmovi sz rd r) = some l) :
    Sim A zones (.Pfmovi sz rd r) l rs s (Expanded.exec rel ge f (.Pfmovi sz rd r) rs m) := by
  cases sz
  · refine .d (w := ((s.r (zr r)).setWidth 32).setWidth 64) st rd (Option.some.inj h).symm rfl ?_ rfl (fun _ => rfl)
    have := st.regs.ir0w r
    generalize ir0w rs r = v at this
    values
    simp only [float32_of_bits, Rep, low_low, Float32'.to_of_bits]
    exact this
  · refine .d (w := s.r (zr r)) st rd (Option.some.inj h).symm rfl ?_ rfl (fun _ => rfl)
    have := st.regs.ir0x r
    generalize ir0x rs r = v at this
    values
    simp only [float64_of_bits, Rep, Float.to_of_bits]
    exact this

/-! ## Operations on one, two and three numbers -/

theorem sim_fabs {sz : Fsize} {rd r : Freg} (st : Start A zones rs m s) (h : lower e s.pc (.Pfabs sz rd r) = some l) :
    Sim A zones (.Pfabs sz rd r) l rs s (Expanded.exec rel ge f (.Pfabs sz rd r) rs m) := by
  have hr := st.regs.d r
  cases sz
  · refine .d st rd (Option.some.inj h).symm rfl ?_ rfl (fun _ => rfl)
    generalize rs (.FR r) = v at hr
    values
    exact (show Rep A (Val.absfs _) _ from hr.sgl ▸ .ofSgl _)
  · refine .d st rd (Option.some.inj h).symm rfl ?_ rfl (fun _ => rfl)
    generalize rs (.FR r) = v at hr
    values
    exact (show Rep A (Val.absf _) _ from hr.dbl ▸ .ofDbl _)

theorem sim_fneg {sz : Fsize} {rd r : Freg} (st : Start A zones rs m s) (h : lower e s.pc (.Pfneg sz rd r) = some l) :
    Sim A zones (.Pfneg sz rd r) l rs s (Expanded.exec rel ge f (.Pfneg sz rd r) rs m) := by
  have hr := st.regs.d r
  cases sz
  · refine .d st rd (Option.some.inj h).symm rfl ?_ rfl (fun _ => rfl)
    generalize rs (.FR r) = v at hr
    values
    exact (show Rep A (Val.negfs _) _ from hr.sgl ▸ .ofSgl _)
  · refine .d st rd (Option.some.inj h).symm rfl ?_ rfl (fun _ => rfl)
    generalize rs (.FR r) = v at hr
    values
    exact (show Rep A (Val.negf _) _ from hr.dbl ▸ .ofDbl _)

theorem sim_fsqrt {sz : Fsize} {rd r : Freg} (st : Start A zones rs m s) (h : lower e s.pc (.Pfsqrt sz rd r) = some l) :
    Sim A zones (.Pfsqrt sz rd r) l rs s (Expanded.exec rel ge f (.Pfsqrt sz rd r) rs m) := by
  have hr := st.regs.d r
  cases sz
  · refine .d st rd (Option.some.inj h).symm rfl ?_ rfl (fun _ => rfl)
    generalize rs (.FR r) = v at hr
    values
    exact (show Rep A (Expanded.fsqrt .S _) _ from hr.sgl ▸ .ofSgl _)
  · refine .d st rd (Option.some.inj h).symm rfl ?_ rfl (fun _ => rfl)
    generalize rs (.FR r) = v at hr
    values
    exact (show Rep A (Expanded.fsqrt .D _) _ from hr.dbl ▸ .ofDbl _)

theorem sim_fcvtds {rd r : Freg} (st : Start A zones rs m s) (h : lower e s.pc (.Pfcvtds rd r) = some l) :
    Sim A zones (.Pfcvtds rd r) l rs s (Expanded.exec rel ge f (.Pfcvtds rd r) rs m) := by
  have hr := st.regs.d r
  refine .d st rd (Option.some.inj h).symm rfl ?_ rfl (fun _ => rfl)
  generalize rs (.FR r) = v at hr
  values
  exact (show Rep A (floatofsingle _) _ from hr.sgl ▸ .ofDbl _)

theorem sim_fcvtsd {rd r : Freg} (st : Start A zones rs m s) (h : lower e s.pc (.Pfcvtsd rd r) = some l) :
    Sim A zones (.Pfcvtsd rd r) l rs s (Expanded.exec rel ge f (.Pfcvtsd rd r) rs m) := by
  have hr := st.regs.d r
  refine .d st rd (Option.some.inj h).symm rfl ?_ rfl (fun _ => rfl)
  generalize rs (.FR r) = v at hr
  values
  exact (show Rep A (singleoffloat _) _ from hr.dbl ▸ .ofSgl _)

theorem Rep.lift64 {g : Float → Float → Float} (h₁ : Rep A v₁ w₁) (h₂ : Rep A v₂ w₂) :
    Rep A (FP64.lift g v₁ v₂) (Machine.ofDbl (g (Machine.dbl w₁) (Machine.dbl w₂))) := by
  values
  rw [h₁.dbl, h₂.dbl]; exact .ofDbl _

theorem Rep.lift32 {g : Float32' → Float32' → Float32'} (h₁ : Rep A v₁ w₁) (h₂ : Rep A v₂ w₂) :
    Rep A (FP32.lift g v₁ v₂) (Machine.ofSgl (g (Machine.sgl w₁) (Machine.sgl w₂))) := by
  values
  rw [h₁.sgl, h₂.sgl]; exact .ofSgl _

theorem sim_fadd {sz : Fsize} {rd r₁ r₂ : Freg} (st : Start A zones rs m s)
    (h : lower e s.pc (.Pfadd sz rd r₁ r₂) = some l) :
    Sim A zones (.Pfadd sz rd r₁ r₂) l rs s (Expanded.exec rel ge f (.Pfadd sz rd r₁ r₂) rs m) := by
  cases sz
  · exact .d st rd (Option.some.inj h).symm rfl (.lift32 (g := FP32.add) (st.regs.d r₁) (st.regs.d r₂)) rfl (fun _ => rfl)
  · exact .d st rd (Option.some.inj h).symm rfl (.lift64 (g := FP64.add) (st.regs.d r₁) (st.regs.d r₂)) rfl (fun _ => rfl)

theorem sim_fsub {sz : Fsize} {rd r₁ r₂ : Freg} (st : Start A zones rs m s)
    (h : lower e s.pc (.Pfsub sz rd r₁ r₂) = some l) :
    Sim A zones (.Pfsub sz rd r₁ r₂) l rs s (Expanded.exec rel ge f (.Pfsub sz rd r₁ r₂) rs m) := by
  cases sz
  · exact .d st rd (Option.some.inj h).symm rfl (.lift32 (g := FP32.sub) (st.regs.d r₁) (st.regs.d r₂)) rfl (fun _ => rfl)
  · exact .d st rd (Option.some.inj h).symm rfl (.lift64 (g := FP64.sub) (st.regs.d r₁) (st.regs.d r₂)) rfl (fun _ => rfl)

theorem sim_fmul {sz : Fsize} {rd r₁ r₂ : Freg} (st : Start A zones rs m s)
    (h : lower e s.pc (.Pfmul sz rd r₁ r₂) = some l) :
    Sim A zones (.Pfmul sz rd r₁ r₂) l rs s (Expanded.exec rel ge f (.Pfmul sz rd r₁ r₂) rs m) := by
  cases sz
  · exact .d st rd (Option.some.inj h).symm rfl (.lift32 (g := FP32.mul) (st.regs.d r₁) (st.regs.d r₂)) rfl (fun _ => rfl)
  · exact .d st rd (Option.some.inj h).symm rfl (.lift64 (g := FP64.mul) (st.regs.d r₁) (st.regs.d r₂)) rfl (fun _ => rfl)

theorem sim_fdiv {sz : Fsize} {rd r₁ r₂ : Freg} (st : Start A zones rs m s)
    (h : lower e s.pc (.Pfdiv sz rd r₁ r₂) = some l) :
    Sim A zones (.Pfdiv sz rd r₁ r₂) l rs s (Expanded.exec rel ge f (.Pfdiv sz rd r₁ r₂) rs m) := by
  cases sz
  · exact .d st rd (Option.some.inj h).symm rfl (.lift32 (g := FP32.div) (st.regs.d r₁) (st.regs.d r₂)) rfl (fun _ => rfl)
  · exact .d st rd (Option.some.inj h).symm rfl (.lift64 (g := FP64.div) (st.regs.d r₁) (st.regs.d r₂)) rfl (fun _ => rfl)

theorem sim_fnmul {sz : Fsize} {rd r₁ r₂ : Freg} (st : Start A zones rs m s)
    (h : lower e s.pc (.Pfnmul sz rd r₁ r₂) = some l) :
    Sim A zones (.Pfnmul sz rd r₁ r₂) l rs s (Expanded.exec rel ge f (.Pfnmul sz rd r₁ r₂) rs m) := by
  have h₁ := st.regs.d r₁
  have h₂ := st.regs.d r₂
  cases sz
  · refine .d (w := float2 false .nmul _ _) st rd (Option.some.inj h).symm rfl ?_ rfl (fun _ => rfl)
    generalize rs (.FR r₁) = v₁ at h₁
    generalize rs (.FR r₂) = v₂ at h₂
    values
    simp only [float2, Bool.false_eq_true, if_false, h₁.sgl, h₂.sgl]
    exact .ofSgl _
  · refine .d (w := float2 true .nmul _ _) st rd (Option.some.inj h).symm rfl ?_ rfl (fun _ => rfl)
    generalize rs (.FR r₁) = v₁ at h₁
    generalize rs (.FR r₂) = v₂ at h₂
    values
    simp only [float2, if_true, h₁.dbl, h₂.dbl]
    exact .ofDbl _

theorem Rep.fused {sz : Fsize} (negate sub : Bool) (h₁ : Rep A v₁ w₁) (h₂ : Rep A v₂ w₂) (h₃ : Rep A v₃ w₃) :
    Rep A (Expanded.fused sz (negate != sub) negate v₁ v₂ v₃) (float3 (double sz) negate sub w₂ w₃ w₁) := by
  cases sz
  · cases v₁ <;> cases v₂ <;> first | exact trivial | skip
    cases v₃ <;> first | exact trivial | skip
    simp only [float3, Machine.double, Bool.false_eq_true, if_false, h₁.sgl, h₂.sgl, h₃.sgl]
    exact .ofSgl _
  · cases v₁ <;> cases v₂ <;> first | exact trivial | skip
    cases v₃ <;> first | exact trivial | skip
    simp only [float3, Machine.double, if_true, h₁.dbl, h₂.dbl, h₃.dbl]
    exact .ofDbl _

theorem sim_fmadd {sz : Fsize} {rd r₁ r₂ r₃ : Freg} (st : Start A zones rs m s)
    (h : lower e s.pc (.Pfmadd sz rd r₁ r₂ r₃) = some l) :
    Sim A zones (.Pfmadd sz rd r₁ r₂ r₃) l rs s (Expanded.exec rel ge f (.Pfmadd sz rd r₁ r₂ r₃) rs m) :=
  .d st rd (Option.some.inj h).symm rfl (.fused false false (st.regs.d r₁) (st.regs.d r₂) (st.regs.d r₃)) rfl (fun _ => rfl)

theorem sim_fmsub {sz : Fsize} {rd r₁ r₂ r₃ : Freg} (st : Start A zones rs m s)
    (h : lower e s.pc (.Pfmsub sz rd r₁ r₂ r₃) = some l) :
    Sim A zones (.Pfmsub sz rd r₁ r₂ r₃) l rs s (Expanded.exec rel ge f (.Pfmsub sz rd r₁ r₂ r₃) rs m) :=
  .d st rd (Option.some.inj h).symm rfl (.fused false true (st.regs.d r₁) (st.regs.d r₂) (st.regs.d r₃)) rfl (fun _ => rfl)

theorem sim_fnmadd {sz : Fsize} {rd r₁ r₂ r₃ : Freg} (st : Start A zones rs m s)
    (h : lower e s.pc (.Pfnmadd sz rd r₁ r₂ r₃) = some l) :
    Sim A zones (.Pfnmadd sz rd r₁ r₂ r₃) l rs s (Expanded.exec rel ge f (.Pfnmadd sz rd r₁ r₂ r₃) rs m) :=
  .d st rd (Option.some.inj h).symm rfl (.fused true false (st.regs.d r₁) (st.regs.d r₂) (st.regs.d r₃)) rfl (fun _ => rfl)

theorem sim_fnmsub {sz : Fsize} {rd r₁ r₂ r₃ : Freg} (st : Start A zones rs m s)
    (h : lower e s.pc (.Pfnmsub sz rd r₁ r₂ r₃) = some l) :
    Sim A zones (.Pfnmsub sz rd r₁ r₂ r₃) l rs s (Expanded.exec rel ge f (.Pfnmsub sz rd r₁ r₂ r₃) rs m) :=
  .d st rd (Option.some.inj h).symm rfl (.fused true true (st.regs.d r₁) (st.regs.d r₂) (st.regs.d r₃)) rfl (fun _ => rfl)

theorem Rep.extreme {sz : Fsize} (max : Bool) (h₁ : Rep A v₁ w₁) (h₂ : Rep A v₂ w₂) :
    Rep A (Expanded.extreme sz max v₁ v₂) (float2 (double sz) (if max then .max else .min) w₁ w₂) := by
  cases sz
  · trivial
  · values
    rename_i x y
    have h : float2 true (if max then .max else .min) w₁ w₂ = Machine.ofDbl (extreme64 max x y) := by
      cases max <;> simp only [float2, if_true, if_false, Bool.false_eq_true, h₁.dbl, h₂.dbl, Machine.extreme, extreme64] <;>
        rw [show w₁ = Machine.ofDbl x from h₁, show w₂ = Machine.ofDbl y from h₂] <;>
        repeat' split
      all_goals first
        | rfl
        | contradiction
        | exact (Float.to_of_bits _).symm
    exact h ▸ .ofDbl _

theorem sim_fmax {sz : Fsize} {rd r₁ r₂ : Freg} (st : Start A zones rs m s)
    (h : lower e s.pc (.Pfmax sz rd r₁ r₂) = some l) :
    Sim A zones (.Pfmax sz rd r₁ r₂) l rs s (Expanded.exec rel ge f (.Pfmax sz rd r₁ r₂) rs m) :=
  .d st rd (Option.some.inj h).symm rfl (.extreme true (st.regs.d r₁) (st.regs.d r₂)) rfl (fun _ => rfl)

theorem sim_fmin {sz : Fsize} {rd r₁ r₂ : Freg} (st : Start A zones rs m s)
    (h : lower e s.pc (.Pfmin sz rd r₁ r₂) = some l) :
    Sim A zones (.Pfmin sz rd r₁ r₂) l rs s (Expanded.exec rel ge f (.Pfmin sz rd r₁ r₂) rs m) :=
  .d st rd (Option.some.inj h).symm rfl (.extreme false (st.regs.d r₁) (st.regs.d r₂)) rfl (fun _ => rfl)

/-! ## Conversions -/

theorem Rep.converted_int (o : Option Int32) (d : Int32) :
    Rep A (Val.maketotal (o.map Vint)) ((o.getD d).setWidth 64) := by
  cases o
  · trivial
  · exact .int _

theorem Rep.converted_long (o : Option Int64) (d : Int64) : Rep A (Val.maketotal (o.map Vlong)) (o.getD d) := by
  cases o
  · trivial
  · exact .long _

theorem sim_fcvtzs {isz : Isize} {fsz : Fsize} {rd : Ireg} {r : Freg} (st : Start A zones rs m s)
    (h : lower e s.pc (.Pfcvtzs isz fsz rd r) = some l) :
    Sim A zones (.Pfcvtzs isz fsz rd r) l rs s (Expanded.exec rel ge f (.Pfcvtzs isz fsz rd r) rs m) := by
  have hr := st.regs.d r
  cases isz <;> cases fsz
  all_goals
    refine .x (w := intOfFloat _ _ false _) st rd (Option.some.inj h).symm rfl ?_ rfl (fun _ => rfl)
    generalize rs (.FR r) = v at hr
    values
    first | have hr := hr.dbl | have hr := hr.sgl
    simp only [intOfFloat, wide, double, Bool.false_eq_true, if_false, if_true, hr]
    first | exact .converted_int _ _ | exact .converted_long _ _

theorem sim_fcvtzu {isz : Isize} {fsz : Fsize} {rd : Ireg} {r : Freg} (st : Start A zones rs m s)
    (h : lower e s.pc (.Pfcvtzu isz fsz rd r) = some l) :
    Sim A zones (.Pfcvtzu isz fsz rd r) l rs s (Expanded.exec rel ge f (.Pfcvtzu isz fsz rd r) rs m) := by
  have hr := st.regs.d r
  cases isz <;> cases fsz
  all_goals
    refine .x (w := intOfFloat _ _ true _) st rd (Option.some.inj h).symm rfl ?_ rfl (fun _ => rfl)
    generalize rs (.FR r) = v at hr
    values
    first | have hr := hr.dbl | have hr := hr.sgl
    simp only [intOfFloat, wide, double, Bool.false_eq_true, if_false, if_true, hr]
    first | exact .converted_int _ _ | exact .converted_long _ _

theorem sim_scvtf {fsz : Fsize} {isz : Isize} {rd : Freg} {r : Ireg} (st : Start A zones rs m s)
    (h : lower e s.pc (.Pscvtf fsz isz rd r) = some l) :
    Sim A zones (.Pscvtf fsz isz rd r) l rs s (Expanded.exec rel ge f (.Pscvtf fsz isz rd r) rs m) := by
  have hr := st.regs.ir r
  cases isz <;> cases fsz
  all_goals
    refine .d (w := floatOfInt _ _ false _) st rd (Option.some.inj h).symm rfl ?_ rfl (fun _ => rfl)
    generalize rs (.IR r) = v at hr
    values
    simp only [Rep] at hr
    simp only [floatOfInt, wide, double, Bool.false_eq_true, if_false, if_true, hr]
    first | exact .ofDbl _ | exact .ofSgl _

theorem sim_ucvtf {fsz : Fsize} {isz : Isize} {rd : Freg} {r : Ireg} (st : Start A zones rs m s)
    (h : lower e s.pc (.Pucvtf fsz isz rd r) = some l) :
    Sim A zones (.Pucvtf fsz isz rd r) l rs s (Expanded.exec rel ge f (.Pucvtf fsz isz rd r) rs m) := by
  have hr := st.regs.ir r
  cases isz <;> cases fsz
  all_goals
    refine .d (w := floatOfInt _ _ true _) st rd (Option.some.inj h).symm rfl ?_ rfl (fun _ => rfl)
    generalize rs (.IR r) = v at hr
    values
    simp only [Rep] at hr
    simp only [floatOfInt, wide, double, Bool.false_eq_true, if_false, if_true, hr]
    first | exact .ofDbl _ | exact .ofSgl _

/-! ## Comparisons -/

theorem of_bool_bit (b : Bool) : Bit (Val.of_bool b) b := by
  cases b <;> intro _ h <;> cases h <;> rfl

theorem compared (rs : Regset) (o : Option Ordering) :
    let lt := cmpOfComparison .Clt o
    let eq := cmpOfComparison .Ceq o
    let rs' := set_flags rs (Val.of_bool lt) (Val.of_bool eq) (Val.of_bool !lt) (Val.of_bool !(orderedOfComparison o))
    Match rs' (compareFlags lt eq (orderedOfComparison o)) ∧ Bit (rs' (.CR .CC)) (compareFlags lt eq (orderedOfComparison o)).c := by
  rcases o with _ | (_ | _ | _) <;> exact ⟨⟨of_bool_bit _, of_bool_bit _, of_bool_bit _⟩, of_bool_bit _⟩

theorem forgotten (rs : Regset) (fl : Flags) : Match (undef_flags rs) fl ∧ Bit (undef_flags rs (.CR .CC)) fl.c :=
  ⟨⟨.undef _, .undef _, .undef _⟩, .undef _⟩

theorem compare_float_flags (rs : Regset) (h₁ : Rep A v₁ w₁) (h₂ : Rep A v₂ w₂) :
    Match (compare_float rs v₁ v₂) (floatCompare true w₁ w₂) ∧
      Bit (compare_float rs v₁ v₂ (.CR .CC)) (floatCompare true w₁ w₂).c := by
  unfold compare_float
  split
  · simp only [floatCompare, if_true, h₁.dbl, h₂.dbl]
    exact compared rs _
  · exact forgotten _ _

theorem compare_single_flags (rs : Regset) (h₁ : Rep A v₁ w₁) (h₂ : Rep A v₂ w₂) :
    Match (compare_single rs v₁ v₂) (floatCompare false w₁ w₂) ∧
      Bit (compare_single rs v₁ v₂ (.CR .CC)) (floatCompare false w₁ w₂).c := by
  unfold compare_single
  split
  · simp only [floatCompare, Bool.false_eq_true, if_false, h₁.sgl, h₂.sgl]
    exact compared rs _
  · exact forgotten _ _

theorem compare_float_keeps (rs : Regset) (v₁ v₂ : Val) (r : Preg) (h : ∀ c, r ≠ .CR c) :
    compare_float rs v₁ v₂ r = rs r := by
  unfold compare_float
  split <;> cases r <;> first | rfl | exact absurd rfl (h _)

theorem compare_single_keeps (rs : Regset) (v₁ v₂ : Val) (r : Preg) (h : ∀ c, r ≠ .CR c) :
    compare_single rs v₁ v₂ r = rs r := by
  unfold compare_single
  split <;> cases r <;> first | rfl | exact absurd rfl (h _)

theorem sim_fcmp {sz : Fsize} {r₁ r₂ : Freg} (st : Start A zones rs m s) (h : lower e s.pc (.Pfcmp sz r₁ r₂) = some l) :
    Sim A zones (.Pfcmp sz r₁ r₂) l rs s (Expanded.exec rel ge f (.Pfcmp sz r₁ r₂) rs m) := by
  cases sz
  · have := compare_single_flags rs (st.regs.d r₁) (st.regs.d r₂)
    exact .flags st (Option.some.inj h).symm rfl rfl (compare_single_keeps _ _ _) this.1 fun _ => this.2
  · have := compare_float_flags rs (st.regs.d r₁) (st.regs.d r₂)
    exact .flags st (Option.some.inj h).symm rfl rfl (compare_float_keeps _ _ _) this.1 fun _ => this.2

theorem sim_fcmp0 {sz : Fsize} {r : Freg} (st : Start A zones rs m s) (h : lower e s.pc (.Pfcmp0 sz r) = some l) :
    Sim A zones (.Pfcmp0 sz r) l rs s (Expanded.exec rel ge f (.Pfcmp0 sz r) rs m) := by
  cases sz
  · have := compare_single_flags rs (st.regs.d r) (show Rep A (.Vsingle Float32'.zero) 0 from (by decide : (0 : BitVec 64).setWidth 32 = Float32'.to_bits Float32'.zero))
    exact .flags st (Option.some.inj h).symm rfl rfl (compare_single_keeps _ _ _) this.1 fun _ => this.2
  · have := compare_float_flags rs (st.regs.d r) (show Rep A (.Vfloat Float.zero) 0 from (by decide : (0 : BitVec 64) = Float.to_bits Float.zero))
    exact .flags st (Option.some.inj h).symm rfl rfl (compare_float_keeps _ _ _) this.1 fun _ => this.2

theorem sim_fsel {rd r₁ r₂ : Freg} {c : Testcond} (st : Start A zones rs m s) (hc : CarryOk rs s (.Pfsel rd r₁ r₂ c))
    (h : lower e s.pc (.Pfsel rd r₁ r₂ c) = some l) :
    Sim A zones (.Pfsel rd r₁ r₂ c) l rs s (Expanded.exec rel ge f (.Pfsel rd r₁ r₂ c) rs m) :=
  .d st rd (Option.some.inj h).symm rfl (.select st.regs hc (st.regs.d r₁) (st.regs.d r₂)) rfl (fun _ => rfl)

end LCC.AArch64.Machine
