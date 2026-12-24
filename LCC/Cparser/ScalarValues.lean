/-
  CompCert's operators on integer values: results have the type that
  Ctyping computes, and neither memory nor composite definitions matter.
  This is what allows ScalarSemantics to run without a memory.
-/
import LCC.Cparser.ScalarShape

namespace LCC.Cparser.CSemantics.Scalars
open Ctypes Cop

/-- `v` is a value of the integer type `t`, in the range of `t`. -/
inductive Num : Val → Ctypes.type → Prop
  | int {n : Int32} {sz : intsize} {sg : signedness} {a : attr} :
      cast_int_int sz sg n = n → Num (.Vint n) (.Tint sz sg a)
  | long {n : Int64} {sg : signedness} {a : attr} : Num (.Vlong n) (.Tlong sg a)

/-- The integer types. -/
inductive IntType : Ctypes.type → Prop
  | int (sz sg a) : IntType (.Tint sz sg a)
  | long (sg a) : IntType (.Tlong sg a)

theorem kindType_int (k : C.ikind) : IntType (kindType k) := by
  cases k <;> first | exact .int _ _ _ | exact .long _ _

theorem ctype_int {t : C.typ} {u : Ctypes.type} (h : ctype t = some u) : IntType u := by
  unfold ctype at h
  split at h <;> cases h
  exact kindType_int _

theorem Num.type {v : Val} {t : Ctypes.type} (h : Num v t) : IntType t := by
  cases h <;> constructor

theorem Num.casted {v : Val} {t : Ctypes.type} (h : Num v t) : val_casted v t := by
  cases h <;> constructor; assumption

theorem Num.word {n : Int32} {sg : signedness} {a : attr} : Num (.Vint n) (.Tint .I32 sg a) :=
  .int rfl

theorem Num.bool (b : Bool) {a : attr} : Num (Val.of_bool b) (.Tint .I32 .Signed a) := by
  cases b <;> exact .word

/-- A conversion between integer types always succeeds. -/
theorem cast_num {v : Val} {t u : Ctypes.type} (h : Num v t) (hu : IntType u) :
    ∃ w, Num w u ∧ ∀ m, sem_cast v t u m = some w := by
  cases h with
  | @int n sz sg a hn =>
    cases hu with
    | long => exact ⟨_, .long, fun _ => rfl⟩
    | int sz' sg' =>
      refine ⟨.Vint (cast_int_int sz' sg' n), .int (cast_int_int_idem ..), fun m => ?_⟩
      cases sz' <;> rfl
  | @long n sg a =>
    cases hu with
    | long => exact ⟨_, .long, fun _ => rfl⟩
    | int sz' sg' =>
      cases sz'
      case IBool =>
        refine ⟨_, ?_, fun m => rfl⟩
        refine .int ?_
        split <;> simp [cast_int_int, I32.eq] <;> decide
      all_goals exact ⟨_, .int (cast_int_int_idem ..), fun _ => rfl⟩

theorem truth_num {v : Val} {t : Ctypes.type} (h : Num v t) : ∃ b, ∀ m, bool_val v t m = some b := by
  cases h with
  | @int n sz sg a => exact ⟨_, fun _ => by cases sz <;> rfl⟩
  | long => exact ⟨_, fun _ => rfl⟩

/-! ## Binary operators -/

/-- Integer operands meet at one of the two widths. -/
theorem binarith_num {v w : Val} {t u : Ctypes.type} (hv : Num v t) (hw : Num w u) :
    (∃ sg n₁ n₂, classify_binarith t u = .bin_case_i sg ∧
      ∀ si sl sf ss m, sem_binarith si sl sf ss v t w u m = si sg n₁ n₂) ∨
    (∃ sg n₁ n₂, classify_binarith t u = .bin_case_l sg ∧
      ∀ si sl sf ss m, sem_binarith si sl sf ss v t w u m = sl sg n₁ n₂) := by
  have key : (∃ sg, classify_binarith t u = .bin_case_i sg) ∨
      ∃ sg, classify_binarith t u = .bin_case_l sg := by
    cases hv.type with
    | int sz sg a =>
      cases hw.type with
      | int sz' sg' a' => left; cases sz <;> cases sg <;> cases sz' <;> cases sg' <;> exact ⟨_, rfl⟩
      | long sg' a' => right; cases sz <;> cases sg <;> exact ⟨_, rfl⟩
    | long sg a =>
      cases hw.type with
      | int sz' sg' a' => right; cases sg <;> exact ⟨_, rfl⟩
      | long sg' a' => right; cases sg <;> cases sg' <;> exact ⟨_, rfl⟩
  rcases key with ⟨sg, hc⟩ | ⟨sg, hc⟩
  · left
    obtain ⟨x, hx, ex⟩ := cast_num hv (.int .I32 sg noattr)
    obtain ⟨y, hy, ey⟩ := cast_num hw (.int .I32 sg noattr)
    cases hx with | @int n₁ => cases hy with | @int n₂ =>
    refine ⟨sg, n₁, n₂, hc, fun si sl sf ss m => ?_⟩
    simp only [sem_binarith, hc, binarith_type, ex, ey]
    rfl
  · right
    obtain ⟨x, hx, ex⟩ := cast_num hv (.long sg noattr)
    obtain ⟨y, hy, ey⟩ := cast_num hw (.long sg noattr)
    cases hx with | @long n₁ => cases hy with | @long n₂ =>
    refine ⟨sg, n₁, n₂, hc, fun si sl sf ss m => ?_⟩
    simp only [sem_binarith, hc, binarith_type, ex, ey]
    rfl

theorem add_num {t u : Ctypes.type} (ht : IntType t) (hu : IntType u) :
    classify_add t u = .add_default := by
  cases ht with
  | int sz => cases sz <;> cases hu <;> first | rfl | (rename_i sz _ _; cases sz <;> rfl)
  | long => cases hu <;> first | rfl | (rename_i sz _ _; cases sz <;> rfl)

theorem sub_num {t u : Ctypes.type} (ht : IntType t) (hu : IntType u) :
    classify_sub t u = .sub_default := by
  cases ht with
  | int sz => cases sz <;> cases hu <;> first | rfl | (rename_i sz _ _; cases sz <;> rfl)
  | long => cases hu <;> first | rfl | (rename_i sz _ _; cases sz <;> rfl)

theorem cmp_num {t u : Ctypes.type} (ht : IntType t) (hu : IntType u) :
    classify_cmp t u = .cmp_default := by
  cases ht with
  | int sz => cases sz <;> cases hu <;> first | rfl | (rename_i sz _ _; cases sz <;> rfl)
  | long => cases hu <;> first | rfl | (rename_i sz _ _; cases sz <;> rfl)

/-- The result of an operator: independent of its context, and in the
    type that Ctyping computes. -/
structure Sound (op : binary_operation) (v : Val) (t : Ctypes.type) (w : Val) (u : Ctypes.type) :
    Prop where
  stable : ∀ ce ce' m m',
    sem_binary_operation ce op v t w u m = sem_binary_operation ce' op v t w u m'
  typed : ∀ ce m r ty, sem_binary_operation ce op v t w u m = some r →
    Ctyping.type_binop op t u = .ok ty → Num r ty

private theorem arith_sound {op : binary_operation} {v w : Val} {t u : Ctypes.type}
    (hv : Num v t) (hw : Num w u)
    {si : signedness → Int32 → Int32 → Option Val} {sl : signedness → Int64 → Int64 → Option Val}
    {sf : Float → Float → Option Val} {ss : Float32' → Float32' → Option Val}
    (he : ∀ ce m, sem_binary_operation ce op v t w u m = sem_binarith si sl sf ss v t w u m)
    (hi : ∀ sg n₁ n₂ r ty, classify_binarith t u = .bin_case_i sg → si sg n₁ n₂ = some r →
      Ctyping.type_binop op t u = .ok ty → Num r ty)
    (hl : ∀ sg n₁ n₂ r ty, classify_binarith t u = .bin_case_l sg → sl sg n₁ n₂ = some r →
      Ctyping.type_binop op t u = .ok ty → Num r ty) : Sound op v t w u := by
  rcases binarith_num hv hw with ⟨sg, n₁, n₂, hc, h⟩ | ⟨sg, n₁, n₂, hc, h⟩
  · exact ⟨fun _ _ _ _ => by rw [he, he, h, h],
      fun _ _ r ty hr ht => by rw [he, h] at hr; exact hi sg n₁ n₂ r ty hc hr ht⟩
  · exact ⟨fun _ _ _ _ => by rw [he, he, h, h],
      fun _ _ r ty hr ht => by rw [he, h] at hr; exact hl sg n₁ n₂ r ty hc hr ht⟩

private theorem words {r : Val} {sg : signedness} {n : Int32} (h : some (Val.Vint n) = some r) :
    Num r (.Tint .I32 sg noattr) := by cases h; exact .word

private theorem longs {r : Val} {sg : signedness} {n : Int64} (h : some (Val.Vlong n) = some r) :
    Num r (.Tlong sg noattr) := by cases h; exact .long

private theorem ok_inj {t u : Ctypes.type} (h : (Res.ok t : Res Ctypes.type) = .ok u) : t = u :=
  Res.ok.inj h

private theorem compare_sound {op : binary_operation} {c : Comparison} {v w : Val}
    {t u : Ctypes.type} (hv : Num v t) (hw : Num w u)
    (he : ∀ ce m, sem_binary_operation ce op v t w u m = sem_cmp c v t w u m)
    (hy : ∃ msg, Ctyping.type_binop op t u = Ctyping.comparison_type t u msg) :
    Sound op v t w u := by
  obtain ⟨msg, hy⟩ := hy
  have hd := cmp_num hv.type hw.type
  apply arith_sound hv hw
  · intro ce m; simp only [he, sem_cmp, hd]; rfl
  all_goals
    intro sg n₁ n₂ r ty hc hr ht
    simp only [hy, Ctyping.comparison_type, hd, hc] at ht
    cases ok_inj ht
    cases hr
    exact .bool _

private theorem shift_sound {op : binary_operation} {v w : Val} {t u : Ctypes.type}
    (hv : Num v t) (hw : Num w u) {si : signedness → Int32 → Int32 → Int32}
    {sl : signedness → Int64 → Int64 → Int64}
    (he : ∀ ce m, sem_binary_operation ce op v t w u m = sem_shift si sl v t w u)
    (hy : ∃ msg, Ctyping.type_binop op t u = Ctyping.shift_op_type t u msg) :
    Sound op v t w u := by
  obtain ⟨msg, hy⟩ := hy
  refine ⟨fun _ _ _ _ => by rw [he, he], fun ce m r ty hr ht => ?_⟩
  rw [he] at hr
  rw [hy] at ht
  unfold sem_shift at hr
  unfold Ctyping.shift_op_type at ht
  split at hr <;> rename_i hc <;> simp only [hc] at ht <;>
    first
      | contradiction
      | (cases ok_inj ht
         split at hr <;> try contradiction
         split at hr <;> first | contradiction | exact words hr | exact longs hr)

/-- Every binary operator of C on integer operands. -/
theorem binary_sound (op : binary_operation) {v w : Val} {t u : Ctypes.type}
    (hv : Num v t) (hw : Num w u) : Sound op v t w u := by
  have ht := hv.type
  have hu := hw.type
  cases op
  case Oadd =>
    apply arith_sound hv hw
    · intro ce m; simp only [sem_binary_operation, sem_add, add_num ht hu]; rfl
    all_goals
      intro sg n₁ n₂ r ty hc hr hy
      simp only [Ctyping.type_binop, add_num ht hu, Ctyping.binarith_type, hc] at hy
      cases ok_inj hy
      first | exact words hr | exact longs hr
  case Osub =>
    apply arith_sound hv hw
    · intro ce m; simp only [sem_binary_operation, sem_sub, sub_num ht hu]; rfl
    all_goals
      intro sg n₁ n₂ r ty hc hr hy
      simp only [Ctyping.type_binop, sub_num ht hu, Ctyping.binarith_type, hc] at hy
      cases ok_inj hy
      first | exact words hr | exact longs hr
  case Oshl => exact shift_sound hv hw (fun _ _ => rfl) ⟨_, rfl⟩
  case Oshr => exact shift_sound hv hw (fun _ _ => rfl) ⟨_, rfl⟩
  case Oeq => exact compare_sound hv hw (fun _ _ => rfl) ⟨_, rfl⟩
  case One => exact compare_sound hv hw (fun _ _ => rfl) ⟨_, rfl⟩
  case Olt => exact compare_sound hv hw (fun _ _ => rfl) ⟨_, rfl⟩
  case Ogt => exact compare_sound hv hw (fun _ _ => rfl) ⟨_, rfl⟩
  case Ole => exact compare_sound hv hw (fun _ _ => rfl) ⟨_, rfl⟩
  case Oge => exact compare_sound hv hw (fun _ _ => rfl) ⟨_, rfl⟩
  all_goals
    apply arith_sound hv hw
    · intro ce m
      simp only [sem_binary_operation, sem_mul, sem_div, sem_mod, sem_and, sem_or, sem_xor]
      rfl
    all_goals
      intro sg n₁ n₂ r ty hc hr hy
      simp only [Ctyping.type_binop, Ctyping.binarith_type, Ctyping.binarith_int_type, hc] at hy
      cases ok_inj hy
      first
        | exact words hr | exact longs hr
        | (cases sg <;> dsimp only at hr <;> split at hr <;>
            first | contradiction | exact words hr | exact longs hr)

/-! ## Unary operators -/

theorem unary_sound (op : unary_operation) (ho : op ≠ .Oabsfloat) {v : Val} {t : Ctypes.type}
    (hv : Num v t) : ∃ r, (∀ m, sem_unary_operation op v t m = some r) ∧
      ∀ ty, Ctyping.type_unop op t = .ok ty → Num r ty := by
  cases op
  case Oabsfloat => contradiction
  case Onotbool =>
    obtain ⟨b, hb⟩ := truth_num hv
    refine ⟨Val.of_bool (!b), fun m => by simp only [sem_unary_operation, sem_notbool, hb]; rfl, ?_⟩
    intro ty hy
    simp only [Ctyping.type_unop] at hy
    split at hy
    · contradiction
    · cases ok_inj hy; exact .bool _
  all_goals
    cases hv with
    | @int n sz sg a =>
      cases sz <;> cases sg <;>
        exact ⟨_, fun _ => rfl, fun ty hy => by cases ok_inj hy; exact .word⟩
    | long => exact ⟨_, fun _ => rfl, fun ty hy => by cases ok_inj hy; exact .long⟩

end LCC.Cparser.CSemantics.Scalars
