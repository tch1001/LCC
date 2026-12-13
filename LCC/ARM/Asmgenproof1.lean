/- Straight-line execution lemmas for the ARM Asmgen immediate constructors.
   No assumption is made about initial registers, including their types. -/
import LCC.ARM.AsmEval
import LCC.ARM.Asmgen
import LCC.ARM.ImmediateProof

namespace LCC.ARM.Asmgen

open Asm Asm.Preg Asm.Instruction ShiftOp

def if_preg : Preg → Bool
  | .IR _ | .FR _ => true
  | _ => false

/-- Nonempty execution up to a specified continuation. Each executed
    instruction must actually take a step and advance the PC by one. -/
inductive Straight (cfg : Config) (ge : Symbols) (vp : ValidPtr) :
    Code → Regset → Code → Regset → Prop where
  | one {i k rs rs'} (step : exec_data cfg ge vp i rs = some rs')
      (pc : rs' PC = Val.offset_ptr (rs PC) 1) :
      Straight cfg ge vp (i :: k) rs k rs'
  | cons {i c rs mid k out} (step : exec_data cfg ge vp i rs = some mid)
      (pc : mid PC = Val.offset_ptr (rs PC) 1) (rest : Straight cfg ge vp c mid k out) :
      Straight cfg ge vp (i :: c) rs k out

def Writes (cfg : Config) (ge : Symbols) (vp : ValidPtr) (rs : Regset)
    (k : Code) (r : Ireg) (v : Val) (c : Code) : Prop :=
  ∃ rs', Straight cfg ge vp c rs k rs' ∧ rs' (IR r) = v ∧
    ∀ t, t ≠ IR r → if_preg t = true → rs' t = rs t

variable (cfg : Config) (ge : Symbols) (vp : ValidPtr) (rs : Regset) (k : Code) (r : Ireg)

theorem writes_nf (i : Instruction) (v : Val)
    (e : exec_data cfg ge vp i rs = some (nextinstr_nf (set rs (IR r) v))) :
    Writes cfg ge vp rs k r v (i :: k) := by
  refine ⟨_, .one e rfl, ?_, ?_⟩
  · exact set_same _ _ _
  · intro t ne h
    cases t <;> first | contradiction | exact set_other rs (IR r) v _ ne

theorem writes_plain (i : Instruction) (v : Val)
    (e : exec_data cfg ge vp i rs = some (nextinstr (set rs (IR r) v))) :
    Writes cfg ge vp rs k r v (i :: k) := by
  refine ⟨_, .one e rfl, ?_, ?_⟩
  · exact set_same _ _ _
  · intro t ne h
    cases t <;> first | contradiction | exact set_other rs (IR r) v _ ne

private theorem iterate_aux (op : ShiftOp → Instruction) (g : Int32 → Int32 → Int32)
    (value : Int32 → Val)
    (next : ∀ (rs' : Regset) x n, rs' (IR r) = value x →
      exec_data cfg ge vp (op (SOimm n)) rs' =
        some (nextinstr_nf (set rs' (IR r) (value (g x n)))))
    (l : List Int32) (x : Int32) (i : Instruction)
    (e : exec_data cfg ge vp i rs = some (nextinstr_nf (set rs (IR r) (value x)))) :
    Writes cfg ge vp rs k r (value (l.foldl g x))
      (i :: ((l.map fun n => op (SOimm n)) ++ k)) := by
  induction l generalizing rs i x with
  | nil => exact writes_nf _ _ _ _ _ _ _ _ e
  | cons n l ih =>
    let mid := nextinstr_nf (set rs (IR r) (value x))
    have hm : mid (IR r) = value x := set_same rs _ _
    obtain ⟨out, run, res, keep⟩ := ih mid (g x n) (op (SOimm n)) (next mid x n hm)
    refine ⟨out, .cons e rfl run, res, ?_⟩
    intro t ne h
    rw [keep t ne h]
    cases t <;> first | contradiction | exact set_other rs (IR r) (value x) _ ne

theorem iterate_op_correct (op1 op2 : ShiftOp → Instruction) (g : Int32 → Int32 → Int32)
    (value : Int32 → Val) (n : Int32)
    (fold : (decompose_int cfg n).foldl g I32.zero = n)
    (zero : ∀ x, g I32.zero x = x)
    (first : ∀ i, exec_data cfg ge vp (op1 (SOimm i)) rs =
      some (nextinstr_nf (set rs (IR r) (value i))))
    (next : ∀ (rs' : Regset) x i, rs' (IR r) = value x →
      exec_data cfg ge vp (op2 (SOimm i)) rs' =
        some (nextinstr_nf (set rs' (IR r) (value (g x i))))) :
    Writes cfg ge vp rs k r (value n) (iterate_op op1 op2 (decompose_int cfg n) k) := by
  cases h : decompose_int cfg n with
  | nil => exact False.elim (decompose_int_nonempty cfg n h)
  | cons i l =>
    rw [h, List.foldl_cons, zero] at fold
    rw [← fold]
    exact iterate_aux cfg ge vp rs k r op2 g value next l i _ (first i)

theorem movw_movt (n : Int32) :
    I32.or (I32.and (I32.zero_ext 16 n) 65535) (I32.shl (I32.shru n 16) 16) = n := by
  have mask : I32.and (I32.zero_ext 16 n) 65535 = I32.zero_ext 16 n := by
    rw [I32.zero_ext_and]
    change I32.and (I32.and n 65535) 65535 = I32.and n 65535
    rw [I32.and_assoc, I32.and_idem]
  rw [mask]
  apply I32.same_bits_eq
  intro i hi
  rw [I32.bits_or, I32.bits_zero_ext, I32.bits_shl _ _ _ hi]
  have h16 : (16 : Int32).toNat = 16 := by decide
  rw [h16]
  split
  · simp
  · rw [I32.bits_shru _ _ _ (by omega), h16, Nat.sub_add_cancel (by omega), if_pos hi]
    simp

theorem loadimm_word_correct (n : Int32) :
    Writes cfg ge vp rs k r (Vint n) (loadimm_word r n k) := by
  unfold loadimm_word
  dsimp only
  split
  · exact writes_plain cfg ge vp rs k r _ _ rfl
  · let lo := Vint (I32.zero_ext 16 n)
    let mid := nextinstr (set rs (IR r) lo)
    have e : exec_data cfg ge vp (.Pmovt r (I32.shru n 16)) mid =
        some (nextinstr (set mid (IR r) (Vint n))) := by
      change some (nextinstr (set mid (IR r) (Val.or
        (Val.and (mid (IR r)) (Vint 65535)) (Vint (I32.shl (I32.shru n 16) 16))))) = _
      rw [show mid (IR r) = lo from set_same _ _ _]
      simp only [lo, Val.and, Val.or, movw_movt]
    obtain ⟨out, run, res, keep⟩ := writes_plain cfg ge vp mid k r _ _ e
    refine ⟨out, .cons rfl rfl run, res, ?_⟩
    intro t ne h
    rw [keep t ne h]
    cases t <;> first | contradiction | exact set_other rs (IR r) lo _ ne

private theorem or_zero_left (i : Int32) : I32.or I32.zero i = i := BitVec.zero_or
private theorem xor_zero_left (i : Int32) : I32.xor I32.zero i = i := BitVec.zero_xor

theorem loadimm_correct (n : Int32) :
    Writes cfg ge vp rs k r (Vint n) (loadimm cfg r n k) := by
  unfold loadimm
  dsimp only
  split
  · exact writes_nf cfg ge vp rs k r _ _ rfl
  split
  · apply writes_nf
    change some (nextinstr_nf (set rs (IR r) (Vint (I32.not (I32.not n))))) = _
    rw [I32.not_involutive]
  split
  · exact loadimm_word_correct cfg ge vp rs k r n
  split
  · apply iterate_op_correct cfg ge vp rs k r _ _ I32.or Vint n
      ((decompose_int_or _ _ _).trans (or_zero_left _)) or_zero_left (fun _ => rfl)
    intro s x i h
    change some (nextinstr_nf (set s (IR r) (Val.or (s (IR r)) (Vint i)))) = _
    rw [h]
    rfl
  · have e := iterate_op_correct cfg ge vp rs k r (Pmvn r) (Pbic r r) I32.or
      (fun x => Vint (I32.not x)) (I32.not n)
      ((decompose_int_or _ _ _).trans (or_zero_left _)) or_zero_left (fun _ => rfl)
    refine (show Vint (I32.not (I32.not n)) = Vint n from congrArg Vint (I32.not_involutive n)) ▸ ?_
    apply e
    intro s x i h
    change some (nextinstr_nf (set s (IR r) (Val.and (s (IR r)) (Vint (I32.not i))))) = _
    rw [h, I32.not_or_and_not]
    rfl

theorem addimm_correct (a : Ireg) (n : Int32) :
    Writes cfg ge vp rs k r (Val.add (rs (IR a)) (Vint n)) (addimm cfg r a n k) := by
  unfold addimm
  split
  · apply writes_nf
    change some (nextinstr_nf (set rs (IR r) (Val.sub (rs (IR a)) (Vint (I32.neg n))))) = _
    rw [Val.sub_add_neg, I32.neg_involutive]
  dsimp only
  split
  · apply iterate_op_correct cfg ge vp rs k r _ _ I32.add
      (fun i => Val.add (rs (IR a)) (Vint i)) n
      ((decompose_int_add _ _ _).trans (I32.add_zero_l _)) I32.add_zero_l (fun _ => rfl)
    intro s x i h
    change some (nextinstr_nf (set s (IR r) (Val.add (s (IR r)) (Vint i)))) = _
    rw [h, Val.add_int_assoc]
  · have e := iterate_op_correct cfg ge vp rs k r (Psub r a) (Psub r r) I32.add
      (fun i => Val.sub (rs (IR a)) (Vint i)) (I32.neg n)
      ((decompose_int_add _ _ _).trans (I32.add_zero_l _)) I32.add_zero_l (fun _ => rfl)
    have eq : Val.sub (rs (IR a)) (Vint (I32.neg n)) = Val.add (rs (IR a)) (Vint n) := by
      rw [Val.sub_add_neg, I32.neg_involutive]
    rw [← eq]
    apply e
    intro s x i h
    change some (nextinstr_nf (set s (IR r) (Val.sub (s (IR r)) (Vint i)))) = _
    rw [h, Val.sub_int_assoc]

theorem rsubimm_correct (a : Ireg) (n : Int32) :
    Writes cfg ge vp rs k r (Val.sub (Vint n) (rs (IR a))) (rsubimm cfg r a n k) := by
  apply iterate_op_correct cfg ge vp rs k r _ _ I32.add
    (fun i => Val.sub (Vint i) (rs (IR a))) n
    ((decompose_int_add _ _ _).trans (I32.add_zero_l _)) I32.add_zero_l (fun _ => rfl)
  intro s x i h
  change some (nextinstr_nf (set s (IR r) (Val.add (s (IR r)) (Vint i)))) = _
  rw [h]
  cases rs (IR a) <;> simp [Val.sub, Val.add, I32.sub_add_l]

theorem orimm_correct (a : Ireg) (n : Int32) :
    Writes cfg ge vp rs k r (Val.or (rs (IR a)) (Vint n)) (orimm cfg r a n k) := by
  apply iterate_op_correct cfg ge vp rs k r _ _ I32.or
    (fun i => Val.or (rs (IR a)) (Vint i)) n
    ((decompose_int_or _ _ _).trans (or_zero_left _)) or_zero_left (fun _ => rfl)
  intro s x i h
  change some (nextinstr_nf (set s (IR r) (Val.or (s (IR r)) (Vint i)))) = _
  rw [h]
  cases rs (IR a) <;> simp [Val.or, I32.or_assoc]

theorem xorimm_correct (a : Ireg) (n : Int32) :
    Writes cfg ge vp rs k r (Val.xor (rs (IR a)) (Vint n)) (xorimm cfg r a n k) := by
  apply iterate_op_correct cfg ge vp rs k r _ _ I32.xor
    (fun i => Val.xor (rs (IR a)) (Vint i)) n
    ((decompose_int_xor _ _ _).trans (xor_zero_left _)) xor_zero_left (fun _ => rfl)
  intro s x i h
  change some (nextinstr_nf (set s (IR r) (Val.xor (s (IR r)) (Vint i)))) = _
  rw [h]
  cases rs (IR a) <;> simp [Val.xor, I32.xor_assoc]

theorem andimm_correct (a : Ireg) (n : Int32) :
    Writes cfg ge vp rs k r (Val.and (rs (IR a)) (Vint n)) (andimm cfg r a n k) := by
  unfold andimm
  split
  · exact writes_nf cfg ge vp rs k r _ _ rfl
  · have e := iterate_op_correct cfg ge vp rs k r (Pbic r a) (Pbic r r) I32.or
      (fun i => Val.and (rs (IR a)) (Vint (I32.not i))) (I32.not n)
      ((decompose_int_or _ _ _).trans (or_zero_left _)) or_zero_left (fun _ => rfl)
    have eq := congrArg (fun i => Val.and (rs (IR a)) (Vint i)) (I32.not_involutive n)
    refine eq ▸ ?_
    apply e
    intro s x i h
    change some (nextinstr_nf (set s (IR r) (Val.and (s (IR r)) (Vint (I32.not i))))) = _
    rw [h]
    cases rs (IR a) <;> simp [Val.and, I32.and_assoc, I32.not_or_and_not]

theorem transl_shift_correct (s : Shift) (r : Ireg) :
    eval_shift_op (transl_shift s r) rs = eval_shift s (rs (IR r)) := by cases s <;> rfl

theorem float_cmp_correct (cmp : Comparison) (ord : Option Ordering) :
    eval_testcond (cond_for_float_cmp cmp) (compare_order rs ord) = some (cmpOfComparison cmp ord) ∧
    eval_testcond (cond_for_float_not_cmp cmp) (compare_order rs ord) =
      some (!(cmpOfComparison cmp ord)) := by
  cases ord with
  | none => cases cmp <;> exact ⟨rfl,rfl⟩
  | some ord => cases ord <;> cases cmp <;> exact ⟨rfl,rfl⟩

end LCC.ARM.Asmgen
