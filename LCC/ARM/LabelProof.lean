/- Label and suffix preservation for ARM code generation. -/
import LCC.ARM.CallProof

namespace LCC.ARM.Asmgen

open Asm Asm.Ireg Asm.Instruction Asm.ShiftOp

def isLabel : Asm.Instruction → Bool
  | .Plabel _ => true
  | _ => false

inductive NoLabel (k : Code) : Code → Prop where
  | refl : NoLabel k k
  | cons {i tc} (hi : isLabel i = false) (h : NoLabel k tc) : NoLabel k (i :: tc)

variable {k tc c : Code} {cfg : Config}

theorem NoLabel.trans (h : NoLabel k tc) (g : NoLabel tc c) : NoLabel k c := by
  induction g with
  | refl => exact h
  | cons hi _ ih => exact .cons hi ih

theorem NoLabel.suffix (h : NoLabel k tc) : k <:+ tc := by
  induction h with
  | refl => exact ⟨[], rfl⟩
  | @cons i _ _ _ ih =>
    obtain ⟨pre,hpre⟩ := ih
    exact ⟨i :: pre, by simp [hpre]⟩

theorem nolabel_iterate {op1 op2 : ShiftOp → Asm.Instruction} {l : List Int32}
    (hi : ∀ s, isLabel (op1 s) = false) (hj : ∀ s, isLabel (op2 s) = false) :
    NoLabel k (iterate_op op1 op2 l k) := by
  cases l with
  | nil => exact .cons (hi _) .refl
  | cons n ns =>
    apply NoLabel.cons (hi _)
    induction ns with
    | nil => exact .refl
    | cons _ _ ih => exact .cons (hj _) ih

theorem nolabel_loadimm {d n} : NoLabel k (loadimm cfg d n k) := by
  unfold loadimm loadimm_word
  dsimp only
  repeat' first | split | apply NoLabel.refl | apply NoLabel.cons rfl |
    exact nolabel_iterate (fun _ => rfl) (fun _ => rfl)

theorem nolabel_addimm {d x n} : NoLabel k (addimm cfg d x n k) := by
  unfold addimm
  split
  · exact .cons rfl .refl
  dsimp only
  split <;> exact nolabel_iterate (fun _ => rfl) (fun _ => rfl)

theorem nolabel_indexed {op imm b n}
    (hi : ∀ base d, isLabel (op base d) = false) :
    NoLabel k (indexed_memory_access cfg op imm b n k) := by
  unfold indexed_memory_access
  dsimp only
  split
  · exact .cons (hi ..) .refl
  · exact (NoLabel.cons (hi ..) .refl).trans nolabel_addimm

theorem nolabel_loadind_int {base n dst} :
    NoLabel k (loadind_int cfg base n dst k) :=
  nolabel_indexed (fun _ _ => rfl)

theorem nolabel_save_lr {n} : NoLabel k (save_lr cfg n k) := by
  unfold save_lr
  dsimp only
  split
  · exact .cons rfl .refl
  · exact (NoLabel.cons rfl .refl).trans nolabel_addimm

def Emits (k : Code) (res : Res Code) : Prop := ∀ c, res = .ok c → NoLabel k c

theorem Emits.ok {out} (h : NoLabel k out) : Emits k (.ok out) := by
  intro c e; cases e; exact h

theorem Emits.error {msg} : Emits k (.error msg) := by intro c e; contradiction

theorem Emits.bind {A : Type} {x : Res A} {f : A → Res Code}
    (h : ∀ a, Emits k (f a)) : Emits k (x >>= f) := by
  intro c e
  obtain ⟨a, _, hc⟩ := Res.bind_inversion e
  exact h a _ hc

theorem Emits.trans {res} (h : NoLabel k tc) (g : Emits tc res) : Emits k res := by
  intro c e; exact h.trans (g c e)

theorem nolabel_cond {cond args} : Emits k (transl_cond cfg cond args k) := by
  unfold transl_cond
  split <;> repeat' first
    | exact Emits.error
    | refine Emits.ok ?_
    | (refine Emits.bind ?_; intro)
    | apply NoLabel.refl
    | apply NoLabel.cons rfl
    | exact (NoLabel.cons rfl .refl).trans nolabel_loadimm
    | (split)

set_option maxHeartbeats 2000000 in
theorem nolabel_op {op args r} : Emits k (transl_op cfg op args r k) := by
  unfold transl_op
  split <;> repeat' first
    | exact Emits.error
    | refine Emits.ok ?_
    | (refine Emits.bind ?_; intro)
    | apply NoLabel.refl
    | apply NoLabel.cons rfl
    | exact nolabel_loadimm
    | exact nolabel_addimm
    | exact nolabel_iterate (fun _ => rfl) (fun _ => rfl)
    | exact (Emits.trans (.cons rfl .refl) nolabel_cond)
    | unfold andimm
    | unfold transl_div
    | (split)

end LCC.ARM.Asmgen
