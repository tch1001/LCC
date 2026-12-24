/-
  Asmgen translates every Mach instruction to plain instructions in front of
  the rest, apart from calls, returns and labels.
-/
import LCC.X86.AsmexpandProof.Static.Code

namespace LCC.AsmexpandProof.Static
open Asm Asmgen

/-- A successful translation puts plain instructions in front of `k`. -/
def Adds (k : code) (r : Res code) : Prop := ∀ c, r = .ok c → ∃ p, c = p ++ k ∧ ∀ i ∈ p, plain i = true

namespace Adds
variable {A : Type} {k : code}

theorem refl (k : code) : Adds k (.ok k) := fun _ h => ⟨[], (Res.ok.inj h).symm, fun _ h => nomatch h⟩

theorem error {e : Errmsg} : Adds k (.error e) := fun _ h => nomatch h

theorem cons {i : Instruction} {c : code} (hi : plain i = true) (h : Adds k (.ok c)) : Adds k (.ok (i :: c)) := by
  intro d e
  cases e
  obtain ⟨p, rfl, hp⟩ := h c rfl
  refine ⟨i :: p, rfl, fun j hj => ?_⟩
  cases hj with
  | head => exact hi
  | tail _ hj => exact hp j hj

theorem one {i : Instruction} (hi : plain i = true) : Adds k (.ok (i :: k)) := .cons hi (.refl k)

theorem bind {r : Res A} {f : A → Res code} (h : ∀ a, r = .ok a → Adds k (f a)) : Adds k (r >>= f) := by
  cases r with
  | ok a => exact h a rfl
  | error e => exact .error

theorem trans {k₁ : code} {r : Res code} (h : Adds k₁ r) (h₁ : Adds k (.ok k₁)) : Adds k r := by
  intro c e
  obtain ⟨p, rfl, hp⟩ := h c e
  obtain ⟨q, rfl, hq⟩ := h₁ _ rfl
  exact ⟨p ++ q, (List.append_assoc _ _ _).symm, fun i hi => (List.mem_append.mp hi).elim (hp i) (hq i)⟩

theorem ite {c : Prop} [Decidable c] {r r' : Res code} (h : Adds k r) (h' : Adds k r') :
    Adds k (if c then r else r') := by
  split
  · exact h
  · exact h'

theorem assert {c : Prop} [Decidable c] {r : Res code} (h : Adds k r) :
    Adds k (if c then r else Res.assertionFailed) := .ite h .error

theorem res1 {r : Res A} {f : A → Instruction} (h : ∀ a, plain (f a) = true) :
    Adds k (r >>= fun a => .ok (f a :: k)) := .bind fun a _ => .one (h a)

theorem res2 {B : Type} {r : Res A} {s : Res B} {f : A → B → Instruction} (h : ∀ a b, plain (f a b) = true) :
    Adds k (r >>= fun a => s >>= fun b => .ok (f a b :: k)) := .bind fun a _ => .bind fun b _ => .one (h a b)

end Adds

variable (k : code)

theorem adds_mov (rd rs : preg) : Adds k (mk_mov rd rs k) := by
  unfold mk_mov
  split <;> first | exact .one rfl | exact .error

theorem adds_shrximm (n : Int32) : Adds k (mk_shrximm n k) :=
  .cons rfl (.cons rfl (.cons rfl (.one rfl)))

theorem adds_shrxlimm (n : Int32) : Adds k (mk_shrxlimm n k) := by
  unfold mk_shrxlimm
  split
  · exact .one rfl
  · exact .cons rfl (.cons rfl (.cons rfl (.one rfl)))

theorem adds_intconv {mk : ireg → ireg → Instruction} (h : ∀ a b, plain (mk a b) = true) (rd rs : ireg) :
    Adds k (mk_intconv mk rd rs k) := by
  unfold mk_intconv
  split
  · exact .one (h _ _)
  · exact .cons rfl (.one (h _ _))

theorem adds_storebyte (a : addrmode) (r : ireg) : Adds k (mk_storebyte a r k) := .one rfl

theorem adds_loadind (b : ireg) (o : Ptrofs) (ty : Typ) (dst : mreg) : Adds k (loadind b o ty dst k) := by
  unfold loadind
  dsimp only
  split <;> first | exact .one rfl | exact .error | (split <;> first | exact .one rfl | exact .error)

theorem adds_storeind (src : mreg) (b : ireg) (o : Ptrofs) (ty : Typ) : Adds k (storeind src b o ty k) := by
  unfold storeind
  dsimp only
  split <;> first | exact .one rfl | exact .error | (split <;> first | exact .one rfl | exact .error)

theorem adds_cond (c : Condition) (args : List mreg) : Adds k (transl_cond c args k) := by
  unfold transl_cond
  split
  all_goals first
    | exact .error
    | exact .res2 fun _ _ => rfl
    | exact .res1 fun _ => rfl
    | (refine .res1 fun _ => ?_; split <;> rfl)
    | (refine .res2 fun _ _ => ?_; unfold floatcomp; split <;> rfl)
    | (refine .res2 fun _ _ => ?_; unfold floatcomp32; split <;> rfl)

theorem adds_setcc_base (c : extcond) (rd : ireg) : Adds k (.ok (mk_setcc_base c rd k)) := by
  unfold mk_setcc_base
  split
  · exact .one rfl
  all_goals
    split <;> exact .cons rfl (.cons rfl (.one rfl))

theorem adds_setcc (c : extcond) (rd : ireg) : Adds k (.ok (mk_setcc c rd k)) := by
  unfold mk_setcc
  split
  · exact adds_setcc_base k c rd
  · exact .trans (adds_setcc_base _ c _) (.one rfl)

theorem adds_jcc (c : extcond) (l : label) : Adds k (.ok (mk_jcc c l k)) := by
  unfold mk_jcc
  split
  · exact .one rfl
  · exact .one rfl
  · exact .cons rfl (.one rfl)

theorem adds_sel (c : Condition) (args : List mreg) (rd r : ireg) : Adds k (transl_sel c args rd r k) := by
  unfold transl_sel
  split
  · exact .one rfl
  · refine .bind fun k₁ h => .trans (adds_cond k₁ c args) ?_
    rw [← h]
    unfold mk_sel
    split
    · exact .one rfl
    · exact .cons rfl (.one rfl)
    · exact .error

/-- One step of the case analysis on operations. -/
local macro "adds_case" : tactic => `(tactic| first
  | exact .error
  | exact .one rfl
  | exact .res1 fun _ => rfl
  | exact .res2 fun _ _ => rfl
  | exact .assert (.res1 fun _ => rfl)
  | exact .assert (.res2 fun _ _ => rfl)
  | exact .assert (.assert (.res1 fun _ => rfl))
  | exact .assert (.assert (.assert (.cons rfl (.one rfl))))
  | exact .assert (.assert (adds_shrximm _ _))
  | exact .assert (.assert (adds_shrxlimm _ _))
  | exact adds_mov _ _ _
  | exact .bind fun _ _ => .bind fun _ _ => adds_intconv _ (fun _ _ => rfl) _ _
  | (refine .res1 fun _ => ?_; split <;> rfl)
  | (refine .bind fun _ _ => .bind fun _ _ => ?_
     split
     · exact .one rfl
     · exact .cons rfl (.one rfl)))

theorem adds_op (op : Operation) (args : List mreg) (res : mreg) : Adds k (transl_op op args res k) := by
  match args with
  | [] =>
    cases op
    case Ocmp c => exact .bind fun _ _ => .trans (adds_cond _ c _) (adds_setcc k _ _)
    all_goals adds_case
  | [a] =>
    cases op
    case Ocmp c => exact .bind fun _ _ => .trans (adds_cond _ c _) (adds_setcc k _ _)
    all_goals adds_case
  | [a, b] =>
    cases op
    case Ocmp c => exact .bind fun _ _ => .trans (adds_cond _ c _) (adds_setcc k _ _)
    case Osel c _ => exact .assert (.bind fun _ _ => .bind fun _ _ => adds_sel k c _ _ _)
    all_goals adds_case
  | a :: b :: c :: rest =>
    cases op
    case Ocmp c => exact .bind fun _ _ => .trans (adds_cond _ c _) (adds_setcc k _ _)
    case Osel c _ => exact .assert (.bind fun _ _ => .bind fun _ _ => adds_sel k c _ _ _)
    all_goals adds_case

theorem adds_load (chunk : MemoryChunk) (a : Addressing) (args : List mreg) (dst : mreg) :
    Adds k (transl_load chunk a args dst k) := by
  refine .bind fun _ _ => ?_
  split <;> first | exact .res1 fun _ => rfl | exact .error

theorem adds_store (chunk : MemoryChunk) (a : Addressing) (args : List mreg) (src : mreg) :
    Adds k (transl_store chunk a args src k) := by
  refine .bind fun _ _ => ?_
  split <;> first | exact .res1 fun _ => rfl | exact .error | exact .bind fun _ _ => adds_storebyte _ _ _

end LCC.AsmexpandProof.Static
