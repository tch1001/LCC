/-
  Reduction inside an expression. Any subexpression in an evaluation
  position has a meaning by the rules of C2CObjectExpr. After a step that
  respects it, whatever the position, the whole expression has the same
  value and leaves the same cells.
-/
import LCC.Cfrontend.C2CObjectExpr

namespace LCC.Cfrontend.C2CProof.Objects
open Csem Ctypes Csyntax Cop

mutual
/-- Reductions left to perform in this activation, not counting the
    bodies of the called functions. -/
def rank : expr → Nat
  | .Eval .. | .Eloc .. => 0
  | .Evalof a _ | .Eunop _ a _ | .Ecast a _ | .Eparen a _ _ | .Ederef a _ | .Efield a _ _
  | .Eaddrof a _ => rank a + 1
  | .Ebinop _ a b _ | .Ecomma a b _ | .Eassign a b _ => rank a + rank b + 1
  | .Eseqand a b _ | .Eseqor a b _ => rank a + rank b + 2
  | .Eassignop _ a b _ _ => rank a + rank b + 3
  | .Epostincr _ a _ => rank a + 4
  | .Econdition a b c _ => rank a + rank b + rank c + 2
  | .Ecall a el _ => rank a + rankArgs el + 1
  | _ => 1

def rankArgs : exprlist → Nat
  | .Enil => 0
  | .Econs a el => rank a + rankArgs el
end

/-- The footprint after a step. The step changes only what the expression
    may write, and `Q` is the part that has been written for good: blocks
    that did not exist before. A slot that the expression only updates as a
    whole is moved by the step. -/
structure Step (S : Site) (σ σ₁ : Cells) (X W X₁ W₁ Q : Foot) (R R₁ : Slots) : Prop where
  same : ∀ b o, ¬ W b o → σ₁ b o = σ b o
  reads : ∀ b o, X₁ b o → X b o
  writes : ∀ b o, W₁ b o → W b o
  gone : ∀ b o, Q b o → o = S.mark ∧ W b o ∧ ¬ W₁ b o
  slots : ∀ r, R₁ r → R r
  move : ∀ r, Clean X R r → ∃ d, On r σ₁ (bump r d σ)

/-- `z` may replace `a`: it has the same value and the same final cells.
    Of the events `T` of `a`, the step has emitted `t`, and `T₁` are left. -/
structure Rest (S : Site) (j : Val.Meminj) (K : Mode) (a z : expr) (y : Val) (σ σ₁ τ : Cells)
    (Y V Y₁ V₁ Q : Foot) (P P₁ : Slots) (T T₁ t : Trace) : Prop extends Step S σ σ₁ Y V Y₁ V₁ Q P P₁ where
  den : Den S j σ₁ K z y τ Y₁ V₁ P₁ T₁
  type : typeof z = typeof a
  less : rank z < rank a
  trace : T = t ++ T₁

variable {S : Site} {j j₁ : Val.Meminj} {σ σ' σ₁ σ₃ τ σa σb : Cells} {X W Y V X₁ W₁ Y₁ V₁ Q : Foot}
  {R R₁ P P₁ : Slots} {T U T₁ U₁ t : Trace}

theorem Apart.mono {X W Y V X' W' Y' V' : Foot} {R' P' : Slots} (h : Apart X W R Y V P T U)
    (hx : ∀ b o, X' b o → X b o) (hw : ∀ b o, W' b o → W b o) (hr : ∀ r, R' r → R r)
    (hy : ∀ b o, Y' b o → Y b o) (hv : ∀ b o, V' b o → V b o) (hp : ∀ r, P' r → P r)
    (ht : T = [] ∨ U = [] → T₁ = [] ∨ U₁ = []) : Apart X' W' R' Y' V' P' T₁ U₁ :=
  ⟨fun b o hb hm => h.1 b o (hw b o hb) (hy b o hm),
    fun b o hb hm => h.2.1 b o (hv b o hb) (hx b o hm), h.2.2.1.mono hr hp, ht h.2.2.2⟩

/-- The events of the first operand come first. -/
theorem first (h : T = t ++ T₁) (U : Trace) : T ++ U = t ++ (T₁ ++ U) := by
  rw [h, List.append_assoc]

/-- An event of the second operand comes before the ones of the first, which are none. -/
theorem Apart.second (h : Apart X W R Y V P T U) (hu : U = t ++ U₁) : T ++ U = t ++ (T ++ U₁) := by
  rcases h.2.2.2 with rfl | rfl
  · exact hu
  · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hu.symm; rfl

theorem Split.mono {W V W' V' : Foot} (h : Split S W V) (hw : ∀ b o, W' b o → W b o)
    (hv : ∀ b o, V' b o → V b o) : Split S W' V' := fun b hb hc => h b (hw b _ hb) (hv b _ hc)

/-- Two operands without an order create different blocks: no slot has a
    byte at the mark. -/
theorem Apart.split (hap : Apart X W R Y V P T U) (hm : ∀ c, ¬ covers R c S.mark)
    (hs : ∀ b o, W b o → X b o ∨ covers R b o) : Split S W V := fun b hw hv =>
  (hs b _ hw).elim (hap.2.1 b _ hv) (hm b)

/-- Another part of the expression that comes later. -/
theorem Step.later (h : Step S σ σ₁ X W X₁ W₁ Q R R₁) (hd : Split S W V) (Y : Foot) (P : Slots) :
    Step S σ σ₁ (join X Y) (join W V) (join X₁ Y) (join W₁ V) Q (also R P) (also R₁ P) := by
  have h₁ := h.same
  have h₂ := h.reads
  have h₃ := h.writes
  have h₄ := h.gone
  refine ⟨by grind, by grind, by grind, fun b o hq => ?_, fun r hr => hr.imp_left (h.slots r),
    fun r hc => h.move r (hc.mono (fun _ _ => .inl) fun _ => .inl)⟩
  obtain ⟨rfl, hw, hn⟩ := h₄ b o hq
  exact ⟨rfl, .inl hw, fun h => h.elim hn (hd b hw)⟩

/-- An access to an object that comes later. -/
theorem Step.access (h : Step S σ σ₁ X W X₁ W₁ Q R R₁) (hd : Split S W V) (Y : Foot) :
    Step S σ σ₁ (join X Y) (join W V) (join X₁ Y) (join W₁ V) Q R R₁ := by
  have h₁ := h.same
  have h₂ := h.reads
  have h₃ := h.writes
  have h₄ := h.gone
  refine ⟨by grind, by grind, by grind, fun b o hq => ?_, h.slots,
    fun r hc => h.move r (hc.mono (fun _ _ => .inl) fun _ h => h)⟩
  obtain ⟨rfl, hw, hn⟩ := h₄ b o hq
  exact ⟨rfl, .inl hw, fun h => h.elim hn (hd b hw)⟩

theorem Step.left (h : Step S σ σ₁ X W X₁ W₁ Q R R₁) (hm : ∀ c, ¬ covers R c S.mark)
    (hs : ∀ b o, W b o → X b o ∨ covers R b o) (hap : Apart X W R Y V P T U) :
    Step S σ σ₁ (join X Y) (join W V) (join X₁ Y) (join W₁ V) Q (also R P) (also R₁ P) :=
  h.later (hap.split hm hs) Y P

theorem Step.right (h : Step S σ σ₁ Y V Y₁ V₁ Q P P₁) (hm : ∀ c, ¬ covers R c S.mark)
    (hs : ∀ b o, W b o → X b o ∨ covers R b o) (hap : Apart X W R Y V P T U) :
    Step S σ σ₁ (join X Y) (join W V) (join X Y₁) (join W V₁) Q (also R P) (also R P₁) := by
  have h₁ := h.same
  have h₂ := h.reads
  have h₃ := h.writes
  have h₄ := h.gone
  have h₅ := hap.split hm hs
  refine ⟨by grind, by grind, by grind, fun b o hq => ?_, fun r hr => hr.imp_right (h.slots r),
    fun r hc => h.move r (hc.mono (fun _ _ => .inr) fun _ => .inr)⟩
  obtain ⟨rfl, hv, hn⟩ := h₄ b o hq
  exact ⟨rfl, .inr hv, fun h => h.elim (fun hw => h₅ b hw hv) hn⟩

/-- What an operator looks at, after the operands. -/
theorem Step.look (h : Step S σ σ₁ X W X₁ W₁ Q R R₁) (L : Foot) :
    Step S σ σ₁ (join X L) W (join X₁ L) W₁ Q R R₁ :=
  ⟨h.same, fun b o => Or.imp_left (h.reads b o), h.writes, h.gone, h.slots,
    fun r hc => h.move r (hc.mono (fun _ _ => .inl) fun _ h => h)⟩

private theorem id' (X : Foot) : ∀ b o, X b o → X b o := fun _ _ h => h

/-- A step in the first operand of two that have no order: the second one
    is described from the new cells, and the cells after both are the same. -/
theorem Step.both_left {B : Cells → Cells → Prop} (hm : ∀ c, ¬ covers R c S.mark)
    (F₁ : Fact σ σa X W R) (F₂ : Fact σ σb Y V P) (h : Step S σ σ₁ X W X₁ W₁ Q R R₁)
    (F₁' : Fact σ₁ σa X₁ W₁ R₁) (hb : Moves B σ σb Y V P)
    (hap : Apart X W R Y V P T U) (hj : Joins σ σa σb σ₃ W R P) (ht : T = t ++ T₁) :
    ∃ σb', B σ₁ σb' ∧ Apart X₁ W₁ R₁ Y V P T₁ U ∧ Joins σ₁ σa σb' σ₃ W₁ R₁ P ∧
      Step S σ σ₁ (join X Y) (join W V) (join X₁ Y) (join W₁ V) Q (also R P) (also R₁ P) := by
  obtain ⟨σb', hB, C⟩ := hb σ₁ (Near.other hap F₁.sub F₁.cov F₂.cov h.same h.move)
  exact ⟨σb', hB, hap.mono h.reads h.writes h.slots (id' _) (id' _) (fun _ h => h)
      (Or.imp_left fun h => (List.append_eq_nil_iff.mp (ht.symm.trans h)).2),
    hj.left F₁ F₂ hap h.same h.move F₁' h.reads h.writes h.slots C, h.left hm F₁.sub hap⟩

theorem Step.both_right {B : Cells → Cells → Prop} (hm : ∀ c, ¬ covers R c S.mark)
    (F₁ : Fact σ σa X W R) (F₂ : Fact σ σb Y V P) (h : Step S σ σ₁ Y V Y₁ V₁ Q P P₁)
    (F₂' : Fact σ₁ σb Y₁ V₁ P₁) (ha : Moves B σ σa X W R)
    (hap : Apart X W R Y V P T U) (hj : Joins σ σa σb σ₃ W R P) (hu : U = t ++ U₁) :
    ∃ σa', B σ₁ σa' ∧ Apart X W R Y₁ V₁ P₁ T U₁ ∧ Joins σ₁ σa' σb σ₃ W R P₁ ∧
      Step S σ σ₁ (join X Y) (join W V) (join X Y₁) (join W V₁) Q (also R P) (also R P₁) := by
  obtain ⟨σa', hB, C⟩ := ha σ₁ (Near.other hap.symm F₂.sub F₂.cov F₁.cov h.same h.move)
  exact ⟨σa', hB, hap.mono (id' _) (id' _) (fun _ h => h) h.reads h.writes h.slots
      (Or.imp_right fun h => (List.append_eq_nil_iff.mp (hu.symm.trans h)).2),
    hj.right F₁ F₂ hap h.same h.move F₂' h.reads h.slots C, h.right hm F₁.sub hap⟩

theorem Store.split {ty : Ctypes.type} {b : Block} {o : Ptrofs} {f : bitfield} {v w : Val}
    (hS : Local S) (h : Store S.env ty σ b o f v w σ' X V) (W : Foot) : Split S W V := fun c _ hv =>
  absurd (h.low c _ hv) (Int.not_le.mpr hS.mark)

theorem Den.context (hS : Local S) {K K' : kind} {C : expr → expr} (hc : context K K' C)
    (a : expr) : ∀ M', M'.kind = K' → ∀ σ x σ' X W R T, Den S j σ M' (C a) x σ' X W R T →
    ∃ M y τ Y V P E, M.kind = K ∧ (∀ b o, V b o → W b o) ∧ Den S j σ M a y τ Y V P E ∧
      ∀ j₁ z σ₁ Y₁ V₁ Q P₁ E₁ t, inject_incr j j₁ → Rest S j₁ M a z y σ σ₁ τ Y V Y₁ V₁ Q P P₁ E E₁ t →
        ∃ X₁ W₁ R₁ T₁, Rest S j₁ M' (C a) (C z) x σ σ₁ σ' X W X₁ W₁ Q R R₁ T T₁ t := by
  have inl : ∀ {W V : Foot} {A : Foot}, (∀ b o, A b o → W b o) → ∀ b o, A b o → join W V b o :=
    fun h b o hb => .inl (h b o hb)
  have inr : ∀ {W V : Foot} {A : Foot}, (∀ b o, A b o → V b o) → ∀ b o, A b o → join W V b o :=
    fun h b o hb => .inr (h b o hb)
  induction hc using context.rec (motive_2 := fun C _ => ∀ σ ts vs σ' X W R T,
    DenArgs S j σ (C a) ts vs σ' X W R T →
    ∃ M y τ Y V P E, M.kind = K ∧ (∀ b o, V b o → W b o) ∧ Den S j σ M a y τ Y V P E ∧
      ∀ j₁ z σ₁ Y₁ V₁ Q P₁ E₁ t, inject_incr j j₁ → Rest S j₁ M a z y σ σ₁ τ Y V Y₁ V₁ Q P P₁ E E₁ t →
        ∃ X₁ W₁ R₁ T₁, Step S σ σ₁ X W X₁ W₁ Q R R₁ ∧ DenArgs S j₁ σ₁ (C z) ts vs σ' X₁ W₁ R₁ T₁ ∧
          rankArgs (C z) < rankArgs (C a) ∧ T = t ++ T₁)
  case ctx_top =>
    intro M hM σ x σ' X W R T h
    exact ⟨M, x, σ', X, W, R, T, hM, fun _ _ h => h, h, fun _ _ _ _ _ _ _ _ _ _ r => ⟨_, _, _, _, r⟩⟩
  case ctx_list_head ih σ ts vs σ' X W R T h =>
    cases h with
    | cons ha hcast hs hap hj =>
      obtain ⟨M, y, τ, Y, V, P, E, hM, hV, hy, rep⟩ := ih _ rfl _ _ _ _ _ _ _ ha
      refine ⟨M, y, τ, Y, V, P, E, hM, inl hV, hy, fun j₁ z σ₁ Y₁ V₁ Q P₁ E₁ t hj' r => ?_⟩
      obtain ⟨X₁, W₁, R₁, T₁, q⟩ := rep j₁ z σ₁ Y₁ V₁ Q P₁ E₁ t hj' r
      obtain ⟨σb', h₁, h₂, h₃, h₄⟩ := q.toStep.both_left (ha.high hS) (ha.facts hS) (hs.facts hS)
        (q.den.facts hS) (hs.cong hS) hap hj q.trace
      exact ⟨_, _, _, _, h₄.look _, .cons q.den (by rw [q.type]; exact hcast) (h₁.mono hj') h₂ h₃,
        by have := q.less; simp only [rankArgs]; omega, first q.trace _⟩
  case ctx_list_tail ih σ ts vs σ' X W R T h =>
    cases h with
    | cons ha hcast hs hap hj =>
      obtain ⟨M, y, τ, Y, V, P, E, hM, hV, hy, rep⟩ := ih _ _ _ _ _ _ _ _ hs
      refine ⟨M, y, τ, Y, V, P, E, hM, inr hV, hy, fun j₁ z σ₁ Y₁ V₁ Q P₁ E₁ t hj' r => ?_⟩
      obtain ⟨X₁, W₁, R₁, T₁, q, hd, hr, ht⟩ := rep j₁ z σ₁ Y₁ V₁ Q P₁ E₁ t hj' r
      obtain ⟨σa', h₁, h₂, h₃, h₄⟩ := q.both_right (ha.high hS) (ha.facts hS) (hs.facts hS)
        (hd.facts hS) (ha.cong hS) hap hj ht
      exact ⟨_, _, _, _, h₄.look _, .cons (h₁.mono hj') hcast hd h₂ h₃,
        by simp only [rankArgs]; omega, hap.second ht⟩
  all_goals intro M' hM' σ x σ' X W R T h
  case ctx_deref ih =>
    cases h with
    | deref ha =>
      obtain ⟨M, y, τ, Y, V, P, E, hM, hV, hy, rep⟩ := ih _ rfl _ _ _ _ _ _ _ ha
      refine ⟨M, y, τ, Y, V, P, E, hM, hV, hy, fun j₁ z σ₁ Y₁ V₁ Q P₁ E₁ t hj' r => ?_⟩
      obtain ⟨X₁, W₁, R₁, T₁, q⟩ := rep j₁ z σ₁ Y₁ V₁ Q P₁ E₁ t hj' r
      exact ⟨X₁, W₁, R₁, T₁, q.toStep, .deref q.den, rfl, by have := q.less; simp only [rank]; omega,
        q.trace⟩
  case ctx_field ih =>
    cases h with
    | struct ha h₁ h₂ h₃ =>
      obtain ⟨M, y, τ, Y, V, P, E, hM, hV, hy, rep⟩ := ih _ rfl _ _ _ _ _ _ _ ha
      refine ⟨M, y, τ, Y, V, P, E, hM, hV, hy, fun j₁ z σ₁ Y₁ V₁ Q P₁ E₁ t hj' r => ?_⟩
      obtain ⟨X₁, W₁, R₁, T₁, q⟩ := rep j₁ z σ₁ Y₁ V₁ Q P₁ E₁ t hj' r
      exact ⟨X₁, W₁, R₁, T₁, q.toStep, .struct q.den (q.type.trans h₁) h₂ h₃, rfl,
        by have := q.less; simp only [rank]; omega,
        q.trace⟩
    | union ha h₁ h₂ h₃ =>
      obtain ⟨M, y, τ, Y, V, P, E, hM, hV, hy, rep⟩ := ih _ rfl _ _ _ _ _ _ _ ha
      refine ⟨M, y, τ, Y, V, P, E, hM, hV, hy, fun j₁ z σ₁ Y₁ V₁ Q P₁ E₁ t hj' r => ?_⟩
      obtain ⟨X₁, W₁, R₁, T₁, q⟩ := rep j₁ z σ₁ Y₁ V₁ Q P₁ E₁ t hj' r
      exact ⟨X₁, W₁, R₁, T₁, q.toStep, .union q.den (q.type.trans h₁) h₂ h₃, rfl,
        by have := q.less; simp only [rank]; omega,
        q.trace⟩
  case ctx_rvalof ih =>
    cases h with
    | fetch ha h₁ h₂ =>
      obtain ⟨M, y, τ, Y, V, P, E, hM, hV, hy, rep⟩ := ih _ rfl _ _ _ _ _ _ _ ha
      refine ⟨M, y, τ, Y, V, P, E, hM, hV, hy, fun j₁ z σ₁ Y₁ V₁ Q P₁ E₁ t hj' r => ?_⟩
      obtain ⟨X₁, W₁, R₁, T₁, q⟩ := rep j₁ z σ₁ Y₁ V₁ Q P₁ E₁ t hj' r
      exact ⟨_, _, _, _, q.toStep.look _, .fetch q.den (q.type.trans h₁) h₂, rfl,
        by have := q.less; simp only [rank]; omega, q.trace⟩
  case ctx_addrof ih =>
    cases h with
    | addrof ha =>
      obtain ⟨M, y, τ, Y, V, P, E, hM, hV, hy, rep⟩ := ih _ rfl _ _ _ _ _ _ _ ha
      refine ⟨M, y, τ, Y, V, P, E, hM, hV, hy, fun j₁ z σ₁ Y₁ V₁ Q P₁ E₁ t hj' r => ?_⟩
      obtain ⟨X₁, W₁, R₁, T₁, q⟩ := rep j₁ z σ₁ Y₁ V₁ Q P₁ E₁ t hj' r
      exact ⟨X₁, W₁, R₁, T₁, q.toStep, .addrof q.den, rfl, by have := q.less; simp only [rank]; omega,
        q.trace⟩
  case ctx_unop ih =>
    cases h with
    | unop ha hs =>
      obtain ⟨M, y, τ, Y, V, P, E, hM, hV, hy, rep⟩ := ih _ rfl _ _ _ _ _ _ _ ha
      refine ⟨M, y, τ, Y, V, P, E, hM, hV, hy, fun j₁ z σ₁ Y₁ V₁ Q P₁ E₁ t hj' r => ?_⟩
      obtain ⟨X₁, W₁, R₁, T₁, q⟩ := rep j₁ z σ₁ Y₁ V₁ Q P₁ E₁ t hj' r
      exact ⟨_, W₁, R₁, T₁, q.toStep.look _, .unop q.den (by rw [q.type]; exact hs), rfl,
        by have := q.less; simp only [rank]; omega,
        q.trace⟩
  case ctx_cast ih =>
    cases h with
    | cast ha hs =>
      obtain ⟨M, y, τ, Y, V, P, E, hM, hV, hy, rep⟩ := ih _ rfl _ _ _ _ _ _ _ ha
      refine ⟨M, y, τ, Y, V, P, E, hM, hV, hy, fun j₁ z σ₁ Y₁ V₁ Q P₁ E₁ t hj' r => ?_⟩
      obtain ⟨X₁, W₁, R₁, T₁, q⟩ := rep j₁ z σ₁ Y₁ V₁ Q P₁ E₁ t hj' r
      exact ⟨_, W₁, R₁, T₁, q.toStep.look _, .cast q.den (by rw [q.type]; exact hs), rfl,
        by have := q.less; simp only [rank]; omega,
        q.trace⟩
  case ctx_paren ih =>
    cases h with
    | paren ha hs =>
      obtain ⟨M, y, τ, Y, V, P, E, hM, hV, hy, rep⟩ := ih _ rfl _ _ _ _ _ _ _ ha
      refine ⟨M, y, τ, Y, V, P, E, hM, hV, hy, fun j₁ z σ₁ Y₁ V₁ Q P₁ E₁ t hj' r => ?_⟩
      obtain ⟨X₁, W₁, R₁, T₁, q⟩ := rep j₁ z σ₁ Y₁ V₁ Q P₁ E₁ t hj' r
      exact ⟨_, W₁, R₁, T₁, q.toStep.look _, .paren q.den (by rw [q.type]; exact hs), rfl,
        by have := q.less; simp only [rank]; omega,
        q.trace⟩
  case ctx_seqand ih =>
    cases h with
    | andTrue ha hs hb hd hs' =>
      obtain ⟨M, y, τ, Y, V, P, E, hM, hV, hy, rep⟩ := ih _ rfl _ _ _ _ _ _ _ ha
      refine ⟨M, y, τ, Y, V, P, E, hM, inl hV, hy, fun j₁ z σ₁ Y₁ V₁ Q P₁ E₁ t hj' r => ?_⟩
      obtain ⟨X₁, W₁, R₁, T₁, q⟩ := rep j₁ z σ₁ Y₁ V₁ Q P₁ E₁ t hj' r
      exact ⟨_, _, _, _, (q.toStep.later hd _ _).look _, .andTrue q.den (by rw [q.type]; exact hs) (hb.mono hj')
        (hd.mono q.writes (id' _)) hs', rfl, by have := q.less; simp only [rank]; omega,
        first q.trace _⟩
    | andFalse ha hs =>
      obtain ⟨M, y, τ, Y, V, P, E, hM, hV, hy, rep⟩ := ih _ rfl _ _ _ _ _ _ _ ha
      refine ⟨M, y, τ, Y, V, P, E, hM, hV, hy, fun j₁ z σ₁ Y₁ V₁ Q P₁ E₁ t hj' r => ?_⟩
      obtain ⟨X₁, W₁, R₁, T₁, q⟩ := rep j₁ z σ₁ Y₁ V₁ Q P₁ E₁ t hj' r
      exact ⟨_, W₁, R₁, T₁, q.toStep.look _, .andFalse q.den (by rw [q.type]; exact hs), rfl,
        by have := q.less; simp only [rank]; omega,
        q.trace⟩
  case ctx_seqor ih =>
    cases h with
    | orFalse ha hs hb hd hs' =>
      obtain ⟨M, y, τ, Y, V, P, E, hM, hV, hy, rep⟩ := ih _ rfl _ _ _ _ _ _ _ ha
      refine ⟨M, y, τ, Y, V, P, E, hM, inl hV, hy, fun j₁ z σ₁ Y₁ V₁ Q P₁ E₁ t hj' r => ?_⟩
      obtain ⟨X₁, W₁, R₁, T₁, q⟩ := rep j₁ z σ₁ Y₁ V₁ Q P₁ E₁ t hj' r
      exact ⟨_, _, _, _, (q.toStep.later hd _ _).look _, .orFalse q.den (by rw [q.type]; exact hs) (hb.mono hj')
        (hd.mono q.writes (id' _)) hs', rfl, by have := q.less; simp only [rank]; omega,
        first q.trace _⟩
    | orTrue ha hs =>
      obtain ⟨M, y, τ, Y, V, P, E, hM, hV, hy, rep⟩ := ih _ rfl _ _ _ _ _ _ _ ha
      refine ⟨M, y, τ, Y, V, P, E, hM, hV, hy, fun j₁ z σ₁ Y₁ V₁ Q P₁ E₁ t hj' r => ?_⟩
      obtain ⟨X₁, W₁, R₁, T₁, q⟩ := rep j₁ z σ₁ Y₁ V₁ Q P₁ E₁ t hj' r
      exact ⟨_, W₁, R₁, T₁, q.toStep.look _, .orTrue q.den (by rw [q.type]; exact hs), rfl,
        by have := q.less; simp only [rank]; omega,
        q.trace⟩
  case ctx_condition ih =>
    cases h with
    | cond ha hs hb hd hs' =>
      obtain ⟨M, y, τ, Y, V, P, E, hM, hV, hy, rep⟩ := ih _ rfl _ _ _ _ _ _ _ ha
      refine ⟨M, y, τ, Y, V, P, E, hM, inl hV, hy, fun j₁ z σ₁ Y₁ V₁ Q P₁ E₁ t hj' r => ?_⟩
      obtain ⟨X₁, W₁, R₁, T₁, q⟩ := rep j₁ z σ₁ Y₁ V₁ Q P₁ E₁ t hj' r
      exact ⟨_, _, _, _, (q.toStep.later hd _ _).look _, .cond q.den (by rw [q.type]; exact hs) (hb.mono hj')
        (hd.mono q.writes (id' _)) hs', rfl, by have := q.less; simp only [rank]; omega,
        first q.trace _⟩
  case ctx_comma ih =>
    cases h with
    | comma ha hty hb hd =>
      obtain ⟨M, y, τ, Y, V, P, E, hM, hV, hy, rep⟩ := ih _ rfl _ _ _ _ _ _ _ ha
      refine ⟨M, y, τ, Y, V, P, E, hM, inl hV, hy, fun j₁ z σ₁ Y₁ V₁ Q P₁ E₁ t hj' r => ?_⟩
      obtain ⟨X₁, W₁, R₁, T₁, q⟩ := rep j₁ z σ₁ Y₁ V₁ Q P₁ E₁ t hj' r
      exact ⟨_, _, _, _, q.toStep.later hd _ _, .comma q.den hty (hb.mono hj')
        (hd.mono q.writes (id' _)), rfl, by have := q.less; simp only [rank]; omega,
        first q.trace _⟩
  case ctx_binop_left ih =>
    cases h with
    | binop ha hb hap hj hs =>
      obtain ⟨M, y, τ, Y, V, P, E, hM, hV, hy, rep⟩ := ih _ rfl _ _ _ _ _ _ _ ha
      refine ⟨M, y, τ, Y, V, P, E, hM, inl hV, hy, fun j₁ z σ₁ Y₁ V₁ Q P₁ E₁ t hj' r => ?_⟩
      obtain ⟨X₁, W₁, R₁, T₁, q⟩ := rep j₁ z σ₁ Y₁ V₁ Q P₁ E₁ t hj' r
      obtain ⟨σb', h₁, h₂, h₃, h₄⟩ := q.toStep.both_left (ha.high hS) (ha.facts hS) (hb.facts hS)
        (q.den.facts hS) (hb.cong hS) hap hj q.trace
      exact ⟨_, _, _, _, h₄.look _, .binop q.den (h₁.mono hj') h₂ h₃ (by rw [q.type]; exact hs), rfl,
        by have := q.less; simp only [rank]; omega, first q.trace _⟩
  case ctx_binop_right ih =>
    cases h with
    | binop ha hb hap hj hs =>
      obtain ⟨M, y, τ, Y, V, P, E, hM, hV, hy, rep⟩ := ih _ rfl _ _ _ _ _ _ _ hb
      refine ⟨M, y, τ, Y, V, P, E, hM, inr hV, hy, fun j₁ z σ₁ Y₁ V₁ Q P₁ E₁ t hj' r => ?_⟩
      obtain ⟨X₁, W₁, R₁, T₁, q⟩ := rep j₁ z σ₁ Y₁ V₁ Q P₁ E₁ t hj' r
      obtain ⟨σa', h₁, h₂, h₃, h₄⟩ := q.toStep.both_right (ha.high hS) (ha.facts hS) (hb.facts hS)
        (q.den.facts hS) (ha.cong hS) hap hj q.trace
      exact ⟨_, _, _, _, h₄.look _, .binop (h₁.mono hj') q.den h₂ h₃ (by rw [q.type]; exact hs), rfl,
        by have := q.less; simp only [rank]; omega, hap.second q.trace⟩
  case ctx_assign_left ih =>
    cases h with
    | assign ha hty hb hap hj hs hw =>
      obtain ⟨M, y, τ, Y, V, P, E, hM, hV, hy, rep⟩ := ih _ rfl _ _ _ _ _ _ _ ha
      refine ⟨M, y, τ, Y, V, P, E, hM, inl (inl hV), hy, fun j₁ z σ₁ Y₁ V₁ Q P₁ E₁ t hj' r => ?_⟩
      obtain ⟨X₁, W₁, R₁, T₁, q⟩ := rep j₁ z σ₁ Y₁ V₁ Q P₁ E₁ t hj' r
      obtain ⟨σb', h₁, h₂, h₃, h₄⟩ := q.toStep.both_left (ha.high hS) (ha.facts hS) (hb.facts hS)
        (q.den.facts hS) (hb.cong hS) hap hj q.trace
      exact ⟨_, _, _, _, (h₄.access (hw.split hS _) _).look _,
        .assign q.den (q.type.trans hty) (h₁.mono hj') h₂ h₃ hs hw, rfl,
        by have := q.less; simp only [rank]; omega, first q.trace _⟩
  case ctx_assign_right ih =>
    cases h with
    | assign ha hty hb hap hj hs hw =>
      obtain ⟨M, y, τ, Y, V, P, E, hM, hV, hy, rep⟩ := ih _ rfl _ _ _ _ _ _ _ hb
      refine ⟨M, y, τ, Y, V, P, E, hM, inl (inr hV), hy, fun j₁ z σ₁ Y₁ V₁ Q P₁ E₁ t hj' r => ?_⟩
      obtain ⟨X₁, W₁, R₁, T₁, q⟩ := rep j₁ z σ₁ Y₁ V₁ Q P₁ E₁ t hj' r
      obtain ⟨σa', h₁, h₂, h₃, h₄⟩ := q.toStep.both_right (ha.high hS) (ha.facts hS) (hb.facts hS)
        (q.den.facts hS) (ha.cong hS) hap hj q.trace
      exact ⟨_, _, _, _, (h₄.access (hw.split hS _) _).look _,
        .assign (h₁.mono hj') hty q.den h₂ h₃ (by rw [q.type]; exact hs) hw, rfl,
        by have := q.less; simp only [rank]; omega, hap.second q.trace⟩
  case ctx_assignop_left ih =>
    cases h with
    | update ha hty hb hap hj hf hs hs' hw =>
      obtain ⟨M, y, τ, Y, V, P, E, hM, hV, hy, rep⟩ := ih _ rfl _ _ _ _ _ _ _ ha
      refine ⟨M, y, τ, Y, V, P, E, hM, inl (inl hV), hy, fun j₁ z σ₁ Y₁ V₁ Q P₁ E₁ t hj' r => ?_⟩
      obtain ⟨X₁, W₁, R₁, T₁, q⟩ := rep j₁ z σ₁ Y₁ V₁ Q P₁ E₁ t hj' r
      obtain ⟨σb', h₁, h₂, h₃, h₄⟩ := q.toStep.both_left (ha.high hS) (ha.facts hS) (hb.facts hS)
        (q.den.facts hS) (hb.cong hS) hap hj q.trace
      exact ⟨_, _, _, _, (h₄.access (hw.split hS _) _).look _,
        .update q.den (q.type.trans hty) (h₁.mono hj') h₂ h₃ hf hs hs' hw, rfl,
        by have := q.less; simp only [rank]; omega, first q.trace _⟩
  case ctx_assignop_right ih =>
    cases h with
    | update ha hty hb hap hj hf hs hs' hw =>
      obtain ⟨M, y, τ, Y, V, P, E, hM, hV, hy, rep⟩ := ih _ rfl _ _ _ _ _ _ _ hb
      refine ⟨M, y, τ, Y, V, P, E, hM, inl (inr hV), hy, fun j₁ z σ₁ Y₁ V₁ Q P₁ E₁ t hj' r => ?_⟩
      obtain ⟨X₁, W₁, R₁, T₁, q⟩ := rep j₁ z σ₁ Y₁ V₁ Q P₁ E₁ t hj' r
      obtain ⟨σa', h₁, h₂, h₃, h₄⟩ := q.toStep.both_right (ha.high hS) (ha.facts hS) (hb.facts hS)
        (q.den.facts hS) (ha.cong hS) hap hj q.trace
      exact ⟨_, _, _, _, (h₄.access (hw.split hS _) _).look _,
        .update (h₁.mono hj') hty q.den h₂ h₃ hf (by rw [q.type]; exact hs) hs' hw, rfl,
        by have := q.less; simp only [rank]; omega, hap.second q.trace⟩
  case ctx_postincr ih =>
    cases h with
    | step ha hty hf hs hs' hw =>
      obtain ⟨M, y, τ, Y, V, P, E, hM, hV, hy, rep⟩ := ih _ rfl _ _ _ _ _ _ _ ha
      refine ⟨M, y, τ, Y, V, P, E, hM, inl hV, hy, fun j₁ z σ₁ Y₁ V₁ Q P₁ E₁ t hj' r => ?_⟩
      obtain ⟨X₁, W₁, R₁, T₁, q⟩ := rep j₁ z σ₁ Y₁ V₁ Q P₁ E₁ t hj' r
      exact ⟨_, _, _, _, (q.toStep.access (hw.split hS _) _).look _,
        .step q.den (q.type.trans hty) hf hs hs' hw, rfl,
        by have := q.less; simp only [rank]; omega, q.trace⟩
  case ctx_call_left ih =>
    cases h with
    | call ha hc hs hap hj hr hd =>
      obtain ⟨M, y, τ, Y, V, P, E, hM, hV, hy, rep⟩ := ih _ rfl _ _ _ _ _ _ _ ha
      refine ⟨M, y, τ, Y, V, P, E, hM, inl (inl hV), hy, fun j₁ z σ₁ Y₁ V₁ Q P₁ E₁ t hj' r => ?_⟩
      obtain ⟨X₁, W₁, R₁, T₁, q⟩ := rep j₁ z σ₁ Y₁ V₁ Q P₁ E₁ t hj' r
      obtain ⟨σb', h₁, h₂, h₃, h₄⟩ := q.toStep.both_left (ha.high hS) (ha.facts hS) (hs.facts hS)
        (q.den.facts hS) (hs.cong hS) hap hj q.trace
      exact ⟨_, _, _, _, h₄.later hd _ _, .call q.den (by rw [q.type]; exact hc) (h₁.mono hj') h₂ h₃
        hr (hd.mono h₄.writes (id' _)), rfl,
        by have := q.less; simp only [rank]; omega,
        first (first q.trace _) _⟩
  case ctx_call_right ih =>
    cases h with
    | call ha hc hs hap hj hr hd =>
      obtain ⟨M, y, τ, Y, V, P, E, hM, hV, hy, rep⟩ := ih _ _ _ _ _ _ _ _ hs
      refine ⟨M, y, τ, Y, V, P, E, hM, inl (inr hV), hy, fun j₁ z σ₁ Y₁ V₁ Q P₁ E₁ t hj' r => ?_⟩
      obtain ⟨X₁, W₁, R₁, T₁, q, hz, hr', ht⟩ := rep j₁ z σ₁ Y₁ V₁ Q P₁ E₁ t hj' r
      obtain ⟨σa', h₁, h₂, h₃, h₄⟩ := q.both_right (ha.high hS) (ha.facts hS) (hs.facts hS)
        (hz.facts hS) (ha.cong hS) hap hj ht
      exact ⟨_, _, _, _, h₄.later hd _ _, .call (h₁.mono hj') hc hz h₂ h₃
        hr (hd.mono h₄.writes (id' _)), rfl,
        by simp only [rank]; omega,
        first (hap.second ht) _⟩
  all_goals cases h

end LCC.Cfrontend.C2CProof.Objects
