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
    that did not exist before. -/
structure Step (S : Site) (σ σ₁ : Cells) (X W X₁ W₁ Q : Foot) : Prop where
  same : ∀ b o, ¬ W b o → σ₁ b o = σ b o
  reads : ∀ b o, X₁ b o → X b o
  writes : ∀ b o, W₁ b o → W b o
  gone : ∀ b o, Q b o → o = S.mark ∧ W b o ∧ ¬ W₁ b o

/-- `z` may replace `a`: it has the same value and the same final cells.
    Of the events `T` of `a`, the step has emitted `t`, and `T₁` are left. -/
structure Rest (S : Site) (j : Val.Meminj) (K : Mode) (a z : expr) (y : Val) (σ σ₁ τ : Cells)
    (Y V Y₁ V₁ Q : Foot) (T T₁ t : Trace) : Prop extends Step S σ σ₁ Y V Y₁ V₁ Q where
  den : Den S j σ₁ K z y τ Y₁ V₁ T₁
  type : typeof z = typeof a
  less : rank z < rank a
  trace : T = t ++ T₁

variable {S : Site} {j j₁ : Val.Meminj} {σ σ' σ₁ τ σa σb : Cells} {X W Y V X₁ W₁ Y₁ V₁ Q : Foot} {T U T₁ U₁ t : Trace}

theorem Apart.mono {X W Y V X' W' Y' V' : Foot} (h : Apart X W Y V T U) (hx : ∀ b o, X' b o → X b o)
    (hw : ∀ b o, W' b o → W b o) (hy : ∀ b o, Y' b o → Y b o) (hv : ∀ b o, V' b o → V b o)
    (ht : T = [] ∨ U = [] → T₁ = [] ∨ U₁ = []) : Apart X' W' Y' V' T₁ U₁ :=
  ⟨fun b o hb hm => h.1 b o (hw b o hb) (hy b o hm),
    fun b o hb hm => h.2.1 b o (hv b o hb) (hx b o hm), ht h.2.2⟩

/-- The events of the first operand come first. -/
theorem first (h : T = t ++ T₁) (U : Trace) : T ++ U = t ++ (T₁ ++ U) := by
  rw [h, List.append_assoc]

/-- An event of the second operand comes before the ones of the first, which are none. -/
theorem Apart.second (h : Apart X W Y V T U) (hu : U = t ++ U₁) : T ++ U = t ++ (T ++ U₁) := by
  rcases h.2.2 with rfl | rfl
  · exact hu
  · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hu.symm; rfl

theorem Split.mono {W V W' V' : Foot} (h : Split S W V) (hw : ∀ b o, W' b o → W b o)
    (hv : ∀ b o, V' b o → V b o) : Split S W' V' := fun b hb hc => h b (hw b _ hb) (hv b _ hc)

/-- Another part of the expression that comes later. -/
theorem Step.later (h : Step S σ σ₁ X W X₁ W₁ Q) (hd : Split S W V) (Y : Foot) :
    Step S σ σ₁ (join X Y) (join W V) (join X₁ Y) (join W₁ V) Q := by
  have h₁ := h.same
  have h₂ := h.reads
  have h₃ := h.writes
  have h₄ := h.gone
  refine ⟨by grind, by grind, by grind, fun b o hq => ?_⟩
  obtain ⟨rfl, hw, hn⟩ := h₄ b o hq
  exact ⟨rfl, .inl hw, fun h => h.elim hn (hd b hw)⟩

theorem Step.left (h : Step S σ σ₁ X W X₁ W₁ Q) (hs : ∀ b o, W b o → X b o) (hap : Apart X W Y V T U) :
    Step S σ σ₁ (join X Y) (join W V) (join X₁ Y) (join W₁ V) Q :=
  h.later (fun b hw hv => absurd (hs b _ hw) (hap.2.1 b _ hv)) Y

theorem Step.right (h : Step S σ σ₁ Y V Y₁ V₁ Q) (hs : ∀ b o, V b o → Y b o) (hap : Apart X W Y V T U) :
    Step S σ σ₁ (join X Y) (join W V) (join X Y₁) (join W V₁) Q := by
  have h₁ := h.same
  have h₂ := h.reads
  have h₃ := h.writes
  have h₄ := h.gone
  have h₅ := hap.1
  refine ⟨by grind, by grind, by grind, fun b o hq => ?_⟩
  have := h₄ b o hq
  grind

/-- What an operator looks at, after the operands. -/
theorem Step.look (h : Step S σ σ₁ X W X₁ W₁ Q) (L : Foot) : Step S σ σ₁ (join X L) W (join X₁ L) W₁ Q :=
  ⟨h.same, fun b o => Or.imp_left (h.reads b o), h.writes, h.gone⟩

/-- After a step in the first operand, the combined effect is still the
    one of the original operands. -/
theorem merge_left (hs : ∀ b o, W b o → X b o) (h : Step S σ σ₁ X W X₁ W₁ Q)
    (ha : ∀ b o, ¬ W₁ b o → σa b o = σ₁ b o) (hb : ∀ b o, ¬ V b o → σb b o = σ b o)
    (hap : Apart X W Y V T U) : merge W₁ σa (merge V σb σ₁) = merge W σa σb := by
  have h₁ := h.same
  have h₂ := h.writes
  have h₃ := hap.2.1
  funext b o; grind [merge]

theorem merge_twice (W : Foot) (σ σ₁ τ : Cells) : merge W (merge W σ σ₁) τ = merge W σ τ := by
  funext b o; grind [merge]

/-- The second operand is not affected by a step in the first one. -/
theorem Step.other {P : Cells → Cells → Prop} (h : Step S σ σ₁ X W X₁ W₁ Q) (hap : Apart X W Y V T U)
    (hb : Moves P σ σb Y V) : P σ₁ (merge V σb σ₁) :=
  hb σ₁ fun b o hy => h.same b o fun hw => hap.1 b o hw hy

theorem Step.first {P : Cells → Cells → Prop} (h : Step S σ σ₁ Y V Y₁ V₁ Q) (hap : Apart X W Y V T U)
    (ha : Moves P σ σa X W) : P σ₁ (merge W σa σ₁) :=
  ha σ₁ fun b o hx => h.same b o fun hv => hap.2.1 b o hv hx

private theorem id' (X : Foot) : ∀ b o, X b o → X b o := fun _ _ h => h

/-- A step in the first operand of two that have no order. -/
theorem Step.both_left {K : Mode} {z : expr} {y : Val} {R : Cells → Cells → Prop} (hS : Local S)
    (hs : ∀ b o, W b o → X b o)
    (h : Step S σ σ₁ X W X₁ W₁ Q) (hz : Den S j σ₁ K z y σa X₁ W₁ T₁) (hb : Moves R σ σb Y V)
    (hf : ∀ b o, ¬ V b o → σb b o = σ b o) (hap : Apart X W Y V T U) (ht : T = t ++ T₁) :
    R σ₁ (merge V σb σ₁) ∧ Apart X₁ W₁ Y V T₁ U ∧ merge W₁ σa (merge V σb σ₁) = merge W σa σb ∧
      Step S σ σ₁ (join X Y) (join W V) (join X₁ Y) (join W₁ V) Q :=
  ⟨h.other hap hb, hap.mono h.reads h.writes (id' _) (id' _)
      (Or.imp_left fun h => (List.append_eq_nil_iff.mp (ht.symm.trans h)).2),
    merge_left hs h (hz.facts hS).2 hf hap, h.left hs hap⟩

theorem Step.both_right {R : Cells → Cells → Prop}
    (hs : ∀ b o, V b o → Y b o)
    (h : Step S σ σ₁ Y V Y₁ V₁ Q) (ha : Moves R σ σa X W) (hap : Apart X W Y V T U) (hu : U = t ++ U₁) :
    R σ₁ (merge W σa σ₁) ∧ Apart X W Y₁ V₁ T U₁ ∧ merge W (merge W σa σ₁) σb = merge W σa σb ∧
      Step S σ σ₁ (join X Y) (join W V) (join X Y₁) (join W V₁) Q :=
  ⟨h.first hap ha, hap.mono (id' _) (id' _) h.reads h.writes
      (Or.imp_right fun h => (List.append_eq_nil_iff.mp (hu.symm.trans h)).2), merge_twice _ _ _ _, h.right hs hap⟩

theorem Store.split {ty : Ctypes.type} {b : Block} {o : Ptrofs} {f : bitfield} {v w : Val}
    (hS : Local S) (h : Store S.env ty σ b o f v w σ' X V) (W : Foot) : Split S W V := fun c _ hv =>
  absurd (h.low c _ hv) (Int.not_le.mpr hS.mark)

theorem Den.context (hS : Local S) {K K' : kind} {C : expr → expr} (hc : context K K' C)
    (a : expr) : ∀ M', M'.kind = K' → ∀ σ x σ' X W T, Den S j σ M' (C a) x σ' X W T →
    ∃ M y τ Y V E, M.kind = K ∧ (∀ b o, V b o → W b o) ∧ Den S j σ M a y τ Y V E ∧
      ∀ j₁ z σ₁ Y₁ V₁ Q E₁ t, inject_incr j j₁ → Rest S j₁ M a z y σ σ₁ τ Y V Y₁ V₁ Q E E₁ t →
        ∃ X₁ W₁ T₁, Rest S j₁ M' (C a) (C z) x σ σ₁ σ' X W X₁ W₁ Q T T₁ t := by
  have inl : ∀ {W V : Foot} {A : Foot}, (∀ b o, A b o → W b o) → ∀ b o, A b o → join W V b o :=
    fun h b o hb => .inl (h b o hb)
  have inr : ∀ {W V : Foot} {A : Foot}, (∀ b o, A b o → V b o) → ∀ b o, A b o → join W V b o :=
    fun h b o hb => .inr (h b o hb)
  induction hc using context.rec (motive_2 := fun C _ => ∀ σ ts vs σ' X W T,
    DenArgs S j σ (C a) ts vs σ' X W T →
    ∃ M y τ Y V E, M.kind = K ∧ (∀ b o, V b o → W b o) ∧ Den S j σ M a y τ Y V E ∧
      ∀ j₁ z σ₁ Y₁ V₁ Q E₁ t, inject_incr j j₁ → Rest S j₁ M a z y σ σ₁ τ Y V Y₁ V₁ Q E E₁ t →
        ∃ X₁ W₁ T₁, Step S σ σ₁ X W X₁ W₁ Q ∧ DenArgs S j₁ σ₁ (C z) ts vs σ' X₁ W₁ T₁ ∧
          rankArgs (C z) < rankArgs (C a) ∧ T = t ++ T₁)
  case ctx_top =>
    intro M hM σ x σ' X W T h
    exact ⟨M, x, σ', X, W, T, hM, fun _ _ h => h, h, fun _ _ _ _ _ _ _ _ _ r => ⟨_, _, _, r⟩⟩
  case ctx_list_head ih σ ts vs σ' X W T h =>
    cases h with
    | cons ha hcast hs hap =>
      obtain ⟨M, y, τ, Y, V, E, hM, hV, hy, rep⟩ := ih _ rfl _ _ _ _ _ _ ha
      refine ⟨M, y, τ, Y, V, E, hM, inl hV, hy, fun j₁ z σ₁ Y₁ V₁ Q E₁ t hj r => ?_⟩
      obtain ⟨X₁, W₁, T₁, q⟩ := rep j₁ z σ₁ Y₁ V₁ Q E₁ t hj r
      obtain ⟨h₁, h₂, h₃, h₄⟩ := q.both_left hS (ha.facts hS).1 q.den (hs.cong hS) (hs.facts hS).2 hap q.trace
      refine ⟨_, _, _, h₄.look _, ?_, by have := q.less; simp only [rankArgs]; omega, first q.trace _⟩
      rw [← h₃]
      exact .cons q.den (by rw [q.type, h₃]; exact hcast) (h₁.mono hj) h₂
  case ctx_list_tail ih σ ts vs σ' X W T h =>
    cases h with
    | cons ha hcast hs hap =>
      obtain ⟨M, y, τ, Y, V, E, hM, hV, hy, rep⟩ := ih _ _ _ _ _ _ _ hs
      refine ⟨M, y, τ, Y, V, E, hM, inr hV, hy, fun j₁ z σ₁ Y₁ V₁ Q E₁ t hj r => ?_⟩
      obtain ⟨X₁, W₁, T₁, q, hd, hr, ht⟩ := rep j₁ z σ₁ Y₁ V₁ Q E₁ t hj r
      obtain ⟨h₁, h₂, h₃, h₄⟩ := q.both_right (hs.facts hS).1 (ha.cong hS) hap ht
      refine ⟨_, _, _, h₄.look _, ?_, by simp only [rankArgs]; omega, hap.second ht⟩
      rw [← h₃]
      exact .cons (h₁.mono hj) (by rw [h₃]; exact hcast) hd h₂
  all_goals intro M' hM' σ x σ' X W T h
  case ctx_deref ih =>
    cases h with
    | deref ha =>
      obtain ⟨M, y, τ, Y, V, E, hM, hV, hy, rep⟩ := ih _ rfl _ _ _ _ _ _ ha
      refine ⟨M, y, τ, Y, V, E, hM, hV, hy, fun j₁ z σ₁ Y₁ V₁ Q E₁ t hj r => ?_⟩
      obtain ⟨X₁, W₁, T₁, q⟩ := rep j₁ z σ₁ Y₁ V₁ Q E₁ t hj r
      exact ⟨X₁, W₁, T₁, q.toStep, .deref q.den, rfl, by have := q.less; simp only [rank]; omega,
        q.trace⟩
  case ctx_field ih =>
    cases h with
    | struct ha h₁ h₂ h₃ =>
      obtain ⟨M, y, τ, Y, V, E, hM, hV, hy, rep⟩ := ih _ rfl _ _ _ _ _ _ ha
      refine ⟨M, y, τ, Y, V, E, hM, hV, hy, fun j₁ z σ₁ Y₁ V₁ Q E₁ t hj r => ?_⟩
      obtain ⟨X₁, W₁, T₁, q⟩ := rep j₁ z σ₁ Y₁ V₁ Q E₁ t hj r
      exact ⟨X₁, W₁, T₁, q.toStep, .struct q.den (q.type.trans h₁) h₂ h₃, rfl,
        by have := q.less; simp only [rank]; omega,
        q.trace⟩
    | union ha h₁ h₂ h₃ =>
      obtain ⟨M, y, τ, Y, V, E, hM, hV, hy, rep⟩ := ih _ rfl _ _ _ _ _ _ ha
      refine ⟨M, y, τ, Y, V, E, hM, hV, hy, fun j₁ z σ₁ Y₁ V₁ Q E₁ t hj r => ?_⟩
      obtain ⟨X₁, W₁, T₁, q⟩ := rep j₁ z σ₁ Y₁ V₁ Q E₁ t hj r
      exact ⟨X₁, W₁, T₁, q.toStep, .union q.den (q.type.trans h₁) h₂ h₃, rfl,
        by have := q.less; simp only [rank]; omega,
        q.trace⟩
  case ctx_rvalof ih =>
    cases h with
    | fetch ha h₁ h₂ =>
      obtain ⟨M, y, τ, Y, V, E, hM, hV, hy, rep⟩ := ih _ rfl _ _ _ _ _ _ ha
      refine ⟨M, y, τ, Y, V, E, hM, hV, hy, fun j₁ z σ₁ Y₁ V₁ Q E₁ t hj r => ?_⟩
      obtain ⟨X₁, W₁, T₁, q⟩ := rep j₁ z σ₁ Y₁ V₁ Q E₁ t hj r
      exact ⟨_, _, _, ⟨q.same, fun b o h => h.imp (q.reads b o) id, q.writes, q.gone⟩,
        .fetch q.den (q.type.trans h₁) h₂, rfl, by have := q.less; simp only [rank]; omega,
        q.trace⟩
  case ctx_addrof ih =>
    cases h with
    | addrof ha =>
      obtain ⟨M, y, τ, Y, V, E, hM, hV, hy, rep⟩ := ih _ rfl _ _ _ _ _ _ ha
      refine ⟨M, y, τ, Y, V, E, hM, hV, hy, fun j₁ z σ₁ Y₁ V₁ Q E₁ t hj r => ?_⟩
      obtain ⟨X₁, W₁, T₁, q⟩ := rep j₁ z σ₁ Y₁ V₁ Q E₁ t hj r
      exact ⟨X₁, W₁, T₁, q.toStep, .addrof q.den, rfl, by have := q.less; simp only [rank]; omega,
        q.trace⟩
  case ctx_unop ih =>
    cases h with
    | unop ha hs =>
      obtain ⟨M, y, τ, Y, V, E, hM, hV, hy, rep⟩ := ih _ rfl _ _ _ _ _ _ ha
      refine ⟨M, y, τ, Y, V, E, hM, hV, hy, fun j₁ z σ₁ Y₁ V₁ Q E₁ t hj r => ?_⟩
      obtain ⟨X₁, W₁, T₁, q⟩ := rep j₁ z σ₁ Y₁ V₁ Q E₁ t hj r
      exact ⟨_, W₁, T₁, q.toStep.look _, .unop q.den (by rw [q.type]; exact hs), rfl,
        by have := q.less; simp only [rank]; omega,
        q.trace⟩
  case ctx_cast ih =>
    cases h with
    | cast ha hs =>
      obtain ⟨M, y, τ, Y, V, E, hM, hV, hy, rep⟩ := ih _ rfl _ _ _ _ _ _ ha
      refine ⟨M, y, τ, Y, V, E, hM, hV, hy, fun j₁ z σ₁ Y₁ V₁ Q E₁ t hj r => ?_⟩
      obtain ⟨X₁, W₁, T₁, q⟩ := rep j₁ z σ₁ Y₁ V₁ Q E₁ t hj r
      exact ⟨_, W₁, T₁, q.toStep.look _, .cast q.den (by rw [q.type]; exact hs), rfl,
        by have := q.less; simp only [rank]; omega,
        q.trace⟩
  case ctx_paren ih =>
    cases h with
    | paren ha hs =>
      obtain ⟨M, y, τ, Y, V, E, hM, hV, hy, rep⟩ := ih _ rfl _ _ _ _ _ _ ha
      refine ⟨M, y, τ, Y, V, E, hM, hV, hy, fun j₁ z σ₁ Y₁ V₁ Q E₁ t hj r => ?_⟩
      obtain ⟨X₁, W₁, T₁, q⟩ := rep j₁ z σ₁ Y₁ V₁ Q E₁ t hj r
      exact ⟨_, W₁, T₁, q.toStep.look _, .paren q.den (by rw [q.type]; exact hs), rfl,
        by have := q.less; simp only [rank]; omega,
        q.trace⟩
  case ctx_seqand ih =>
    cases h with
    | andTrue ha hs hb hd hs' =>
      obtain ⟨M, y, τ, Y, V, E, hM, hV, hy, rep⟩ := ih _ rfl _ _ _ _ _ _ ha
      refine ⟨M, y, τ, Y, V, E, hM, inl hV, hy, fun j₁ z σ₁ Y₁ V₁ Q E₁ t hj r => ?_⟩
      obtain ⟨X₁, W₁, T₁, q⟩ := rep j₁ z σ₁ Y₁ V₁ Q E₁ t hj r
      exact ⟨_, _, _, (q.toStep.later hd _).look _, .andTrue q.den (by rw [q.type]; exact hs) (hb.mono hj)
        (hd.mono q.writes (id' _)) hs', rfl, by have := q.less; simp only [rank]; omega,
        first q.trace _⟩
    | andFalse ha hs =>
      obtain ⟨M, y, τ, Y, V, E, hM, hV, hy, rep⟩ := ih _ rfl _ _ _ _ _ _ ha
      refine ⟨M, y, τ, Y, V, E, hM, hV, hy, fun j₁ z σ₁ Y₁ V₁ Q E₁ t hj r => ?_⟩
      obtain ⟨X₁, W₁, T₁, q⟩ := rep j₁ z σ₁ Y₁ V₁ Q E₁ t hj r
      exact ⟨_, W₁, T₁, q.toStep.look _, .andFalse q.den (by rw [q.type]; exact hs), rfl,
        by have := q.less; simp only [rank]; omega,
        q.trace⟩
  case ctx_seqor ih =>
    cases h with
    | orFalse ha hs hb hd hs' =>
      obtain ⟨M, y, τ, Y, V, E, hM, hV, hy, rep⟩ := ih _ rfl _ _ _ _ _ _ ha
      refine ⟨M, y, τ, Y, V, E, hM, inl hV, hy, fun j₁ z σ₁ Y₁ V₁ Q E₁ t hj r => ?_⟩
      obtain ⟨X₁, W₁, T₁, q⟩ := rep j₁ z σ₁ Y₁ V₁ Q E₁ t hj r
      exact ⟨_, _, _, (q.toStep.later hd _).look _, .orFalse q.den (by rw [q.type]; exact hs) (hb.mono hj)
        (hd.mono q.writes (id' _)) hs', rfl, by have := q.less; simp only [rank]; omega,
        first q.trace _⟩
    | orTrue ha hs =>
      obtain ⟨M, y, τ, Y, V, E, hM, hV, hy, rep⟩ := ih _ rfl _ _ _ _ _ _ ha
      refine ⟨M, y, τ, Y, V, E, hM, hV, hy, fun j₁ z σ₁ Y₁ V₁ Q E₁ t hj r => ?_⟩
      obtain ⟨X₁, W₁, T₁, q⟩ := rep j₁ z σ₁ Y₁ V₁ Q E₁ t hj r
      exact ⟨_, W₁, T₁, q.toStep.look _, .orTrue q.den (by rw [q.type]; exact hs), rfl,
        by have := q.less; simp only [rank]; omega,
        q.trace⟩
  case ctx_condition ih =>
    cases h with
    | cond ha hs hb hd hs' =>
      obtain ⟨M, y, τ, Y, V, E, hM, hV, hy, rep⟩ := ih _ rfl _ _ _ _ _ _ ha
      refine ⟨M, y, τ, Y, V, E, hM, inl hV, hy, fun j₁ z σ₁ Y₁ V₁ Q E₁ t hj r => ?_⟩
      obtain ⟨X₁, W₁, T₁, q⟩ := rep j₁ z σ₁ Y₁ V₁ Q E₁ t hj r
      exact ⟨_, _, _, (q.toStep.later hd _).look _, .cond q.den (by rw [q.type]; exact hs) (hb.mono hj)
        (hd.mono q.writes (id' _)) hs', rfl, by have := q.less; simp only [rank]; omega,
        first q.trace _⟩
  case ctx_comma ih =>
    cases h with
    | comma ha hty hb hd =>
      obtain ⟨M, y, τ, Y, V, E, hM, hV, hy, rep⟩ := ih _ rfl _ _ _ _ _ _ ha
      refine ⟨M, y, τ, Y, V, E, hM, inl hV, hy, fun j₁ z σ₁ Y₁ V₁ Q E₁ t hj r => ?_⟩
      obtain ⟨X₁, W₁, T₁, q⟩ := rep j₁ z σ₁ Y₁ V₁ Q E₁ t hj r
      exact ⟨_, _, _, q.toStep.later hd _, .comma q.den hty (hb.mono hj)
        (hd.mono q.writes (id' _)), rfl, by have := q.less; simp only [rank]; omega,
        first q.trace _⟩
  case ctx_binop_left ih =>
    cases h with
    | binop ha hb hap hs =>
      obtain ⟨M, y, τ, Y, V, E, hM, hV, hy, rep⟩ := ih _ rfl _ _ _ _ _ _ ha
      refine ⟨M, y, τ, Y, V, E, hM, inl hV, hy, fun j₁ z σ₁ Y₁ V₁ Q E₁ t hj r => ?_⟩
      obtain ⟨X₁, W₁, T₁, q⟩ := rep j₁ z σ₁ Y₁ V₁ Q E₁ t hj r
      obtain ⟨h₁, h₂, h₃, h₄⟩ := q.both_left hS (ha.facts hS).1 q.den (hb.cong hS) (hb.facts hS).2 hap q.trace
      refine ⟨_, _, _, h₄.look _, ?_, rfl, by have := q.less; simp only [rank]; omega,
        first q.trace _⟩
      rw [← h₃]
      exact .binop q.den (h₁.mono hj) h₂ (by rw [q.type, h₃]; exact hs)
  case ctx_binop_right ih =>
    cases h with
    | binop ha hb hap hs =>
      obtain ⟨M, y, τ, Y, V, E, hM, hV, hy, rep⟩ := ih _ rfl _ _ _ _ _ _ hb
      refine ⟨M, y, τ, Y, V, E, hM, inr hV, hy, fun j₁ z σ₁ Y₁ V₁ Q E₁ t hj r => ?_⟩
      obtain ⟨X₁, W₁, T₁, q⟩ := rep j₁ z σ₁ Y₁ V₁ Q E₁ t hj r
      obtain ⟨h₁, h₂, h₃, h₄⟩ := q.both_right (hb.facts hS).1 (ha.cong hS) hap q.trace
      refine ⟨_, _, _, h₄.look _, ?_, rfl, by have := q.less; simp only [rank]; omega,
        hap.second q.trace⟩
      rw [← h₃]
      exact .binop (h₁.mono hj) q.den h₂ (by rw [q.type, h₃]; exact hs)
  case ctx_assign_left ih =>
    cases h with
    | assign ha hty hb hap hs hw =>
      obtain ⟨M, y, τ, Y, V, E, hM, hV, hy, rep⟩ := ih _ rfl _ _ _ _ _ _ ha
      refine ⟨M, y, τ, Y, V, E, hM, inl (inl hV), hy, fun j₁ z σ₁ Y₁ V₁ Q E₁ t hj r => ?_⟩
      obtain ⟨X₁, W₁, T₁, q⟩ := rep j₁ z σ₁ Y₁ V₁ Q E₁ t hj r
      obtain ⟨h₁, h₂, h₃, h₄⟩ := q.both_left hS (ha.facts hS).1 q.den (hb.cong hS) (hb.facts hS).2 hap q.trace
      exact ⟨_, _, _, (h₄.later (hw.split hS _) _).look _, .assign q.den (q.type.trans hty) (h₁.mono hj) h₂ (by rw [h₃]; exact hs)
        (by rw [h₃]; exact hw), rfl, by have := q.less; simp only [rank]; omega,
        first q.trace _⟩
  case ctx_assign_right ih =>
    cases h with
    | assign ha hty hb hap hs hw =>
      obtain ⟨M, y, τ, Y, V, E, hM, hV, hy, rep⟩ := ih _ rfl _ _ _ _ _ _ hb
      refine ⟨M, y, τ, Y, V, E, hM, inl (inr hV), hy, fun j₁ z σ₁ Y₁ V₁ Q E₁ t hj r => ?_⟩
      obtain ⟨X₁, W₁, T₁, q⟩ := rep j₁ z σ₁ Y₁ V₁ Q E₁ t hj r
      obtain ⟨h₁, h₂, h₃, h₄⟩ := q.both_right (hb.facts hS).1 (ha.cong hS) hap q.trace
      exact ⟨_, _, _, (h₄.later (hw.split hS _) _).look _, .assign (h₁.mono hj) hty q.den h₂ (by rw [q.type, h₃]; exact hs)
        (by rw [h₃]; exact hw), rfl, by have := q.less; simp only [rank]; omega,
        hap.second q.trace⟩
  case ctx_assignop_left ih =>
    cases h with
    | update ha hty hb hap hf hs hs' hw =>
      obtain ⟨M, y, τ, Y, V, E, hM, hV, hy, rep⟩ := ih _ rfl _ _ _ _ _ _ ha
      refine ⟨M, y, τ, Y, V, E, hM, inl (inl hV), hy, fun j₁ z σ₁ Y₁ V₁ Q E₁ t hj r => ?_⟩
      obtain ⟨X₁, W₁, T₁, q⟩ := rep j₁ z σ₁ Y₁ V₁ Q E₁ t hj r
      obtain ⟨h₁, h₂, h₃, h₄⟩ := q.both_left hS (ha.facts hS).1 q.den (hb.cong hS) (hb.facts hS).2 hap q.trace
      exact ⟨_, _, _, (h₄.later (hw.split hS _) _).look _, .update q.den (q.type.trans hty) (h₁.mono hj) h₂
        (by rw [h₃]; exact hf) (by rw [h₃]; exact hs) (by rw [h₃]; exact hs') (by rw [h₃]; exact hw), rfl,
        by have := q.less; simp only [rank]; omega,
        first q.trace _⟩
  case ctx_assignop_right ih =>
    cases h with
    | update ha hty hb hap hf hs hs' hw =>
      obtain ⟨M, y, τ, Y, V, E, hM, hV, hy, rep⟩ := ih _ rfl _ _ _ _ _ _ hb
      refine ⟨M, y, τ, Y, V, E, hM, inl (inr hV), hy, fun j₁ z σ₁ Y₁ V₁ Q E₁ t hj r => ?_⟩
      obtain ⟨X₁, W₁, T₁, q⟩ := rep j₁ z σ₁ Y₁ V₁ Q E₁ t hj r
      obtain ⟨h₁, h₂, h₃, h₄⟩ := q.both_right (hb.facts hS).1 (ha.cong hS) hap q.trace
      exact ⟨_, _, _, (h₄.later (hw.split hS _) _).look _, .update (h₁.mono hj) hty q.den h₂
        (by rw [h₃]; exact hf) (by rw [q.type, h₃]; exact hs) (by rw [h₃]; exact hs') (by rw [h₃]; exact hw), rfl,
        by have := q.less; simp only [rank]; omega,
        hap.second q.trace⟩
  case ctx_postincr ih =>
    cases h with
    | step ha hty hf hs hs' hw =>
      obtain ⟨M, y, τ, Y, V, E, hM, hV, hy, rep⟩ := ih _ rfl _ _ _ _ _ _ ha
      refine ⟨M, y, τ, Y, V, E, hM, inl hV, hy, fun j₁ z σ₁ Y₁ V₁ Q E₁ t hj r => ?_⟩
      obtain ⟨X₁, W₁, T₁, q⟩ := rep j₁ z σ₁ Y₁ V₁ Q E₁ t hj r
      exact ⟨_, _, _, (q.toStep.later (hw.split hS _) _).look _, .step q.den (q.type.trans hty) hf hs hs' hw, rfl,
        by have := q.less; simp only [rank]; omega,
        q.trace⟩
  case ctx_call_left ih =>
    cases h with
    | call ha hc hs hap hr hd =>
      obtain ⟨M, y, τ, Y, V, E, hM, hV, hy, rep⟩ := ih _ rfl _ _ _ _ _ _ ha
      refine ⟨M, y, τ, Y, V, E, hM, inl (inl hV), hy, fun j₁ z σ₁ Y₁ V₁ Q E₁ t hj r => ?_⟩
      obtain ⟨X₁, W₁, T₁, q⟩ := rep j₁ z σ₁ Y₁ V₁ Q E₁ t hj r
      obtain ⟨h₁, h₂, h₃, h₄⟩ := q.both_left hS (ha.facts hS).1 q.den (hs.cong hS) (hs.facts hS).2 hap q.trace
      exact ⟨_, _, _, h₄.later hd _, .call q.den (by rw [q.type]; exact hc) (h₁.mono hj) h₂
        (by rw [h₃]; exact hr) (hd.mono h₄.writes (id' _)), rfl,
        by have := q.less; simp only [rank]; omega,
        first (first q.trace _) _⟩
  case ctx_call_right ih =>
    cases h with
    | call ha hc hs hap hr hd =>
      obtain ⟨M, y, τ, Y, V, E, hM, hV, hy, rep⟩ := ih _ _ _ _ _ _ _ hs
      refine ⟨M, y, τ, Y, V, E, hM, inl (inr hV), hy, fun j₁ z σ₁ Y₁ V₁ Q E₁ t hj r => ?_⟩
      obtain ⟨X₁, W₁, T₁, q, hz, hr', ht⟩ := rep j₁ z σ₁ Y₁ V₁ Q E₁ t hj r
      obtain ⟨h₁, h₂, h₃, h₄⟩ := q.both_right (hs.facts hS).1 (ha.cong hS) hap ht
      exact ⟨_, _, _, h₄.later hd _, .call (h₁.mono hj) hc hz h₂
        (by rw [h₃]; exact hr) (hd.mono h₄.writes (id' _)), rfl,
        by simp only [rank]; omega,
        first (hap.second ht) _⟩
  all_goals cases h

end LCC.Cfrontend.C2CProof.Objects
