/-
  Equality of trees up to names, spelling and source locations. Rename
  changes names and keeps stamps. Two statements that pass the test have
  equal results in every store, so the test needs no notion of a run.
  Only forms that ScalarSemantics gives a meaning to pass it.
-/
import LCC.Cparser.ScalarFlat
import LCC.Cparser.ScalarShape

namespace LCC.Cparser.CSemantics.Scalars

def sameType (t u : C.typ) : Bool :=
  match t, u with
  | .TInt k [], .TInt l [] => k == l
  | _, _ => false

theorem sameType_eq {t u : C.typ} (h : sameType t u) : t = u := by
  unfold sameType at h
  split at h
  · rw [beq_iff_eq] at h; rw [h]
  · contradiction

/-- Parameters agree in number and types. -/
def sameTypes : List (C.ident × C.typ) → List (C.ident × C.typ) → Bool
  | [], [] => true
  | (_, t) :: ps, (_, u) :: qs => sameType t u && sameTypes ps qs
  | _, _ => false

theorem sameTypes_eq : ∀ {ps qs}, sameTypes ps qs → ps.map Prod.snd = qs.map Prod.snd
  | [], [], _ => rfl
  | (_, t) :: ps, (_, u) :: qs, h => by
      simp only [sameTypes, Bool.and_eq_true] at h
      simp only [List.map_cons, sameType_eq h.1, sameTypes_eq h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [sameTypes] at h

mutual
def sameExp : C.exp → C.exp → Bool
  | .mk (.EConst (.CInt n k _)) t, .mk (.EConst (.CInt n' k' _)) t' =>
      n == n' && k == k' && sameType t t'
  | .mk (.EVar id) t, .mk (.EVar id') t' => id.stamp == id'.stamp && sameType t t'
  | .mk (.EUnop op e) t, .mk (.EUnop op' e') t' => op == op' && sameExp e e' && sameType t t'
  | .mk (.EBinop op a b u) t, .mk (.EBinop op' a' b' u') t' =>
      op == op' && sameExp a a' && sameExp b b' && sameType u u' && sameType t t'
  | .mk (.EConditional c a b) t, .mk (.EConditional c' a' b') t' =>
      sameExp c c' && sameExp a a' && sameExp b b' && sameType t t'
  | .mk (.ECast u e) t, .mk (.ECast u' e') t' => sameType u u' && sameExp e e' && sameType t t'
  | .mk (.ECall (.mk (.EVar id) (.TFun _ (some ps) false [])) as) t,
    .mk (.ECall (.mk (.EVar id') (.TFun _ (some qs) false [])) bs) t' =>
      id.stamp == id'.stamp && sameTypes ps qs && sameArgs as bs && sameType t t'
  | _, _ => false

def sameArgs : List C.exp → List C.exp → Bool
  | [], [] => true
  | a :: as, b :: bs => sameExp a b && sameArgs as bs
  | _, _ => false
end

/-- What the semantics can tell apart. -/
structure Alike (a b : C.exp) : Prop where
  type : a.etyp = b.etyp
  place : place a = place b
  vars : vars a = vars b
  writes : writes a = writes b
  eval : ∀ φ ρ, evalExp φ ρ a = evalExp φ ρ b

theorem Alike.apart {a b a' b' : C.exp} (h : Alike a a') (k : Alike b b') :
    apart a b = apart a' b' := by
  simp only [Scalars.apart, h.vars, h.writes, k.vars, k.writes]

structure AlikeList (as bs : List C.exp) : Prop where
  vars : varsList as = varsList bs
  writes : writesList as = writesList bs
  apartWith : ∀ {a b}, Alike a b → as.all (apart a) = bs.all (apart b)
  apart : apartAll as = apartAll bs
  eval : ∀ φ ρ ts, evalArgs φ ρ as ts = evalArgs φ ρ bs ts

theorem same_alike : (∀ a b, sameExp a b → Alike a b) ∧
    (∀ as bs, sameArgs as bs → AlikeList as bs) := by
  apply sameExp.mutual_induct (motive_1 := fun a b => sameExp a b → Alike a b)
    (motive_2 := fun as bs => sameArgs as bs → AlikeList as bs)
  case case1 =>
    intro n k _ t n' k' _ t' h
    simp only [sameExp, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    exact ⟨sameType_eq h, rfl, by simp only [vars], by simp only [writes],
      fun _ _ => by simp only [evalExp]⟩
  case case2 =>
    intro id t id' t' h
    simp only [sameExp, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hi, h⟩ := h
    exact ⟨sameType_eq h, by simp only [place, hi], by simp only [vars, hi], by simp only [writes],
      fun _ _ => by simp only [evalExp, hi]⟩
  case case3 =>
    intro op e t op' e' t' ih h
    simp only [sameExp, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, h⟩, ht⟩ := h
    have he := ih h
    exact ⟨sameType_eq ht, rfl, by simp only [vars, he.vars],
      by simp only [writes, he.writes, he.place],
      fun _ _ => by simp only [evalExp, he.eval, he.type, he.place]⟩
  case case4 =>
    intro op a b u t op' a' b' u' t' iha ihb h
    simp only [sameExp, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨rfl, ha⟩, hb⟩, hu⟩, ht⟩ := h
    have ha := iha ha
    have hb := ihb hb
    cases sameType_eq hu
    exact ⟨sameType_eq ht, rfl, by simp only [vars, ha.vars, hb.vars],
      by simp only [writes, ha.writes, hb.writes, ha.place],
      fun _ _ => by
        simp only [evalExp, ha.eval, ha.type, ha.place, hb.eval, hb.type, hb.writes, ha.apart hb]⟩
  case case5 =>
    intro c a b t c' a' b' t' ihc iha ihb h
    simp only [sameExp, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hc, ha⟩, hb⟩, ht⟩ := h
    have hc := ihc hc
    have ha := iha ha
    have hb := ihb hb
    cases sameType_eq ht
    exact ⟨rfl, rfl, by simp only [vars, hc.vars, ha.vars, hb.vars],
      by simp only [writes, hc.writes, ha.writes, hb.writes],
      fun _ _ => by simp only [evalExp, hc.eval, hc.type, ha.eval, ha.type, hb.eval, hb.type]⟩
  case case6 =>
    intro u e t u' e' t' ih h
    simp only [sameExp, Bool.and_eq_true] at h
    obtain ⟨⟨hu, he⟩, ht⟩ := h
    have he := ih he
    cases sameType_eq hu
    exact ⟨sameType_eq ht, rfl, by simp only [vars, he.vars], by simp only [writes, he.writes],
      fun _ _ => by simp only [evalExp, he.eval, he.type]⟩
  case case7 =>
    intro id _ ps as t id' _ qs bs t' ih h
    simp only [sameExp, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨hi, hp⟩, ha⟩, ht⟩ := h
    have ha := ih ha
    exact ⟨sameType_eq ht, rfl, by simp only [vars, ha.vars], by simp only [writes, ha.writes],
      fun _ _ => by simp only [evalExp, ha.eval, ha.apart, sameTypes_eq hp, hi]⟩
  case case8 =>
    intro a b h₁ h₂ h₃ h₄ h₅ h₆ h₇ h
    rw [sameExp.eq_8 a b h₁ h₂ h₃ h₄ h₅ h₆ h₇] at h
    contradiction
  case case9 => intro _; exact ⟨rfl, rfl, fun _ => rfl, rfl, fun _ _ _ => rfl⟩
  case case10 =>
    intro a as b bs iha ihas h
    simp only [sameArgs, Bool.and_eq_true] at h
    have ha := iha h.1
    have hs := ihas h.2
    refine ⟨by simp only [varsList, ha.vars, hs.vars],
      by simp only [writesList, ha.writes, hs.writes], fun hc => ?_, ?_, fun φ ρ ts => ?_⟩
    · simp only [List.all_cons, hc.apart ha, hs.apartWith hc]
    · simp only [apartAll, hs.apartWith ha, hs.apart]
    · cases ts <;> simp only [evalArgs, ha.eval, ha.type, hs.eval]
  case case11 =>
    intro as bs h₁ h₂ h
    rw [sameArgs.eq_3 as bs h₁ h₂] at h
    contradiction

theorem sameExp_alike {a b : C.exp} (h : sameExp a b) : Alike a b := same_alike.1 a b h

/-! ## Statements -/

def sameLabel : C.slabel → C.slabel → Bool
  | .Slabel l, .Slabel l' => l == l'
  | .Scase _ n, .Scase _ n' => n == n'
  | .Sdefault, .Sdefault => true
  | _, _ => false

theorem sameLabel_hits {l l' : C.slabel} (h : sameLabel l l') (t : Target) :
    t.hits l = t.hits l' := by
  unfold sameLabel at h
  split at h <;> first
    | contradiction
    | (rw [beq_iff_eq] at h; subst h; cases t <;> rfl)
    | rfl

def sameClause : C.stmt → C.stmt → Bool
  | .mk .Sskip _, .mk .Sskip _ => true
  | .mk (.Sdo e) _, .mk (.Sdo e') _ => sameExp e e'
  | _, _ => false

theorem sameClause_action {i i' : C.stmt} (h : sameClause i i') (φ : Oracle) (ρ : Store) :
    action φ ρ i = action φ ρ i' := by
  unfold sameClause at h
  split at h
  · rfl
  · simp only [action, (sameExp_alike h).eval]
  · contradiction

mutual
/-- Normal forms agree. A form that `flat` never produces is refused. -/
def sameStmt : C.stmt → C.stmt → Bool
  | .mk .Sskip _, .mk .Sskip _ => true
  | .mk (.Sdo e) _, .mk (.Sdo e') _ => sameExp e e'
  | .mk (.Sreturn (some e)) _, .mk (.Sreturn (some e')) _ => sameExp e e'
  | .mk .Sbreak _, .mk .Sbreak _ => true
  | .mk .Scontinue _, .mk .Scontinue _ => true
  | .mk (.Sgoto l) _, .mk (.Sgoto l') _ => l == l'
  | .mk (.Slabeled l s) _, .mk (.Slabeled l' s') _ => sameLabel l l' && sameStmt s s'
  | .mk (.Sif a s t) _, .mk (.Sif a' s' t') _ => sameExp a a' && sameStmt s s' && sameStmt t t'
  | .mk (.Swhile a b) _, .mk (.Swhile a' b') _ => sameExp a a' && sameStmt b b'
  | .mk (.Sdowhile b a) _, .mk (.Sdowhile b' a') _ => sameExp a a' && sameStmt b b'
  | .mk (.Sfor i a j b) _, .mk (.Sfor i' a' j' b') _ =>
      sameClause i i' && sameExp a a' && sameClause j j' && sameStmt b b'
  | .mk (.Sswitch e b) _, .mk (.Sswitch e' b') _ => sameExp e e' && sameStmt b b'
  | .mk (.Sblock ss) _, .mk (.Sblock ss') _ => sameList ss ss'
  | _, _ => false

def sameList : List C.stmt → List C.stmt → Bool
  | [], [] => true
  | s :: ss, s' :: ss' => sameStmt s s' && sameList ss ss'
  | _, _ => false
end

structure AlikeStmt (s s' : C.stmt) : Prop where
  run : ∀ φ R n ρ, run φ R n ρ s = run φ R n ρ s'
  resume : ∀ φ R n t ρ, resume φ R n t ρ s = resume φ R n t ρ s'
  holds : ∀ t, holds t s = holds t s'
  locals : ∀ ss, locals (s :: ss) = locals ss
  locals' : ∀ ss, Scalars.locals (s' :: ss) = Scalars.locals ss

structure AlikeStmts (ss ss' : List C.stmt) : Prop where
  run : ∀ φ R n ρ, runList φ R n ρ ss = runList φ R n ρ ss'
  resume : ∀ φ R n t ρ, resumeList φ R n t ρ ss = resumeList φ R n t ρ ss'
  holds : ∀ t, holdsList t ss = holdsList t ss'
  locals : locals ss = locals ss'

theorem Alike.test {a b : C.exp} (h : Alike a b) (φ : Oracle) : test φ a = test φ b := by
  funext ρ; simp only [Scalars.test, h.eval, h.type]

theorem statements_alike : (∀ s s', sameStmt s s' → AlikeStmt s s') ∧
    (∀ ss ss', sameList ss ss' → AlikeStmts ss ss') := by
  apply sameStmt.mutual_induct (motive_1 := fun s s' => sameStmt s s' → AlikeStmt s s')
    (motive_2 := fun ss ss' => sameList ss ss' → AlikeStmts ss ss')
  case case1 =>
    intro _ _ _
    constructor <;> intros <;> simp only [Scalars.run, Scalars.resume, Scalars.holds, Scalars.locals]
  case case2 =>
    intro e _ e' _ h
    simp only [sameStmt] at h
    have he := sameExp_alike h
    constructor <;> intros <;>
      simp only [Scalars.run, Scalars.resume, Scalars.holds, Scalars.locals, he.eval]
  case case3 =>
    intro e _ e' _ h
    simp only [sameStmt] at h
    have he := sameExp_alike h
    constructor <;> intros <;>
      simp only [Scalars.run, Scalars.resume, Scalars.holds, Scalars.locals, he.eval, he.type]
  case case4 =>
    intro _ _ _
    constructor <;> intros <;> simp only [Scalars.run, Scalars.resume, Scalars.holds, Scalars.locals]
  case case5 =>
    intro _ _ _
    constructor <;> intros <;> simp only [Scalars.run, Scalars.resume, Scalars.holds, Scalars.locals]
  case case6 =>
    intro l _ l' _ h
    simp only [sameStmt, beq_iff_eq] at h
    subst h
    constructor <;> intros <;> simp only [Scalars.run, Scalars.resume, Scalars.holds, Scalars.locals]
  case case7 =>
    intro l s _ l' s' _ ih h
    simp only [sameStmt, Bool.and_eq_true] at h
    have hl := sameLabel_hits h.1
    have hs := ih h.2
    constructor <;> intros <;> simp only [Scalars.run, Scalars.resume, Scalars.holds,
      Scalars.locals, hl, hs.run, hs.resume, hs.holds]
  case case8 =>
    intro a s t _ a' s' t' _ ihs iht h
    simp only [sameStmt, Bool.and_eq_true] at h
    have ha := sameExp_alike h.1.1
    have hs := ihs h.1.2
    have ht := iht h.2
    constructor <;> intros <;> simp only [Scalars.run, Scalars.resume, Scalars.holds,
      Scalars.locals, ha.test, hs.run, hs.resume, hs.holds, ht.run, ht.resume, ht.holds]
  case case9 =>
    intro a b _ a' b' _ ih h
    simp only [sameStmt, Bool.and_eq_true] at h
    have ha := sameExp_alike h.1
    have hs := ih h.2
    constructor <;> intros <;> simp only [Scalars.run, Scalars.resume, Scalars.holds,
      Scalars.locals, ha.test, hs.run, hs.resume, hs.holds]
  case case10 =>
    intro b a _ b' a' _ ih h
    simp only [sameStmt, Bool.and_eq_true] at h
    have ha := sameExp_alike h.1
    have hs := ih h.2
    constructor <;> intros <;> simp only [Scalars.run, Scalars.resume, Scalars.holds,
      Scalars.locals, ha.test, hs.run, hs.resume, hs.holds]
  case case11 =>
    intro i a j b _ i' a' j' b' _ ih h
    simp only [sameStmt, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hi, ha⟩, hj⟩, hb⟩ := h
    have ha := sameExp_alike ha
    have hs := ih hb
    constructor <;> intros <;> simp only [Scalars.run, Scalars.resume, Scalars.holds,
      Scalars.locals, ha.test, hs.run, hs.resume, hs.holds, sameClause_action hi,
      sameClause_action hj]
  case case12 =>
    intro e b _ e' b' _ ih h
    simp only [sameStmt, Bool.and_eq_true] at h
    have he := sameExp_alike h.1
    have hs := ih h.2
    constructor <;> intros <;> simp only [Scalars.run, Scalars.resume, Scalars.holds,
      Scalars.locals, he.eval, he.type, hs.resume, hs.holds, select]
  case case13 =>
    intro ss _ ss' _ ih h
    simp only [sameStmt] at h
    have hs := ih h
    have hv : leave ss = leave ss' := by
      funext o; cases o <;> simp only [leave, hs.locals, hs.holds]
    constructor <;> intros <;> simp only [Scalars.run, Scalars.resume, Scalars.holds,
      Scalars.locals, hs.run, hs.resume, hs.holds, hs.locals, hv]
  case case14 =>
    intro s s' h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h
    rw [sameStmt.eq_14 s s' h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃] at h
    contradiction
  case case15 => intro _; exact ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ => rfl, rfl⟩
  case case16 =>
    intro s ss s' ss' ih ihs h
    simp only [sameList, Bool.and_eq_true] at h
    have hs := ih h.1
    have hl := ihs h.2
    constructor
    · intros; simp only [runList, hs.run, hl.run]
    · intros; simp only [resumeList, hs.resume, hs.holds, hl.run, hl.resume]
    · intros; simp only [holdsList, hs.holds, hl.holds]
    · rw [hs.locals, hs.locals', hl.locals]
  case case17 =>
    intro ss ss' h₁ h₂ h
    rw [sameList.eq_3 ss ss' h₁ h₂] at h
    contradiction

theorem sameList_alike {ss ss' : List C.stmt} (h : sameList ss ss') : AlikeStmts ss ss' :=
  statements_alike.2 ss ss' h

end LCC.Cparser.CSemantics.Scalars
