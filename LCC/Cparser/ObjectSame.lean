/-
  Equality of trees for the semantics of objects, up to names, spelling,
  locations and typedefs. The two trees come with their own names: types
  are compared after the conversion to CompCert C. Trees that pass the
  test have equal results in every memory.
-/
import LCC.Cparser.ObjectCall
import LCC.Cparser.ScalarSame

namespace LCC.Cparser.CSemantics.Objects
open Scalars (Target select holds holdsList sameLabel sameLabel_hits)

def sameType (N N' : Names) (t u : C.typ) : Bool := N.type t == N'.type u

/-- Corresponding local objects of two functions, by stamp. -/
abbrev Stamps := List (Nat × Nat)

/-- The same local object, or the same global. -/
def sameVar (ρ : Stamps) (i j : Nat) : Bool :=
  match ρ.lookup i with
  | some k => k == j
  | none => i == j && !(ρ.map (·.2)).contains j

def other (ρ : Stamps) (i : Nat) : Nat := (ρ.lookup i).getD i

theorem stamp_mem {α} : ∀ {l : List (Nat × α)} {i : Nat} {a : α}, l.lookup i = some a → (i, a) ∈ l
  | (k, c) :: l, i, a, h => by
      rw [List.lookup_cons] at h
      split at h
      · rename_i hk; cases h; rw [beq_iff_eq] at hk; rw [hk]; exact .head _
      · exact .tail _ (stamp_mem h)

theorem pairs_inj : ∀ {ρ : Stamps}, (ρ.map (·.2)).Nodup → ∀ {i j k}, (i, k) ∈ ρ → (j, k) ∈ ρ → i = j
  | (a, b) :: ρ, h, i, j, k, hi, hj => by
      simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at h
      rcases List.mem_cons.mp hi with hi | hi <;> rcases List.mem_cons.mp hj with hj | hj
      · cases hi; cases hj; rfl
      · cases hi; exact absurd rfl (h.1 _ hj)
      · cases hj; exact absurd rfl (h.1 _ hi)
      · exact pairs_inj h.2 hi hj

/-- Corresponding names find corresponding entries. -/
theorem lookup_other {α} {ρ : Stamps} (hρ : (ρ.map (·.2)).Nodup) {i j : Nat} (h : sameVar ρ i j) :
    ∀ {l : List (Nat × α)}, (∀ s ∈ l, (ρ.lookup s.1).isSome) →
      (l.map fun s => (other ρ s.1, s.2)).lookup j = l.lookup i
  | [], _ => rfl
  | (k, a) :: l, hl => by
      have ih := lookup_other hρ h fun s hs => hl s (.tail _ hs)
      obtain ⟨k', hk⟩ := Option.isSome_iff_exists.mp (hl _ (.head _))
      have hkey : (j == k') = (i == k) := by
        rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
        unfold sameVar at h
        split at h
        · rename_i j' hi
          rw [beq_iff_eq] at h
          subst h
          constructor
          · rintro rfl; exact pairs_inj hρ (stamp_mem hi) (stamp_mem hk)
          · rintro rfl; rw [hi] at hk; exact Option.some.inj hk
        · rename_i hi
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', ← Bool.not_eq_true,
            List.contains_iff_mem, List.mem_map, not_exists, not_and] at h
          constructor
          · rintro rfl; exact absurd rfl (h.2 _ (stamp_mem hk))
          · rintro rfl; rw [hi] at hk; contradiction
      rw [List.map_cons, List.lookup_cons, List.lookup_cons, ih]
      simp only [other, hk, Option.getD_some, hkey]

theorem lookup_isSome {α} {i : Nat} : ∀ {l : List (Nat × α)}, (l.lookup i).isSome ↔ i ∈ l.map (·.1)
  | [] => by simp
  | (k, a) :: l => by
      rw [List.lookup_cons]
      split
      · rename_i h; simp [beq_iff_eq.mp h]
      · rename_i h
        rw [lookup_isSome, List.map_cons, List.mem_cons]
        exact ⟨.inr, fun h' => h'.resolve_left fun he => by simp [he] at h⟩

mutual
def sameExp (N N' : Names) (ρ : Stamps) : C.exp → C.exp → Bool
  | .mk (.EConst (.CInt n k _)) t, .mk (.EConst (.CInt n' k' _)) t' =>
      n == n' && k == k' && sameType N N' t t'
  | .mk (.EConst c) t, .mk (.EConst c') t' => c == c' && sameType N N' t t'
  | .mk (.ESizeof u) t, .mk (.ESizeof u') t' => sameType N N' u u' && sameType N N' t t'
  | .mk (.EAlignof u) t, .mk (.EAlignof u') t' => sameType N N' u u' && sameType N N' t t'
  | .mk (.EVar id) t, .mk (.EVar id') t' => sameVar ρ id.stamp id'.stamp && sameType N N' t t'
  | .mk (.EUnop op e) t, .mk (.EUnop op' e') t' =>
      op == op' && sameExp N N' ρ e e' && sameType N N' t t'
  | .mk (.EBinop op a b u) t, .mk (.EBinop op' a' b' u') t' =>
      op == op' && sameExp N N' ρ a a' && sameExp N N' ρ b b' && sameType N N' u u' && sameType N N' t t'
  | .mk (.EConditional c a b) t, .mk (.EConditional c' a' b') t' =>
      sameExp N N' ρ c c' && sameExp N N' ρ a a' && sameExp N N' ρ b b' && sameType N N' t t'
  | .mk (.ECast u e) t, .mk (.ECast u' e') t' =>
      sameType N N' u u' && sameExp N N' ρ e e' && sameType N N' t t'
  | .mk (.ECall f as) t, .mk (.ECall f' as') t' =>
      sameExp N N' ρ f f' && sameArgs N N' ρ as as' && sameType N N' t t'
  | _, _ => false

def sameArgs (N N' : Names) (ρ : Stamps) : List C.exp → List C.exp → Bool
  | [], [] => true
  | a :: as, b :: bs => sameExp N N' ρ a b && sameArgs N N' ρ as bs
  | _, _ => false
end

theorem further_map (Γ : Ctx) (t : Ctypes.type) (args : List C.exp) : Γ.further t args =
    match Cop.classify_fun t with
    | .fun_case_f ts _ cc =>
        if cc.cc_vararg.isSome then ((args.map fun e => Γ.names.type e.etyp).drop ts.length).mapM
          fun u => u.map Ctypes.default_argument_conversion
        else some []
    | .fun_default => some [] := by
  unfold Ctx.further
  cases Cop.classify_fun t with
  | fun_default => rfl
  | fun_case_f ts r cc => dsimp only; rw [← List.map_drop, List.mapM_map]; rfl

/-- The other names in the same place. -/
def Ctx.renamed (Γ : Ctx) (N : Names) (ρ : Stamps) : Ctx :=
  { Γ with names := N, slots := Γ.slots.map fun s => (other ρ s.1, s.2) }

structure Ctx.Fits (Γ : Ctx) (N : Names) (ρ : Stamps) : Prop where
  names : Γ.names = N
  keys : Γ.slots.map (·.1) = ρ.map (·.1)

theorem Ctx.Fits.find {Γ : Ctx} {N : Names} {ρ : Stamps} (h : Γ.Fits N ρ) (hρ : (ρ.map (·.2)).Nodup)
    (N' : Names) {i j : Nat} (hv : sameVar ρ i j) : (Γ.renamed N' ρ).find j = Γ.find i := by
  simp only [Ctx.find, Ctx.renamed]
  rw [lookup_other hρ hv fun s hs => lookup_isSome.mpr (h.keys ▸ List.mem_map_of_mem hs)]
  cases hl : Γ.slots.lookup i with
  | some => rfl
  | none =>
    unfold sameVar at hv
    split at hv
    · rename_i hi
      have := lookup_isSome.mpr (h.keys ▸ lookup_isSome.mp (Option.isSome_iff_exists.mpr ⟨_, hi⟩))
      rw [hl] at this
      contradiction
    · simp only [Bool.and_eq_true, beq_iff_eq] at hv
      rw [hv.1]

/-- What the semantics can tell apart. -/
structure Alike (N N' : Names) (ρ : Stamps) (a b : C.exp) : Prop where
  type : N'.type b.etyp = N.type a.etyp
  eval : ∀ Γ m, Γ.Fits N ρ → eval (Γ.renamed N' ρ) m b = eval Γ m a

structure AlikeList (N N' : Names) (ρ : Stamps) (as bs : List C.exp) : Prop where
  types : bs.map (fun e => N'.type e.etyp) = as.map (fun e => N.type e.etyp)
  eval : ∀ Γ m ts, Γ.Fits N ρ → evalArgs (Γ.renamed N' ρ) m bs ts = evalArgs Γ m as ts

variable {N N' : Names} {ρ : Stamps}

theorem sameType_eq {t u : C.typ} (h : sameType N N' t u) : N'.type u = N.type t :=
  (beq_iff_eq.mp h).symm

theorem same_alike (hK : N'.toComposites = N.toComposites) (hρ : (ρ.map (·.2)).Nodup) :
    (∀ a b, sameExp N N' ρ a b → Alike N N' ρ a b) ∧
    (∀ as bs, sameArgs N N' ρ as bs → AlikeList N N' ρ as bs) := by
  have henv : N'.env = N.env := congrArg Composites.env hK
  have hsize : ∀ t, N'.size t = N.size t := fun t => by simp only [hK]
  apply sameExp.mutual_induct (motive_1 := fun a b => sameExp N N' ρ a b → Alike N N' ρ a b)
    (motive_2 := fun as bs => sameArgs N N' ρ as bs → AlikeList N N' ρ as bs)
  case case1 =>
    intro n k _ t n' k' _ t' h
    simp only [sameExp, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    exact ⟨sameType_eq h, fun _ _ _ => by simp only [eval]⟩
  case case2 =>
    intro c t c' t' hn h
    rw [sameExp] at h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, h⟩ := h
      exact ⟨sameType_eq h, fun _ _ _ => by cases c <;> simp only [eval, Ctx.renamed]⟩
    · exact hn
  case case3 =>
    intro u t u' t' h
    simp only [sameExp, Bool.and_eq_true] at h
    refine ⟨sameType_eq h.2, fun Γ m hΓ => ?_⟩
    obtain ⟨hN, hs⟩ := hΓ; subst hN
    simp only [eval, Ctx.renamed, sameType_eq h.1, hsize]
  case case4 =>
    intro u t u' t' h
    simp only [sameExp, Bool.and_eq_true] at h
    refine ⟨sameType_eq h.2, fun Γ m hΓ => ?_⟩
    obtain ⟨hN, hs⟩ := hΓ; subst hN
    simp only [eval, Ctx.renamed, sameType_eq h.1, henv]
  case case5 =>
    intro id t id' t' h
    simp only [sameExp, Bool.and_eq_true] at h
    exact ⟨sameType_eq h.2, fun Γ m hΓ => by
      simp only [eval, hΓ.find hρ N' h.1]⟩
  case case6 =>
    intro op e t op' e' t' ih h
    simp only [sameExp, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, h⟩, ht⟩ := h
    have he := ih h
    refine ⟨sameType_eq ht, fun Γ m hΓ => ?_⟩
    simp only [eval, he.eval Γ m hΓ]
    obtain ⟨hN, hs⟩ := hΓ; subst hN
    simp only [Ctx.type, Ctx.renamed, he.type, hK]
  case case7 =>
    intro op a b u t op' a' b' u' t' iha ihb h
    simp only [sameExp, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨rfl, ha⟩, hb⟩, hu⟩, ht⟩ := h
    have ha := iha ha
    have hb := ihb hb
    refine ⟨sameType_eq ht, fun Γ m hΓ => ?_⟩
    simp only [eval, ha.eval Γ _ hΓ, hb.eval Γ _ hΓ]
    obtain ⟨hN, hs⟩ := hΓ; subst hN
    simp only [Ctx.type, Ctx.renamed, ha.type, hb.type, sameType_eq hu, hK]
  case case8 =>
    intro c a b t c' a' b' t' ihc iha ihb h
    simp only [sameExp, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hc, ha⟩, hb⟩, ht⟩ := h
    have hc := ihc hc
    have ha := iha ha
    have hb := ihb hb
    refine ⟨sameType_eq ht, fun Γ m hΓ => ?_⟩
    simp only [eval, hc.eval Γ _ hΓ, ha.eval Γ _ hΓ, hb.eval Γ _ hΓ]
    obtain ⟨hN, hs⟩ := hΓ; subst hN
    simp only [Ctx.type, Ctx.renamed, hc.type, ha.type, hb.type, sameType_eq ht, hK]
  case case9 =>
    intro u e t u' e' t' ih h
    simp only [sameExp, Bool.and_eq_true] at h
    obtain ⟨⟨hu, he⟩, ht⟩ := h
    have he := ih he
    refine ⟨sameType_eq ht, fun Γ m hΓ => ?_⟩
    simp only [eval, he.eval Γ _ hΓ]
    obtain ⟨hN, hs⟩ := hΓ; subst hN
    simp only [Ctx.type, Ctx.renamed, he.type, sameType_eq hu, hK]
  case case10 =>
    intro f as t f' as' t' ihf iha h
    simp only [sameExp, Bool.and_eq_true] at h
    obtain ⟨⟨hf, ha⟩, ht⟩ := h
    have hf := ihf hf
    have ha := iha ha
    refine ⟨sameType_eq ht, fun Γ m hΓ => ?_⟩
    simp only [eval, hf.eval Γ _ hΓ, ha.eval Γ _ _ hΓ, further_map]
    obtain ⟨hN, hs⟩ := hΓ; subst hN
    simp only [Ctx.type, Ctx.renamed, hf.type, ha.types, hK]
  case case11 =>
    intro a b h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h
    rw [sameExp.eq_11 N N' ρ a b h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀] at h
    contradiction
  case case12 => intro _; exact ⟨rfl, fun _ _ ts _ => by cases ts <;> simp only [evalArgs]⟩
  case case13 =>
    intro a as b bs iha ihas h
    simp only [sameArgs, Bool.and_eq_true] at h
    have ha := iha h.1
    have hs := ihas h.2
    refine ⟨by simp only [List.map_cons, ha.type, hs.types], fun Γ m ts hΓ => ?_⟩
    cases ts with
    | nil => simp only [evalArgs]
    | cons t ts =>
      simp only [evalArgs, ha.eval Γ _ hΓ, hs.eval Γ _ _ hΓ]
      obtain ⟨hN, hs⟩ := hΓ; subst hN
      simp only [Ctx.type, Ctx.renamed, ha.type, hK]
  case case14 =>
    intro as bs h₁ h₂ h
    rw [sameArgs.eq_3 N N' ρ as bs h₁ h₂] at h
    contradiction

theorem sameExp_alike (hK : N'.toComposites = N.toComposites) (hρ : (ρ.map (·.2)).Nodup) {a b : C.exp} (h : sameExp N N' ρ a b) :
    Alike N N' ρ a b := (same_alike hK hρ).1 a b h

namespace Alike
variable (hK : N'.toComposites = N.toComposites) {a b : C.exp} (h : Alike N N' ρ a b) {Γ : Ctx}
  (hΓ : Γ.Fits N ρ)
include hK h hΓ

theorem value (m : Mem) : value (Γ.renamed N' ρ) m b = value Γ m a := by
  simp only [Objects.value, h.eval Γ _ hΓ]
  obtain ⟨hN, hs⟩ := hΓ; subst hN
  simp only [Ctx.type, Ctx.renamed, h.type, hK]

theorem discard (hc : counts N' b = counts N a) (m : Mem) : discard (Γ.renamed N' ρ) m b = discard Γ m a := by
  simp only [Objects.discard, h.value hK hΓ]
  obtain ⟨hN, hs⟩ := hΓ; subst hN
  simp only [Ctx.renamed, hc]

theorem valueAt (t : Ctypes.type) (m : Mem) : valueAt (Γ.renamed N' ρ) t m b = valueAt Γ t m a := by
  simp only [Objects.valueAt, h.eval Γ _ hΓ]
  obtain ⟨hN, hs⟩ := hΓ; subst hN
  simp only [Ctx.type, Ctx.renamed, h.type, hK]

theorem test (m : Mem) : test (Γ.renamed N' ρ) m b = test Γ m a := by
  simp only [Objects.test, h.eval Γ _ hΓ]
  obtain ⟨hN, hs⟩ := hΓ; subst hN
  simp only [Ctx.type, Ctx.renamed, h.type, hK]

omit hK in
theorem ctype : (Γ.renamed N' ρ).type b = Γ.type a := by
  obtain ⟨hN, hs⟩ := hΓ; subst hN; exact h.type

end Alike

/-- The same expressions count. -/
theorem sameExp_counts {e e' : C.exp} (h : sameExp N N' ρ e e') : counts N' e' = counts N e := by
  rcases e with ⟨d, t⟩
  rcases e' with ⟨d', t'⟩
  cases d <;> cases d' <;> try (first | rfl | (simp [sameExp] at h; done))
  rename_i op a op' a'
  rcases a with ⟨da, ta⟩
  rcases a' with ⟨da', ta'⟩
  cases da <;> cases da' <;> try (first | rfl | (simp [sameExp] at h; done))
  simp only [sameExp, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨rfl, _, ht⟩, _⟩ := h
  simp only [counts, sameType_eq ht]

/-! ## Statements -/

def sameClause (N N' : Names) (ρ : Stamps) : C.stmt → C.stmt → Bool
  | .mk .Sskip _, .mk .Sskip _ => true
  | .mk (.Sdo e) _, .mk (.Sdo e') _ => sameExp N N' ρ e e'
  | _, _ => false

theorem perform_alike (hK : N'.toComposites = N.toComposites) (hρ : (ρ.map (·.2)).Nodup) {Γ : Ctx} (hΓ : Γ.Fits N ρ) :
    ∀ {es es' : List C.exp}, sameArgs N N' ρ es es' → ∀ m,
      perform (Γ.renamed N' ρ) es' m = perform Γ es m
  | [], [], _, _ => rfl
  | e :: es, e' :: es', h, m => by
      simp only [sameArgs, Bool.and_eq_true] at h
      simp only [perform, (sameExp_alike hK hρ h.1).value hK hΓ, perform_alike hK hρ hΓ h.2]
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp [sameArgs] at h

theorem sameClause_action (hK : N'.toComposites = N.toComposites) (hρ : (ρ.map (·.2)).Nodup) {Γ : Ctx} (hΓ : Γ.Fits N ρ)
    {i i' : C.stmt} (h : sameClause N N' ρ i i') (m : Mem) :
    action (Γ.renamed N' ρ) m i' = action Γ m i := by
  unfold sameClause at h
  split at h
  · rfl
  · simp only [action]
    exact perform_alike hK hρ hΓ (by simpa [sameArgs] using h) m
  · contradiction

mutual
/-- Normal forms agree. A form that `flat` never produces is refused. -/
def sameStmt (N N' : Names) (ρ : Stamps) : C.stmt → C.stmt → Bool
  | .mk .Sskip _, .mk .Sskip _ => true
  | .mk (.Sdo e) _, .mk (.Sdo e') _ => sameExp N N' ρ e e'
  | .mk (.Sreturn none) _, .mk (.Sreturn none) _ => true
  | .mk (.Sreturn (some e)) _, .mk (.Sreturn (some e')) _ => sameExp N N' ρ e e'
  | .mk .Sbreak _, .mk .Sbreak _ => true
  | .mk .Scontinue _, .mk .Scontinue _ => true
  | .mk (.Sgoto l) _, .mk (.Sgoto l') _ => l == l'
  | .mk (.Slabeled l s) _, .mk (.Slabeled l' s') _ => sameLabel l l' && sameStmt N N' ρ s s'
  | .mk (.Sif a s t) _, .mk (.Sif a' s' t') _ =>
      sameExp N N' ρ a a' && sameStmt N N' ρ s s' && sameStmt N N' ρ t t'
  | .mk (.Swhile a b) _, .mk (.Swhile a' b') _ => sameExp N N' ρ a a' && sameStmt N N' ρ b b'
  | .mk (.Sdowhile b a) _, .mk (.Sdowhile b' a') _ => sameExp N N' ρ a a' && sameStmt N N' ρ b b'
  | .mk (.Sfor i a j b) _, .mk (.Sfor i' a' j' b') _ =>
      sameClause N N' ρ i i' && sameExp N N' ρ a a' && sameClause N N' ρ j j' && sameStmt N N' ρ b b'
  | .mk (.Sswitch e b) _, .mk (.Sswitch e' b') _ => sameExp N N' ρ e e' && sameStmt N N' ρ b b'
  | .mk (.Sblock ss) _, .mk (.Sblock ss') _ => sameList N N' ρ ss ss'
  | _, _ => false

def sameList (N N' : Names) (ρ : Stamps) : List C.stmt → List C.stmt → Bool
  | [], [] => true
  | s :: ss, s' :: ss' => sameStmt N N' ρ s s' && sameList N N' ρ ss ss'
  | _, _ => false
end

structure AlikeStmt (N N' : Names) (ρ : Stamps) (s s' : C.stmt) : Prop where
  run : ∀ Γ R n m, Γ.Fits N ρ → run (Γ.renamed N' ρ) R n m s' = run Γ R n m s
  resume : ∀ Γ R n t m, Γ.Fits N ρ → resume (Γ.renamed N' ρ) R n t m s' = resume Γ R n t m s
  holds : ∀ t, holds t s' = holds t s
  locals : ∀ ss, locals (s :: ss) = locals ss
  locals' : ∀ ss, Objects.locals (s' :: ss) = Objects.locals ss

structure AlikeStmts (N N' : Names) (ρ : Stamps) (ss ss' : List C.stmt) : Prop where
  run : ∀ Γ R n m, Γ.Fits N ρ → runList (Γ.renamed N' ρ) R n m ss' = runList Γ R n m ss
  resume : ∀ Γ R n t m, Γ.Fits N ρ → resumeList (Γ.renamed N' ρ) R n t m ss' = resumeList Γ R n t m ss
  holds : ∀ t, holdsList t ss' = holdsList t ss
  locals : locals ss = []
  locals' : Objects.locals ss' = []

theorem statements_alike (hK : N'.toComposites = N.toComposites) (hρ : (ρ.map (·.2)).Nodup) :
    (∀ s s', sameStmt N N' ρ s s' → AlikeStmt N N' ρ s s') ∧
    (∀ ss ss', sameList N N' ρ ss ss' → AlikeStmts N N' ρ ss ss') := by
  apply sameStmt.mutual_induct (motive_1 := fun s s' => sameStmt N N' ρ s s' → AlikeStmt N N' ρ s s')
    (motive_2 := fun ss ss' => sameList N N' ρ ss ss' → AlikeStmts N N' ρ ss ss')
  case case1 =>
    intro _ _ _
    constructor <;> intros <;>
      simp only [Objects.run, Objects.resume, Scalars.holds, Objects.locals]
  case case2 =>
    intro e _ e' _ h
    simp only [sameStmt] at h
    have he := sameExp_alike hK hρ h
    constructor
    · intro Γ R n m hΓ; simp only [Objects.run, he.discard hK hΓ (sameExp_counts h)]
    all_goals intros; simp only [Objects.resume, Scalars.holds, Objects.locals]
  case case3 =>
    intro _ _ _
    constructor <;> intros <;>
      simp only [Objects.run, Objects.resume, Scalars.holds, Objects.locals]
  case case4 =>
    intro e _ e' _ h
    simp only [sameStmt] at h
    have he := sameExp_alike hK hρ h
    constructor
    · intro Γ R n m hΓ; simp only [Objects.run, he.valueAt hK hΓ]
    all_goals intros; simp only [Objects.resume, Scalars.holds, Objects.locals]
  case case5 =>
    intro _ _ _
    constructor <;> intros <;>
      simp only [Objects.run, Objects.resume, Scalars.holds, Objects.locals]
  case case6 =>
    intro _ _ _
    constructor <;> intros <;>
      simp only [Objects.run, Objects.resume, Scalars.holds, Objects.locals]
  case case7 =>
    intro l _ l' _ h
    simp only [sameStmt, beq_iff_eq] at h
    subst h
    constructor <;> intros <;>
      simp only [Objects.run, Objects.resume, Scalars.holds, Objects.locals]
  case case8 =>
    intro l s _ l' s' _ ih h
    simp only [sameStmt, Bool.and_eq_true] at h
    have hl := sameLabel_hits h.1
    have hs := ih h.2
    constructor
    · intro Γ R n m hΓ; simp only [Objects.run, hs.run _ _ _ _ hΓ]
    · intro Γ R n t m hΓ
      simp only [Objects.resume, hs.run _ _ _ _ hΓ, hs.resume _ _ _ _ _ hΓ, hl]
    all_goals intros; simp only [Scalars.holds, Objects.locals, hs.holds, hl]
  case case9 =>
    intro a s t _ a' s' t' _ ihs iht h
    simp only [sameStmt, Bool.and_eq_true] at h
    have ha := sameExp_alike hK hρ h.1.1
    have hs := ihs h.1.2
    have ht := iht h.2
    constructor
    · intro Γ R n m hΓ
      simp only [Objects.run, ha.test hK hΓ, hs.run _ _ _ _ hΓ, ht.run _ _ _ _ hΓ]
    · intro Γ R n t m hΓ
      simp only [Objects.resume, hs.resume _ _ _ _ _ hΓ, ht.resume _ _ _ _ _ hΓ, hs.holds]
    all_goals intros; simp only [Scalars.holds, Objects.locals, hs.holds, ht.holds]
  case case10 =>
    intro a b _ a' b' _ ih h
    simp only [sameStmt, Bool.and_eq_true] at h
    have ha := sameExp_alike hK hρ h.1
    have hs := ih h.2
    constructor
    · intro Γ R n m hΓ; simp only [Objects.run, ha.test hK hΓ, hs.run _ _ _ _ hΓ]
    · intro Γ R n t m hΓ
      simp only [Objects.resume, ha.test hK hΓ, hs.run _ _ _ _ hΓ, hs.resume _ _ _ _ _ hΓ]
    all_goals intros; simp only [Scalars.holds, Objects.locals, hs.holds]
  case case11 =>
    intro b a _ b' a' _ ih h
    simp only [sameStmt, Bool.and_eq_true] at h
    have ha := sameExp_alike hK hρ h.1
    have hs := ih h.2
    constructor
    · intro Γ R n m hΓ; simp only [Objects.run, ha.test hK hΓ, hs.run _ _ _ _ hΓ]
    · intro Γ R n t m hΓ
      simp only [Objects.resume, ha.test hK hΓ, hs.run _ _ _ _ hΓ, hs.resume _ _ _ _ _ hΓ]
    all_goals intros; simp only [Scalars.holds, Objects.locals, hs.holds]
  case case12 =>
    intro i a j b _ i' a' j' b' _ ih h
    simp only [sameStmt, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hi, ha⟩, hj⟩, hb⟩ := h
    have ha := sameExp_alike hK hρ ha
    have hs := ih hb
    constructor
    · intro Γ R n m hΓ
      simp only [Objects.run, ha.test hK hΓ, hs.run _ _ _ _ hΓ, sameClause_action hK hρ hΓ hi,
        sameClause_action hK hρ hΓ hj]
    · intro Γ R n t m hΓ
      simp only [Objects.resume, ha.test hK hΓ, hs.run _ _ _ _ hΓ, hs.resume _ _ _ _ _ hΓ,
        sameClause_action hK hρ hΓ hj]
    all_goals intros; simp only [Scalars.holds, Objects.locals, hs.holds]
  case case13 =>
    intro e b _ e' b' _ ih h
    simp only [sameStmt, Bool.and_eq_true] at h
    have he := sameExp_alike hK hρ h.1
    have hs := ih h.2
    constructor
    · intro Γ R n m hΓ
      simp only [Objects.run, he.value hK hΓ, he.ctype hΓ, hs.resume _ _ _ _ _ hΓ, select, hs.holds]
    · intro Γ R n t m hΓ; simp only [Objects.resume, hs.resume _ _ _ _ _ hΓ]
    all_goals intros; simp only [Scalars.holds, Objects.locals, hs.holds]
  case case14 =>
    intro ss _ ss' _ ih h
    simp only [sameStmt] at h
    have hs := ih h
    have hv : ∀ bs, leave bs ss' = leave bs ss := by
      intro bs; funext o
      rcases o with ⟨o, m, X⟩
      cases o with
      | returned v => cases v <;> rfl
      | _ => simp only [leave, hs.holds]
    constructor
    · intro Γ R n m hΓ
      simp only [Objects.run, hs.locals, hs.locals', hs.run _ _ _ _ hΓ, hv]; rfl
    · intro Γ R n t m hΓ
      simp only [Objects.resume, hs.locals, hs.locals', hs.resume _ _ _ _ _ hΓ, hv]; rfl
    all_goals intros; simp only [Scalars.holds, Objects.locals, hs.holds]
  case case15 =>
    intro s s' h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄ h
    rw [sameStmt.eq_15 N N' ρ s s' h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄] at h
    contradiction
  case case16 =>
    intro _
    exact ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ => rfl, rfl, rfl⟩
  case case17 =>
    intro s ss s' ss' ih ihs h
    simp only [sameList, Bool.and_eq_true] at h
    have hs := ih h.1
    have hl := ihs h.2
    constructor
    · intro Γ R n m hΓ; simp only [runList, hs.run _ _ _ _ hΓ, hl.run _ _ _ _ hΓ]
    · intro Γ R n t m hΓ
      simp only [resumeList, hs.resume _ _ _ _ _ hΓ, hs.holds, hl.run _ _ _ _ hΓ,
        hl.resume _ _ _ _ _ hΓ]
    · intros; simp only [holdsList, hs.holds, hl.holds]
    · rw [hs.locals, hl.locals]
    · rw [hs.locals', hl.locals']
  case case18 =>
    intro ss ss' h₁ h₂ h
    rw [sameList.eq_3 N N' ρ ss ss' h₁ h₂] at h
    contradiction

theorem sameList_alike (hK : N'.toComposites = N.toComposites) (hρ : (ρ.map (·.2)).Nodup) {ss ss' : List C.stmt}
    (h : sameList N N' ρ ss ss') : AlikeStmts N N' ρ ss ss' := (statements_alike hK hρ).2 ss ss' h

end LCC.Cparser.CSemantics.Objects
