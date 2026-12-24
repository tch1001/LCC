/-
  Functions return values in the range of the type of their results. For the
  functions of the unit `return e` converts to this type, and for the external
  ones CompCert asks for it.
-/
import LCC.Cfrontend.C2CObjectPlus
import LCC.Cparser.ObjectLink

namespace LCC.Cfrontend.C2CProof.Objects
open Cparser Ctypes Cop
open Cparser.CSemantics.Objects

/-- If this ends with a result, then `Q` is true of it. -/
def Given (Q : Val → Prop) (r : Option (Out Flow)) : Prop := ∀ v m X, r = some (.returned v, m, X) → Q v

variable {Q : Val → Prop}

theorem Given.bind {α : Type} {r : Option α} {k : α → Option (Out Flow)} (h : ∀ a, r = some a → Given Q (k a)) :
    Given Q (r >>= k) := by
  intro v m X hv
  obtain ⟨a, ha, hv⟩ := bind_some hv
  exact h a ha v m X hv

theorem Given.after {Y : Log} {r : Option (Out Flow)} (h : Given Q r) :
    Given Q (Cparser.CSemantics.Objects.after Y r) := by
  intro v m X hv
  obtain ⟨⟨o, m', Z⟩, hr, hv⟩ := bind_some hv
  cases hv; exact h _ _ _ hr

theorem Given.andThen {r : Out Flow} {k : Mem → Option (Out Flow)} (hr : Given Q (some r)) (hk : ∀ m, Given Q (k m)) :
    Given Q (Cparser.CSemantics.Objects.andThen r k) := by
  obtain ⟨o, m, X⟩ := r
  cases o <;> first | exact (hk m).after | exact hr

theorem Given.again {r : Out Flow} {k : Mem → Option (Out Flow)} (hr : Given Q (some r)) (hk : ∀ m, Given Q (k m)) :
    Given Q (Cparser.CSemantics.Objects.again r k) := by
  obtain ⟨o, m, X⟩ := r
  cases o <;> first | exact (hk m).after | exact hr | (intro _ _ _ h; cases h)

theorem Given.loop {head : Mem → Option (Out Bool)} {body : Mem → Option (Out Flow)} {next : Mem → Option (Out Unit)}
    (hb : ∀ m, Given Q (body m)) : ∀ n m, Given Q (Cparser.CSemantics.Objects.loop head body next n m)
  | 0, _ => by intro _ _ _ h; cases h
  | n+1, m => by
    unfold Cparser.CSemantics.Objects.loop
    refine .bind fun ⟨b, m₁, X⟩ _ => ?_
    dsimp only
    split
    · exact .after (.bind fun r hr => .again (hr ▸ hb m₁) fun m₂ => .bind fun _ _ => (Given.loop hb n _).after)
    · intro _ _ _ h; cases h

theorem Given.switched {r : Option (Out Flow)} (h : Given Q r) : Given Q (Cparser.CSemantics.Objects.switched <$> r) := by
  intro v m X hv
  obtain ⟨⟨o, m', Y⟩, hr, hv⟩ := Option.map_eq_some_iff.mp hv
  cases o <;> cases hv
  exact h _ _ _ hr

theorem Given.leave {bs : List Block} {ss : List C.stmt} {r : Out Flow} (h : Given Q (some r)) :
    Given Q (Cparser.CSemantics.Objects.leave bs ss r) := by
  intro v m X hv
  obtain ⟨o, m', Y⟩ := r
  unfold Cparser.CSemantics.Objects.leave at hv
  split at hv
  · cases hv
  · rename_i he
    cases he
    split at hv
    · cases hv
    · cases hv; exact h _ _ _ rfl
  · rename_i he
    cases he
    cases hv
    exact h _ _ _ rfl

theorem Given.normal {m : Mem} {X : Log} : Given Q (some (.normal, m, X)) := by intro _ _ _ h; cases h

section
variable {Γ : Ctx} {R : Ctypes.type}

/-- The values that a function can return. -/
structure Results (Q : Val → Prop) (Γ : Ctx) (R : Ctypes.type) : Prop where
  value : ∀ {m e v m' X}, valueAt Γ R m e = some (v, m', X) → Q v
  void : R = .Tvoid → Q .Vundef

mutual
theorem run_given (hQ : Results Q Γ R) (n : Nat) (m : Mem) : ∀ s : C.stmt, Given Q (run Γ R n m s)
  | .mk .Sskip _ => by rw [run]; exact .normal
  | .mk (.Sdo e) _ => by rw [run]; exact .bind fun _ _ => .normal
  | .mk (.Sdecl d) _ => by rw [run]; exact .bind fun _ _ => .normal
  | .mk (.Sreturn (some e)) _ => by
    rw [run]
    refine .bind fun ⟨v, m₁, X⟩ he => ?_
    intro _ _ _ h; cases h
    exact hQ.value he
  | .mk (.Sreturn none) _ => by
    rw [run]
    refine .bind fun _ he => ?_
    intro _ _ _ h; cases h
    exact hQ.void (by simpa [guard] using he)
  | .mk .Sbreak _ | .mk .Scontinue _ | .mk (.Sgoto l) _ => by rw [run]; intro _ _ _ h; cases h
  | .mk (.Slabeled _ s) _ => by rw [run]; exact run_given hQ n m s
  | .mk (.Sseq s t) _ => by
    rw [run]
    exact .bind fun r hr => .andThen (hr ▸ run_given hQ n m s) fun m => run_given hQ n m t
  | .mk (.Sif a s t) _ => by
    rw [run]
    refine .bind fun ⟨b, m₁, X⟩ _ => .after ?_
    split
    · exact run_given hQ n _ s
    · exact run_given hQ n _ t
  | .mk (.Swhile a b) _ => by rw [run]; exact .loop (fun m => run_given hQ n m b) _ _
  | .mk (.Sdowhile b a) _ => by
    rw [run]
    exact .bind fun r hr => .again (hr ▸ run_given hQ n m b) (Given.loop (fun m => run_given hQ n m b) _)
  | .mk (.Sfor i a j b) _ => by
    rw [run]
    exact .bind fun _ _ => .after (.loop (fun m => run_given hQ n m b) _ _)
  | .mk (.Sswitch e b) _ => by
    rw [run]
    refine .bind fun _ _ => .bind fun _ _ => .bind fun ⟨wide, z⟩ _ => ?_
    dsimp only
    split
    · exact .normal
    · exact .after (.switched (resume_given hQ n _ _ b))
  | .mk (.Sblock ss) _ => by
    rw [run]
    exact .bind fun _ _ => .bind fun r hr => .leave (hr ▸ runList_given hQ n _ ss)
  | .mk (.Sasm ..) _ => by rw [run] <;> first | (intro _ _ _ h; cases h; done) | (intros; rename_i h; cases h)

theorem runList_given (hQ : Results Q Γ R) (n : Nat) (m : Mem) : ∀ ss : List C.stmt, Given Q (runList Γ R n m ss)
  | [] => by rw [runList]; exact .normal
  | s :: ss => by
    rw [runList]
    exact .bind fun r hr => .andThen (hr ▸ run_given hQ n m s) fun m => runList_given hQ n m ss

theorem resume_given (hQ : Results Q Γ R) (n : Nat) (t : Cparser.CSemantics.Scalars.Target) (m : Mem) : ∀ s : C.stmt, Given Q (resume Γ R n t m s)
  | .mk (.Slabeled l s) _ => by
    rw [resume]
    split
    · exact run_given hQ n m s
    · exact resume_given hQ n t m s
  | .mk (.Sseq a b) _ => by
    rw [resume]
    split
    · exact .bind fun r hr => .andThen (hr ▸ resume_given hQ n t m a) fun m => run_given hQ n m b
    · exact resume_given hQ n t m b
  | .mk (.Sif _ a b) _ => by
    rw [resume]
    split
    · exact resume_given hQ n t m a
    · exact resume_given hQ n t m b
  | .mk (.Swhile a b) _ | .mk (.Sdowhile b a) _ => by
    rw [resume]
    exact .bind fun r hr => .again (hr ▸ resume_given hQ n t m b) (Given.loop (fun m => run_given hQ n m b) _)
  | .mk (.Sfor _ a j b) _ => by
    rw [resume]
    exact .bind fun r hr => .again (hr ▸ resume_given hQ n t m b) fun m =>
      .bind fun _ _ => .after (.loop (fun m => run_given hQ n m b) _ _)
  | .mk (.Sswitch _ b) _ => by
    rw [resume]
    split
    · exact .switched (resume_given hQ n t m b)
    · intro _ _ _ h; cases h
  | .mk (.Sblock ss) _ => by
    rw [resume]
    exact .bind fun _ _ => .bind fun r hr => .leave (hr ▸ resumeList_given hQ n t _ ss)
  | .mk .Sskip _ | .mk (.Sdo e) _ | .mk (.Sdecl d) _ | .mk (.Sreturn _) _ | .mk .Sbreak _ | .mk .Scontinue _
  | .mk (.Sgoto l) _ | .mk (.Sasm ..) _ => by
    rw [resume] <;> first | (intro _ _ _ h; cases h; done) | (intros; rename_i h; cases h)

theorem resumeList_given (hQ : Results Q Γ R) (n : Nat) (t : Cparser.CSemantics.Scalars.Target) (m : Mem) : ∀ ss : List C.stmt, Given Q (resumeList Γ R n t m ss)
  | [] => by rw [resumeList]; intro _ _ _ h; cases h
  | s :: ss => by
    rw [resumeList]
    split
    · exact .bind fun r hr => .andThen (hr ▸ resume_given hQ n t m s) fun m => runList_given hQ n m ss
    · exact resumeList_given hQ n t m ss
end
end

theorem finish_given {R : Ctypes.type} (h₀ : R = .Tvoid → Q .Vundef) {enter : String → Mem → Option (Out Flow)}
    (he : ∀ l m, Given Q (enter l m)) : ∀ n (r : Out Flow), Given Q (some r) →
      ∀ {v m X}, finish R enter n r = some (v, m, X) → Q v
  | n, (.returned v, m, X), h, _, _, _, hv => by
    cases n <;> (cases hv; exact h _ _ _ rfl)
  | n, (.normal, m, X), h, _, _, _, hv => by
    cases n <;>
      (simp only [finish] at hv
       split at hv
       · cases hv; exact h₀ (by simp_all)
       · cases hv)
  | n+1, (.jumped l, m, X), h, _, _, _, hv => by
    simp only [finish] at hv
    obtain ⟨r, hr, hv⟩ := bind_some hv
    obtain ⟨⟨w, m', Y⟩, hf, hv⟩ := bind_some hv
    cases hv
    exact finish_given h₀ he n r (hr ▸ he l m) hf
  | 0, (.jumped l, m, X), _, _, _, _, hv => by cases hv
  | n, (.broken, m, X), _, _, _, _, hv | n, (.continued, m, X), _, _, _, _, hv => by cases n <;> cases hv

/-- The result of a function has the type of the function. -/
theorem runFun_promotes {N : Names} {Λ : Layout} {φ : Oracle} {n : Nat} {f : C.fundef} {vs : List Val} {m m' : Mem}
    {v : Val} {X : Log} {t : Ctypes.type} (ht : N.type f.fd_ret = some t) (hn : narrow t = true)
    (h : runFun N Λ φ n f vs m = some (v, m', X)) : Promotes t v := by
  unfold runFun at h
  obtain ⟨_, _, h⟩ := bind_some h
  obtain ⟨R, hR, h⟩ := bind_some h
  cases hR.symm.trans ht
  obtain ⟨_, _, h⟩ := bind_some h
  obtain ⟨_, _, h⟩ := bind_some h
  obtain ⟨_, _, h⟩ := bind_some h
  obtain ⟨r, hr, h⟩ := bind_some h
  obtain ⟨⟨w, m₃, Y⟩, hw, h⟩ := bind_some h
  obtain ⟨_, _, h⟩ := bind_some h
  cases h
  have h₀ : t = .Tvoid → Promotes t .Vundef := by rintro rfl; cases hn
  have hQ : ∀ Γ, Results (Promotes t) Γ t := by
    refine fun Γ => ⟨fun {m e v m' X} h => ?_, h₀⟩
    obtain ⟨_, _, h⟩ := bind_some h
    obtain ⟨_, _, h⟩ := bind_some h
    obtain ⟨_, hc, h⟩ := bind_some h
    cases h
    exact cast_promotes hn hc
  exact finish_given (Q := Promotes t) h₀ (fun l m => resume_given (hQ _) _ _ _ _) _ _ (hr ▸ run_given (hQ _) _ _ _) hw

/-- External functions do so too. -/
def ResultsTyped (X : Model) : Prop := ∀ {name : String} {sg : Signature} {vs : List Val} {m m' : Mem} {n : Int32} {Z : Log},
  X name sg vs m = some (.Vint n, m', Z) → Val.has_rettype (.Vint n) sg.sig_res

theorem rettype_promotes {t : Ctypes.type} {v : Val} (hn : narrow t = true)
    (h : ∀ n, v = .Vint n → Val.has_rettype (.Vint n) (rettype_of_type t)) : Promotes t v := by
  cases t with
  | Tint sz sg a =>
    have hs : sz ≠ .I32 := by rintro rfl; cases hn
    refine ⟨sz, sg, a, rfl, hs, ?_⟩
    rintro rfl n rfl
    have h := h n rfl
    cases sz with
    | I32 => exact absurd rfl hs
    | IBool =>
      have h : n = I32.zero ∨ n = I32.one := h
      rcases h with rfl | rfl <;> decide
    | I8 =>
      have h : n = I32.zero_ext 8 n := h
      rw [h]; exact ext_range (by omega) _
    | I16 =>
      have h : n = I32.zero_ext 16 n := h
      rw [h]; exact ext_range (by omega) _
  | _ => cases hn

theorem callWith_ranged {X : Model} (hX : ResultsTyped X) (N : Names) (Λ : Layout) (code : Block → Option Callee) :
    ∀ n, Ranged (callWith X N Λ code n)
  | 0 => by intro _ h; cases h
  | n+1 => by
    intro hn h; rename_i b ts t cc vs m m' v Z
    unfold callWith at h
    obtain ⟨c, _, h⟩ := bind_some h
    cases c with
    | defined f =>
      obtain ⟨_, hg, h⟩ := bind_some h
      have hg : funType N f = some (.Tfunction ts t cc) := by simpa [guard] using hg
      refine runFun_promotes ?_ hn h
      simp only [funType, Names.type] at hg
      obtain ⟨_, _, hg⟩ := bind_some hg
      obtain ⟨_, _, hg⟩ := bind_some hg
      obtain ⟨_, hr, hg⟩ := bind_some hg
      cases hg; exact hr
    | external name u =>
      obtain ⟨_, _, h⟩ := bind_some h
      refine rettype_promotes hn fun n hv => ?_
      subst hv
      exact hX h

end LCC.Cfrontend.C2CProof.Objects
