/-
  Type soundness of ScalarSemantics. In a unit that passes the static
  check, every value that an expression, a variable, an argument or a
  function has is an integer in the range of its type.
-/
import LCC.Cparser.ScalarValues
import LCC.Cparser.ScalarFlat

namespace LCC.Cparser.CSemantics.Scalars
open Calls (Funs functions)

/-- Every result satisfies `P`. -/
def Sat {α} (P : α → Prop) (x : Option α) : Prop := ∀ a, x = some a → P a

namespace Sat
variable {α β : Type _} {P : α → Prop} {Q : β → Prop}

theorem none : Sat P Option.none := fun _ h => by cases h

theorem some {a : α} (h : P a) : Sat P (Option.some a) := fun _ e => by cases e; exact h

theorem bind {x : Option α} {f : α → Option β} (h : Sat P x) (k : ∀ a, P a → Sat Q (f a)) :
    Sat Q (x >>= f) := by
  intro b hb
  obtain ⟨a, ha, hb⟩ := Option.bind_eq_some_iff.mp hb
  exact k a (h a ha) b hb

theorem step {x : Option α} {f : α → Option β} (k : ∀ a, x = Option.some a → Sat Q (f a)) :
    Sat Q (x >>= f) := bind (P := fun a => x = Option.some a) (fun _ h => h) k

theorem map {x : Option α} {f : α → β} (h : Sat P x) (k : ∀ a, P a → Q (f a)) :
    Sat Q (f <$> x) := by
  intro b hb
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hb
  exact k a (h a ha)

end Sat

/-- A value of a source type. -/
def Has (v : Val) (t : C.typ) : Prop := ∃ u, ctype t = some u ∧ Num v u

/-- One stamp stands for one variable. -/
def Distinct (ids : Vars) : Prop :=
  ∀ p ∈ ids, ∀ q ∈ ids, p.1.stamp = q.1.stamp → p.2 = q.2

/-- Every variable in scope holds a value of its type, if any. -/
def Typed (ids : Vars) (ρ : Store) : Prop :=
  ∀ p ∈ ids, ∀ v, ρ p.1.stamp = some v → Num v (kindType p.2)

/-- Arguments in number and types. -/
def Args : List Val → List C.ikind → Prop
  | [], [] => True
  | v :: vs, k :: ks => Num v (kindType k) ∧ Args vs ks
  | _, _ => False

/-- The callable functions return values of their result types. -/
def WellCalled (Γ : Sigs) (φ : Oracle) : Prop :=
  ∀ id k ks, Γ.lookup id = some (k, ks) → ∀ vs v,
    Args vs ks → φ id.stamp vs = some v →
    Num v (kindType k)

/-! ## Operators -/

theorem hasType_ok {t : C.typ} {r : Res Ctypes.type} (h : hasType t r) :
    ∃ u, ctype t = some u ∧ r = .ok u := by
  unfold hasType at h
  split at h
  · rename_i u t' ht
    exact ⟨u, ht, by rw [beq_iff_eq.mp h]⟩
  · contradiction

theorem Has.operand {v : Val} {t : C.typ} (h : Has v t) : ∃ u, operand t = .ok u ∧ Num v u := by
  obtain ⟨u, hu, hn⟩ := h
  exact ⟨u, by rw [Scalars.operand, hu], hn⟩

theorem Has.same {v : Val} {t u : C.typ} (h : Has v t) (hu : hasType u (Scalars.operand t)) :
    Has v u := by
  obtain ⟨t', ht, hn⟩ := h.operand
  obtain ⟨u', hu', he⟩ := hasType_ok hu
  rw [ht] at he
  cases he
  exact ⟨_, hu', hn⟩

theorem convert_has {v : Val} {t u : C.typ} (h : Has v t) : Sat (Has · u) (convert v t u) := by
  obtain ⟨t', ht, hn⟩ := h
  simp only [convert, ht]
  refine .step fun _ e => .step fun u' hu => ?_
  cases e
  obtain ⟨w, hw, he⟩ := cast_num hn (ctype_int hu)
  rw [he]
  exact .some ⟨u', hu, hw⟩

theorem unop_has {op : Cop.unary_operation} (ho : op ≠ .Oabsfloat) {v : Val} {t ty : C.typ}
    (h : Has v t) (hy : hasType ty (do Ctyping.type_unop op (← operand t))) :
    Sat (Has · ty) (unop op v t) := by
  obtain ⟨t', ht, hn⟩ := h
  obtain ⟨u, hu, he⟩ := hasType_ok hy
  simp only [unop, operand, ht] at he ⊢
  obtain ⟨r, hr, hty⟩ := unary_sound op ho hn
  refine .step fun _ e => ?_
  cases e
  rw [hr]
  exact .some ⟨u, hu, hty u he⟩

theorem binop_has {op : Cop.binary_operation} {v w : Val} {t u ty : C.typ} (h : Has v t)
    (k : Has w u) (hy : hasType ty (do Ctyping.type_binop op (← operand t) (← operand u))) :
    Sat (Has · ty) (binop op v t w u) := by
  obtain ⟨t', ht, hn⟩ := h
  obtain ⟨u', hu, hm⟩ := k
  obtain ⟨y, hy, he⟩ := hasType_ok hy
  simp only [binop, operand, ht, hu] at he ⊢
  refine .step fun _ e => .step fun _ e' => ?_
  cases e; cases e'
  exact fun r hr => ⟨y, hy, (binary_sound op hn hm).typed _ _ r y hr he⟩

theorem has_int {ty : C.typ} (h : hasType ty intType) (b : Bool) : Has (Val.of_bool b) ty := by
  obtain ⟨u, hu, he⟩ := hasType_ok h
  cases he
  exact ⟨_, hu, .bool b⟩

theorem unary_ne {op : C.unary_operator} {u : Cop.unary_operation} (h : unary op = .value u) :
    u ≠ .Oabsfloat := by
  unfold unary at h
  split at h <;> cases h <;> simp

/-- One more or one less in the type of the variable. -/
theorem stepped_has {d : Cop.incr_or_decr} {v : Val} {t : C.typ} (h : Has v t) :
    Sat (Has · t) (stepped d v t) := by
  obtain ⟨u, hu, hn⟩ := h
  simp only [stepped, hu]
  refine .step fun _ e => ?_
  cases e
  have hone : Num (.Vint I32.one) Ctypes.type_int32s := .word
  have hinc : Cop.incrdecr_type u = Ctypes.typeconv u ∧ IntType (Ctypes.typeconv u) := by
    cases hn.type with
    | int sz sg a => cases sz <;> exact ⟨rfl, by constructor⟩
    | long sg a => exact ⟨rfl, by constructor⟩
  have key : ∀ r, Cop.sem_incrdecr (PTree.empty _) d v u Mem.empty = some r →
      Num r (Cop.incrdecr_type u) := by
    intro r hr
    cases d
    · refine (binary_sound .Oadd hn hone).typed _ _ r _ hr ?_
      cases hn.type with
      | int sz sg a => cases sz <;> cases sg <;> rfl
      | long sg a => cases sg <;> rfl
    · refine (binary_sound .Osub hn hone).typed _ _ r _ hr ?_
      cases hn.type with
      | int sz sg a => cases sz <;> cases sg <;> rfl
      | long sg a => cases sg <;> rfl
  refine .step fun r hr => ?_
  obtain ⟨w, hw, he⟩ := cast_num (key r hr) hn.type
  rw [he]
  exact .some ⟨u, hu, hw⟩

/-! ## Expressions -/

theorem Typed.set {ids : Vars} (hd : Distinct ids) {ρ : Store} (h : Typed ids ρ) {i : Nat}
    {v : Val} {k : C.ikind} (hi : ∃ id, id.stamp = i ∧ (id, k) ∈ ids) (hv : Num v (kindType k)) :
    Typed ids (ρ.set i v) := by
  intro p hp w hw
  obtain ⟨id, rfl, hm⟩ := hi
  simp only [Store.set] at hw
  split at hw
  · rename_i he
    cases hw
    rw [hd p hp _ hm he]
    exact hv
  · exact h p hp w hw

/-- An lvalue of the fragment names a variable in scope, at its type. -/
theorem place_known {Γ : Sigs} {ids : Vars} {e : C.exp} (h : expOk Γ ids e) {i : Nat}
    (hi : place e = some i) : ∃ k, kind e.etyp = some k ∧ ∃ id, id.stamp = i ∧ (id, k) ∈ ids := by
  unfold place at hi
  split at hi
  · rename_i id ty
    cases hi
    simp only [expOk, Option.any_eq_true] at h
    obtain ⟨k, hk, hm⟩ := h
    exact ⟨k, hk, id, rfl, List.contains_iff_mem.mp hm⟩
  · cases hi

theorem has_kind {v : Val} {t : C.typ} {k : C.ikind} (hk : kind t = some k) :
    Has v t ↔ Num v (kindType k) := by
  have : ctype t = some (kindType k) := by rw [ctype_eq, hk]; rfl
  constructor
  · rintro ⟨u, hu, hn⟩
    rw [this] at hu; cases hu; exact hn
  · exact fun h => ⟨_, this, h⟩

theorem literal_num (k : C.ikind) (hk : constantKind k) (n : Int) :
    Num (literal k n) (kindType k) := by
  cases k <;> first | contradiction | exact .word | exact .long

theorem kinds_args {ps : List (C.ident × C.typ)} {ks : List C.ikind}
    (h : ps.mapM (fun p => kind p.2) = some ks) {vs : List Val}
    (hv : ∀ x ∈ vs.zip (ps.map Prod.snd), Has x.1 x.2) (hl : vs.length = ps.length) :
    Args vs ks := by
  induction ps generalizing vs ks with
  | nil =>
    cases vs with
    | nil => simp at h; subst h; trivial
    | cons => cases hl
  | cons p ps ih =>
    cases vs with
    | nil => cases hl
    | cons v vs =>
      rw [List.mapM_cons] at h
      obtain ⟨k, hk, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨ks', hks, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      refine ⟨(has_kind hk).mp (hv (v, p.2) (by simp)), ih hks (fun x hx => hv x ?_) ?_⟩
      · simp only [List.map_cons, List.zip_cons_cons]; exact List.mem_cons_of_mem _ hx
      · simpa using hl

variable {Γ : Sigs} {ids : Vars} {φ : Oracle}

theorem expressions_typed (hφ : WellCalled Γ φ) (hd : Distinct ids) :
    (∀ ρ e, expOk Γ ids e → Typed ids ρ →
      Sat (fun r => Has r.1 e.etyp ∧ Typed ids r.2) (evalExp φ ρ e)) ∧
    (∀ ρ as ts, argsOk Γ ids as → Typed ids ρ →
      Sat (fun r => (r.1.length = ts.length ∧ ∀ x ∈ r.1.zip ts, Has x.1 x.2) ∧ Typed ids r.2)
        (evalArgs φ ρ as ts)) := by
  apply evalExp.mutual_induct
    (motive_1 := fun ρ e => expOk Γ ids e → Typed ids ρ →
      Sat (fun r => Has r.1 e.etyp ∧ Typed ids r.2) (evalExp φ ρ e))
    (motive_2 := fun ρ as ts => argsOk Γ ids as → Typed ids ρ →
      Sat (fun r => (r.1.length = ts.length ∧ ∀ x ∈ r.1.zip ts, Has x.1 x.2) ∧ Typed ids r.2)
        (evalArgs φ ρ as ts))
  case case1 =>
    intro ρ n k _ ty h ht
    simp only [expOk, Bool.and_eq_true] at h
    obtain ⟨u, hu, he⟩ := hasType_ok h.2
    cases he
    simp only [evalExp]
    exact .some ⟨⟨_, hu, literal_num k h.1 n⟩, ht⟩
  case case2 =>
    intro ρ id ty h ht
    simp only [expOk, Option.any_eq_true] at h
    obtain ⟨k, hk, hm⟩ := h
    simp only [evalExp]
    exact .step fun v hv => .some
      ⟨(has_kind hk).mpr (ht (id, k) (List.contains_iff_mem.mp hm) v hv), ht⟩
  case case3 =>
    intro ρ op e ty u hu ih h ht
    simp only [expOk, hu, Bool.and_eq_true] at h
    simp only [evalExp, hu]
    refine (ih h.1 ht).bind fun r hr => ?_
    exact (unop_has (unary_ne hu) hr.1 h.2).bind fun _ hw => .some ⟨hw, hr.2⟩
  case case4 =>
    intro ρ op e ty hu ih h ht
    simp only [expOk, hu, Bool.and_eq_true] at h
    simp only [evalExp, hu]
    exact fun r hr => ⟨(ih h.1 ht r hr).1.same h.2, (ih h.1 ht r hr).2⟩
  case case5 =>
    intro ρ op e ty d first hu h ht
    simp only [expOk, hu, Bool.and_eq_true] at h
    simp only [evalExp, hu]
    refine .step fun i hi => .step fun old ho => ?_
    obtain ⟨k, hk, id, rfl, hm⟩ := place_known h.1 hi
    have ho : Has old e.etyp := (has_kind hk).mpr (ht (id, k) hm old ho)
    refine (stepped_has ho).bind fun new hn => .some ⟨?_, ?_⟩
    · cases first
      · exact ho.same h.2.2
      · exact hn.same h.2.2
    · exact ht.set hd ⟨id, rfl, hm⟩ ((has_kind hk).mp hn)
  case case6 => intro ρ op e ty hu h _; simp [expOk, hu] at h
  case case7 =>
    intro ρ op a b tyop ty o hb iha ihb h ht
    simp only [expOk, hb, Bool.and_eq_true] at h
    simp only [evalExp, hb]
    refine .step fun _ _ => (iha h.1.1 ht).bind fun r hr => (ihb r.2 h.1.2 hr.2).bind fun s hs => ?_
    exact (binop_has hr.1 hs.1 h.2).bind fun _ hw => .some ⟨hw, hs.2⟩
  case case8 =>
    intro ρ op a b tyop ty hb iha ihb h ht
    simp only [expOk, hb, Bool.and_eq_true] at h
    simp only [evalExp, hb]
    refine (iha h.1.1 ht).bind fun r hr => fun s hs => ?_
    have := ihb r.2 h.1.2 hr.2 s hs
    exact ⟨this.1.same h.2, this.2⟩
  case case9 =>
    intro ρ op a b tyop ty hb iha ihb h ht
    simp only [expOk, hb, Bool.and_eq_true] at h
    simp only [evalExp, hb]
    refine (iha h.1.1 ht).bind fun r hr => .step fun c _ => ?_
    cases c
    · exact .some ⟨has_int h.2 false, hr.2⟩
    · exact (ihb r.2 h.1.2 hr.2).bind fun s hs => .step fun _ _ => .some ⟨has_int h.2 _, hs.2⟩
  case case10 =>
    intro ρ op a b tyop ty hb iha ihb h ht
    simp only [expOk, hb, Bool.and_eq_true] at h
    simp only [evalExp, hb]
    refine (iha h.1.1 ht).bind fun r hr => .step fun c _ => ?_
    cases c
    · exact (ihb r.2 h.1.2 hr.2).bind fun s hs => .step fun _ _ => .some ⟨has_int h.2 _, hs.2⟩
    · exact .some ⟨has_int h.2 true, hr.2⟩
  case case11 =>
    intro ρ op a b tyop ty hb ihb h ht
    simp only [expOk, hb, Bool.and_eq_true] at h
    simp only [evalExp, hb]
    refine .step fun i hi => .step fun _ _ => (ihb h.1.2 ht).bind fun r hr => ?_
    obtain ⟨k, hk, id, rfl, hm⟩ := place_known h.1.1 hi
    refine (convert_has hr.1).bind fun w hw => .some ⟨hw.same h.2.2, ?_⟩
    exact hr.2.set hd ⟨id, rfl, hm⟩ ((has_kind hk).mp hw)
  case case12 =>
    intro ρ op a b tyop ty o hb ihb h ht
    simp only [expOk, hb, Bool.and_eq_true] at h
    simp only [evalExp, hb]
    refine .step fun i hi => .step fun _ _ => (ihb h.1.2 ht).bind fun r hr => ?_
    obtain ⟨k, hk, id, rfl, hm⟩ := place_known h.1.1 hi
    refine .step fun old ho => ?_
    have ho : Has old a.etyp := (has_kind hk).mpr (hr.2 (id, k) hm old ho)
    refine (binop_has ho hr.1 h.2.2).bind fun x hx => (convert_has hx).bind fun w hw => ?_
    exact .some ⟨hw.same h.2.1.2, hr.2.set hd ⟨id, rfl, hm⟩ ((has_kind hk).mp hw)⟩
  case case13 => intro ρ op a b tyop ty hb h _; simp [expOk, hb] at h
  case case14 =>
    intro ρ c t f ty ihc iht ihf h ht
    simp only [expOk, Bool.and_eq_true] at h
    simp only [evalExp]
    refine (ihc h.1.1.1 ht).bind fun r hr => .step fun c _ => ?_
    cases c
    · exact (ihf r.2 h.1.2 hr.2).bind fun s hs => (convert_has hs.1).bind fun _ hw => .some ⟨hw, hs.2⟩
    · exact (iht r.2 h.1.1.2 hr.2).bind fun s hs => (convert_has hs.1).bind fun _ hw => .some ⟨hw, hs.2⟩
  case case15 =>
    intro ρ u e ty ih h ht
    simp only [expOk, Bool.and_eq_true] at h
    simp only [evalExp]
    exact (ih h.1 ht).bind fun r hr => (convert_has hr.1).bind fun _ hw => .some ⟨hw.same h.2, hr.2⟩
  case case16 =>
    intro ρ id ret ps args ty ih h ht
    simp only [expOk, Bool.and_eq_true] at h
    obtain ⟨⟨⟨ha, hl⟩, hr⟩, hs⟩ := h
    simp only [evalExp]
    refine .step fun _ _ => (ih ha ht).bind fun r hv => .step fun v hφv => .some ⟨?_, hv.2⟩
    split at hs
    · rename_i k ks hk hks
      have hn := hφ id k ks (beq_iff_eq.mp hs) r.1 v
        (kinds_args hks hv.1.2 (by simpa using hv.1.1)) hφv
      exact ((has_kind hk).mpr hn).same hr
    · contradiction
  case case17 =>
    intro e ρ h₁ h₂ h₃ h₄ h₅ h₆ h₇ _ _
    rw [evalExp.eq_8 φ ρ e h₁ h₂ h₃ h₄ h₅ h₆ h₇]
    exact .none
  case case18 => intro ρ _ ht; simp only [evalArgs]; exact .some ⟨⟨rfl, by simp⟩, ht⟩
  case case19 =>
    intro ρ a as t ts iha ihas h ht
    simp only [argsOk, Bool.and_eq_true] at h
    simp only [evalArgs]
    refine (iha h.1 ht).bind fun r hr => (convert_has hr.1).bind fun w hw => ?_
    refine (ihas r.2 h.2 hr.2).bind fun s hs => .some ⟨⟨by simp [hs.1.1], ?_⟩, hs.2⟩
    intro x hx
    simp only [List.zip_cons_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hw
    · exact hs.1.2 x hx
  case case20 =>
    intro as ρ ts h₁ h₂ _ _
    rw [evalArgs.eq_3 φ ρ as ts h₁ h₂]
    exact .none

theorem evalExp_typed (hφ : WellCalled Γ φ) (hd : Distinct ids) {ρ σ : Store} {e : C.exp}
    {v : Val} (he : expOk Γ ids e) (ht : Typed ids ρ) (h : evalExp φ ρ e = some (v, σ)) :
    Has v e.etyp ∧ Typed ids σ := (expressions_typed hφ hd).1 ρ e he ht _ h

/-! ## Statements without blocks -/

/-- The stores of an exit are typed, and so is a returned value. -/
def GoodFlow (ids : Vars) (R : C.typ) : Flow → Prop
  | .normal ρ | .broken ρ | .continued ρ | .jumped _ ρ => Typed ids ρ
  | .returned v => Has v R

variable {R : C.typ} {ls : List String} {n : Nat}

theorem test_typed (hφ : WellCalled Γ φ) (hd : Distinct ids) {a : C.exp} (ha : expOk Γ ids a)
    {ρ : Store} (ht : Typed ids ρ) : Sat (fun r => Typed ids r.2) (test φ a ρ) :=
  Sat.bind ((expressions_typed hφ hd).1 ρ a ha ht) fun _ hr => .step fun _ _ => .some hr.2

theorem action_typed (hφ : WellCalled Γ φ) (hd : Distinct ids) {s : C.stmt}
    (hs : clauseOk Γ ids s) {ρ : Store} (ht : Typed ids ρ) : Sat (Typed ids) (action φ ρ s) := by
  unfold clauseOk at hs
  split at hs
  · exact .some ht
  · exact Sat.map ((expressions_typed hφ hd).1 ρ _ hs ht) fun _ hr => hr.2
  · contradiction

theorem andThen_typed {o : Flow} (ho : GoodFlow ids R o) {k : Store → Option Flow}
    (hk : ∀ ρ, Typed ids ρ → Sat (GoodFlow ids R) (k ρ)) : Sat (GoodFlow ids R) (andThen o k) := by
  cases o with
  | normal ρ => exact hk ρ ho
  | _ => exact .some ho

theorem again_typed {o : Flow} (ho : GoodFlow ids R o) {k : Store → Option Flow}
    (hk : ∀ ρ, Typed ids ρ → Sat (GoodFlow ids R) (k ρ)) : Sat (GoodFlow ids R) (again o k) := by
  cases o with
  | normal ρ | continued ρ => exact hk ρ ho
  | _ => exact .some ho

theorem switched_typed {o : Flow} (ho : GoodFlow ids R o) : GoodFlow ids R (switched o) := by
  cases o <;> exact ho

theorem loop_typed {head : Store → Option (Bool × Store)} {body : Store → Option Flow}
    {next : Store → Option Store}
    (h₁ : ∀ ρ, Typed ids ρ → Sat (fun r => Typed ids r.2) (head ρ))
    (h₂ : ∀ ρ, Typed ids ρ → Sat (GoodFlow ids R) (body ρ))
    (h₃ : ∀ ρ, Typed ids ρ → Sat (Typed ids) (next ρ)) :
    ∀ n ρ, Typed ids ρ → Sat (GoodFlow ids R) (loop head body next n ρ)
  | 0, _, _ => .none
  | n+1, ρ, ht => by
      refine Sat.bind (h₁ ρ ht) fun r hr => ?_
      rcases r with ⟨b, σ⟩
      cases b
      · exact .some hr
      · exact (h₂ σ hr).bind fun o ho => again_typed ho fun τ hτ =>
          (h₃ τ hτ).bind fun υ hυ => loop_typed h₁ h₂ h₃ n υ hυ

mutual
theorem run_typed (hφ : WellCalled Γ φ) (hd : Distinct ids) (hR : (kind R).isSome) :
    ∀ s, stmtOk Γ ls ids s → plain s → ∀ ρ, Typed ids ρ →
      Sat (GoodFlow ids R) (run φ R n ρ s)
  | .mk .Sskip _, _, _, ρ, ht | .mk .Sbreak _, _, _, ρ, ht | .mk .Scontinue _, _, _, ρ, ht
  | .mk (.Sgoto _) _, _, _, ρ, ht => by simp only [run]; exact .some ht
  | .mk (.Sdo e) _, h, _, ρ, ht => by
      simp only [stmtOk] at h
      simp only [run]
      exact Sat.bind ((expressions_typed hφ hd).1 ρ e h ht) fun _ hr => .some hr.2
  | .mk (.Sreturn (some e)) _, h, _, ρ, ht => by
      simp only [stmtOk] at h
      simp only [run]
      exact Sat.bind ((expressions_typed hφ hd).1 ρ e h ht) fun _ hr =>
        (convert_has hr.1).bind fun _ hw => .some hw
  | .mk (.Sreturn none) _, _, _, ρ, _ | .mk (.Sasm _ _ _ _ _) _, _, _, ρ, _ => by
      simp only [run]; exact .none
  | .mk (.Slabeled _ s) _, h, hp, ρ, ht => by
      simp only [stmtOk, plain] at h hp
      simp only [run]
      exact run_typed hφ hd hR s h hp ρ ht
  | .mk (.Sseq a b) _, h, hp, ρ, ht => by
      simp only [stmtOk, plain, Bool.and_eq_true] at h hp
      simp only [run]
      exact (run_typed hφ hd hR a h.1 hp.1 ρ ht).bind fun _ ho =>
        andThen_typed ho (run_typed hφ hd hR b h.2 hp.2)
  | .mk (.Sif a s t) _, h, hp, ρ, ht => by
      simp only [stmtOk, plain, Bool.and_eq_true] at h hp
      simp only [run]
      refine (test_typed hφ hd h.1.1 ht).bind fun r hr => ?_
      rcases r with ⟨b, σ⟩
      cases b
      · exact run_typed hφ hd hR t h.2 hp.2 σ hr
      · exact run_typed hφ hd hR s h.1.2 hp.1 σ hr
  | .mk (.Swhile a b) _, h, hp, ρ, ht => by
      simp only [stmtOk, plain, Bool.and_eq_true] at h hp
      simp only [run]
      exact loop_typed (fun _ ht => test_typed hφ hd h.1 ht) (run_typed hφ hd hR b h.2 hp)
        (fun _ ht => .some ht) n ρ ht
  | .mk (.Sdowhile b a) _, h, hp, ρ, ht => by
      simp only [stmtOk, plain, Bool.and_eq_true] at h hp
      simp only [run]
      exact (run_typed hφ hd hR b h.2 hp ρ ht).bind fun _ ho => again_typed ho
        (loop_typed (fun _ ht => test_typed hφ hd h.1 ht) (run_typed hφ hd hR b h.2 hp)
          (fun _ ht => .some ht) n)
  | .mk (.Sfor i a j b) _, h, hp, ρ, ht => by
      simp only [stmtOk, plain, Bool.and_eq_true] at h hp
      simp only [run]
      exact (action_typed hφ hd h.1.1.1 ht).bind
        (loop_typed (fun _ ht => test_typed hφ hd h.1.1.2 ht) (run_typed hφ hd hR b h.2 hp)
          (fun _ ht => action_typed hφ hd h.1.2 ht) n)
  | .mk (.Sswitch e b) _, h, hp, ρ, ht => by
      simp only [stmtOk, plain, Bool.and_eq_true] at h hp
      simp only [run]
      refine Sat.bind ((expressions_typed hφ hd).1 ρ e h.1 ht) fun r hr => .step fun wz _ => ?_
      cases select wz.1 wz.2 b with
      | none => exact .some hr.2
      | some t => exact (resume_typed hφ hd hR b h.2 hp t r.2 hr.2).map fun _ => switched_typed
  | .mk (.Sblock _) _, _, hp, _, _ | .mk (.Sdecl _) _, _, hp, _, _ => by simp [plain] at hp

theorem resume_typed (hφ : WellCalled Γ φ) (hd : Distinct ids) (hR : (kind R).isSome) :
    ∀ s, stmtOk Γ ls ids s → plain s → ∀ t ρ, Typed ids ρ →
      Sat (GoodFlow ids R) (resume φ R n t ρ s)
  | .mk .Sskip _, _, _, _, ρ, _ | .mk .Sbreak _, _, _, _, ρ, _ | .mk .Scontinue _, _, _, _, ρ, _
  | .mk (.Sgoto _) _, _, _, _, ρ, _ | .mk (.Sdo _) _, _, _, _, ρ, _
  | .mk (.Sreturn _) _, _, _, _, ρ, _ | .mk (.Sasm _ _ _ _ _) _, _, _, _, ρ, _ => by
      simp only [resume]; exact .none
  | .mk (.Slabeled _ s) _, h, hp, t, ρ, ht => by
      simp only [stmtOk, plain] at h hp
      simp only [resume]
      split
      · exact run_typed hφ hd hR s h hp ρ ht
      · exact resume_typed hφ hd hR s h hp t ρ ht
  | .mk (.Sseq a b) _, h, hp, t, ρ, ht => by
      simp only [stmtOk, plain, Bool.and_eq_true] at h hp
      simp only [resume]
      split
      · exact (resume_typed hφ hd hR a h.1 hp.1 t ρ ht).bind fun _ ho =>
          andThen_typed ho (run_typed hφ hd hR b h.2 hp.2)
      · exact resume_typed hφ hd hR b h.2 hp.2 t ρ ht
  | .mk (.Sif _ a b) _, h, hp, t, ρ, ht => by
      simp only [stmtOk, plain, Bool.and_eq_true] at h hp
      simp only [resume]
      split
      · exact resume_typed hφ hd hR a h.1.2 hp.1 t ρ ht
      · exact resume_typed hφ hd hR b h.2 hp.2 t ρ ht
  | .mk (.Swhile a b) _, h, hp, t, ρ, ht | .mk (.Sdowhile b a) _, h, hp, t, ρ, ht => by
      simp only [stmtOk, plain, Bool.and_eq_true] at h hp
      simp only [resume]
      exact (resume_typed hφ hd hR b h.2 hp t ρ ht).bind fun _ ho => again_typed ho
        (loop_typed (fun _ ht => test_typed hφ hd h.1 ht) (run_typed hφ hd hR b h.2 hp)
          (fun _ ht => .some ht) n)
  | .mk (.Sfor _ a j b) _, h, hp, t, ρ, ht => by
      simp only [stmtOk, plain, Bool.and_eq_true] at h hp
      simp only [resume]
      exact (resume_typed hφ hd hR b h.2 hp t ρ ht).bind fun _ ho => again_typed ho fun σ ht =>
        (action_typed hφ hd h.1.2 ht).bind
          (loop_typed (fun _ ht => test_typed hφ hd h.1.1.2 ht) (run_typed hφ hd hR b h.2 hp)
            (fun _ ht => action_typed hφ hd h.1.2 ht) n)
  | .mk (.Sswitch _ b) _, h, hp, t, ρ, ht => by
      simp only [stmtOk, plain, Bool.and_eq_true] at h hp
      simp only [resume]
      split
      · exact (resume_typed hφ hd hR b h.2 hp t ρ ht).map fun _ => switched_typed
      · exact .none
  | .mk (.Sblock _) _, _, hp, _, _, _ | .mk (.Sdecl _) _, _, hp, _, _, _ => by simp [plain] at hp
end

/-! ## Functions -/

theorem finish_typed {enter : String → Store → Option Flow}
    (h : ∀ l ρ, Typed ids ρ → Sat (GoodFlow ids R) (enter l ρ)) :
    ∀ n o, GoodFlow ids R o → Sat (Has · R) (finish enter n o)
  | _, .returned v, ho => by unfold finish; exact .some ho
  | 0, .jumped _ _, _ | 0, .normal _, _ | 0, .broken _, _ | 0, .continued _, _
  | _+1, .normal _, _ | _+1, .broken _, _ | _+1, .continued _, _ => by unfold finish; exact .none
  | n+1, .jumped l ρ, ho => by
      rw [finish]
      exact (h l ρ ho).bind fun o ho => finish_typed h n o ho

theorem bindParams_typed {ps : List (C.ident × C.typ)} {vars : Vars}
    (hm : ps.mapM (fun p => (kind p.2).map (p.1, ·)) = some vars) {vs : List Val}
    (hv : Args vs (vars.map Prod.snd)) (hd : Distinct vars) {ρ : Store}
    (h : bindParams ps vs = some ρ) :
    Typed vars ρ ∧ ∀ i, (∀ p ∈ vars, p.1.stamp ≠ i) → ρ i = none := by
  induction ps generalizing vars vs ρ with
  | nil =>
    simp at hm; subst hm
    cases vs with
    | nil => simp only [bindParams] at h; cases h; exact ⟨by simp [Typed], fun _ _ => rfl⟩
    | cons => contradiction
  | cons p ps ih =>
    rcases p with ⟨id, t⟩
    rw [List.mapM_cons] at hm
    obtain ⟨x, hx, hm⟩ := Option.bind_eq_some_iff.mp hm
    obtain ⟨xs, hxs, hm⟩ := Option.bind_eq_some_iff.mp hm
    cases hm
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hx
    cases vs with
    | nil => contradiction
    | cons v vs =>
      simp only [bindParams] at h
      obtain ⟨σ, hs, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      have ih := ih hxs hv.2 (fun p hp q hq => hd p (by simp [hp]) q (by simp [hq])) hs
      refine ⟨?_, fun i hi => ?_⟩
      · intro p hp w hw
        simp only [Store.set] at hw
        split at hw
        · rename_i he
          cases hw
          rw [hd p hp (id, k) (by simp) he]
          exact hv.1
        · rename_i he
          rcases List.mem_cons.mp hp with rfl | hp
          · exact absurd rfl he
          · exact ih.1 p hp w hw
      · have := hi (id, k) (by simp)
        simp only [Store.set]
        rw [if_neg (fun e => this e.symm)]
        exact ih.2 i fun p hp => hi p (by simp [hp])

/-- The variables of a function with their kinds. -/
def slots (ps : List (C.ident × C.typ)) : Option Vars := ps.mapM fun p => (kind p.2).map (p.1, ·)

theorem slots_cons {p : C.ident × C.typ} {ps : List (C.ident × C.typ)} {vars : Vars}
    (h : slots (p :: ps) = some vars) :
    ∃ k vars', kind p.2 = some k ∧ slots ps = some vars' ∧ vars = (p.1, k) :: vars' := by
  rw [slots, List.mapM_cons] at h
  obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨xs, hxs, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hx
  exact ⟨k, xs, hk, hxs, rfl⟩

theorem slots_fst {ps : List (C.ident × C.typ)} {vars : Vars} (h : slots ps = some vars) :
    vars.map Prod.fst = ps.map Prod.fst := by
  induction ps generalizing vars with
  | nil => cases h; rfl
  | cons p ps ih =>
    obtain ⟨k, vars', _, hs, rfl⟩ := slots_cons h
    simp [ih hs]

theorem slots_snd {ps : List (C.ident × C.typ)} {vars : Vars} (h : slots ps = some vars) :
    ps.mapM (fun p => kind p.2) = some (vars.map Prod.snd) := by
  induction ps generalizing vars with
  | nil => cases h; rfl
  | cons p ps ih =>
    obtain ⟨k, vars', hk, hs, rfl⟩ := slots_cons h
    simp [List.mapM_cons, hk, ih hs]

theorem slots_append {ps qs : List (C.ident × C.typ)} {vars : Vars}
    (h : slots (ps ++ qs) = some vars) :
    ∃ xs ys, slots ps = some xs ∧ slots qs = some ys ∧ vars = xs ++ ys := by
  induction ps generalizing vars with
  | nil => exact ⟨[], vars, rfl, h, rfl⟩
  | cons p ps ih =>
    obtain ⟨k, vars', hk, hs, rfl⟩ := slots_cons h
    obtain ⟨xs, ys, hx, hy, rfl⟩ := ih hs
    refine ⟨(p.1, k) :: xs, ys, ?_, hy, rfl⟩
    rw [slots] at hx
    simp [slots, List.mapM_cons, hk, hx]

theorem distinct_of_nodup {vars : Vars} (h : (vars.map (·.1.stamp)).Nodup) : Distinct vars := by
  induction vars with
  | nil => intro p hp; cases hp
  | cons a vars ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at h
    intro p hp q hq he
    rcases List.mem_cons.mp hp with rfl | hp' <;> rcases List.mem_cons.mp hq with rfl | hq'
    · rfl
    · exact absurd he.symm (h.1 q hq')
    · exact absurd he (h.1 p hp')
    · exact ih h.2 p hp' q hq' he

/-- What `funOk` says about the variables. -/
theorem funOk_slots {f : C.fundef} (h : funOk Γ f) :
    ∃ xs ys, slots f.fd_params = some xs ∧ Distinct (xs ++ ys) ∧
      ((xs ++ ys).map (·.1.stamp)).Nodup ∧
      slots (f.fd_locals.map fun d => (d.id, d.ty)) = some ys ∧
      stmtOk Γ (labels f.fd_body) (xs ++ ys) f.fd_body := by
  simp only [funOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨_, hs⟩, h⟩ := h
  split at h
  · rename_i ids hi
    change slots (frame f) = some ids at hi
    obtain ⟨xs, ys, hx, hy, rfl⟩ := slots_append hi
    have he : (xs ++ ys).map (·.1.stamp) = (frame f).map (·.1.stamp) := by
      have := congrArg (List.map C.ident.stamp) (slots_fst hi)
      simpa only [List.map_map, Function.comp_def] using this
    rw [← he] at hs
    exact ⟨xs, ys, hx, distinct_of_nodup hs, hs, hy, h⟩
  · contradiction

/-- A function applied to arguments of its parameter types returns a value
    of its result type. -/
theorem runFun_typed (hφ : WellCalled Γ φ) {f : C.fundef} (hf : funOk Γ f)
    (hp : plain f.fd_body) {k : C.ikind} {ks : List C.ikind} (hs : signature f = some (k, ks))
    {vs : List Val} (ha : Args vs ks) : Sat (Num · (kindType k)) (runFun φ n f vs) := by
  obtain ⟨xs, ys, hx, hd, hn, hy, hb⟩ := funOk_slots hf
  obtain ⟨k', hk, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨ks', hks, hs⟩ := Option.bind_eq_some_iff.mp hs
  cases hs
  rw [slots_snd hx] at hks
  cases hks
  have hR : (kind f.fd_ret).isSome := by simp [hk]
  refine .step fun _ _ => .step fun ρ hρ => ?_
  obtain ⟨ht, hz⟩ := bindParams_typed hx ha (fun p hp q hq => hd p (by simp [hp]) q (by simp [hq])) hρ
  have ht : Typed (xs ++ ys) ρ := by
    intro p hp v hv
    rcases List.mem_append.mp hp with hp | hp
    · exact ht p hp v hv
    · rw [hz p.1.stamp] at hv
      · contradiction
      · intro q hq he
        rw [List.map_append, List.nodup_append] at hn
        exact hn.2.2 _ (List.mem_map.mpr ⟨q, hq, rfl⟩) _ (List.mem_map.mpr ⟨p, hp, rfl⟩) he
  refine (run_typed hφ hd hR f.fd_body hb hp ρ ht).bind fun o ho v hv => ?_
  exact (has_kind hk).mp (finish_typed (fun l σ hσ => resume_typed hφ hd hR _ hb hp _ σ hσ) n o ho v hv)

/-! ## Units -/

theorem lookup_mem {α β} [BEq α] [LawfulBEq α] {l : List (α × β)} {a : α} {b : β}
    (h : l.lookup a = some b) : (a, b) ∈ l := by
  induction l with
  | nil => contradiction
  | cons p l ih =>
    rw [List.lookup_cons] at h
    split at h
    · rename_i he
      cases h
      cases beq_iff_eq.mp he
      exact .head _
    · exact .tail _ (ih h)

theorem sigs_lookup {p : C.program} {Γ : Sigs} (hp : sigs p = some Γ)
    (hn : (Γ.map (·.1.stamp)).Nodup) {i : Nat} {f : C.fundef}
    (hf : (functions p).lookup i = some f) :
    ∃ s, signature f = some s ∧ f.fd_name.stamp = i ∧ (∃ l, ⟨.Gfundef f, l⟩ ∈ p) ∧
      ∀ id t, id.stamp = i → Γ.lookup id = some t → t = s := by
  induction p generalizing Γ with
  | nil => contradiction
  | cons g gs ih =>
    rcases g with ⟨d, l⟩
    cases d with
    | Gfundef g =>
      obtain ⟨s, hs, hp⟩ := Option.bind_eq_some_iff.mp hp
      obtain ⟨Γ', hg, hp⟩ := Option.bind_eq_some_iff.mp hp
      cases hp
      simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hn
      simp only [functions, List.lookup_cons] at hf
      split at hf
      · rename_i he
        cases hf
        have he := beq_iff_eq.mp he
        refine ⟨s, hs, he.symm, ⟨l, by simp⟩, fun id t hi ht => ?_⟩
        rw [List.lookup_cons] at ht
        split at ht
        · cases ht; rfl
        · exact absurd (hi.trans he) (hn.1 _ (lookup_mem ht))
      · rename_i he
        obtain ⟨s', h₁, h₂, ⟨l', h₃⟩, h₄⟩ := ih hg hn.2 hf
        refine ⟨s', h₁, h₂, ⟨l', by simp [h₃]⟩, fun id t hi ht => h₄ id t hi ?_⟩
        rw [List.lookup_cons] at ht
        split at ht
        · rename_i hj
          have hj := congrArg C.ident.stamp (beq_iff_eq.mp hj)
          simp [← hi, hj] at he
        · exact ht
    | _ =>
      obtain ⟨s', h₁, h₂, ⟨l', h₃⟩, h₄⟩ := ih hp hn hf
      exact ⟨s', h₁, h₂, ⟨l', by simp [h₃]⟩, h₄⟩

/-- What `shape` says about the functions of a unit. -/
theorem shape_sigs {p : C.program} (h : shape p) :
    ∃ Γ, sigs p = some Γ ∧ (Γ.map (·.1.name)).Nodup ∧ (Γ.map (·.1.stamp)).Nodup ∧
      (∃ i, i.name = "main" ∧ (i, (.IInt, [])) ∈ Γ) ∧ ∀ g ∈ p, globalOk Γ g := by
  unfold shape at h
  split at h
  · rename_i Γ hs
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq,
      List.all_eq_true] at h
    obtain ⟨⟨⟨h₁, h₂⟩, ⟨i, s⟩, h₃, h₄, h₅⟩, h₆⟩ := h
    exact ⟨Γ, hs, h₁, h₂, ⟨i, h₄, h₅ ▸ h₃⟩, h₆⟩
  · contradiction

/-- Calls between the functions of a unit respect their types. -/
theorem call_typed {p : C.program} {Γ : Sigs} (hs : sigs p = some Γ)
    (hn : (Γ.map (·.1.stamp)).Nodup) (hg : ∀ g ∈ p, globalOk Γ g) (hl : lowered p) (n : Nat) :
    WellCalled Γ (call (functions p) n) := by
  induction n with
  | zero => intro _ _ _ _ _ _ _ h; cases h
  | succ n ih =>
    intro id k ks hi vs v ha h
    rw [call_succ] at h
    obtain ⟨f, hf, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨s, h₁, _, ⟨l, h₂⟩, h₃⟩ := sigs_lookup hs hn hf
    cases h₃ id _ rfl hi
    exact runFun_typed ih (hg _ h₂) (List.all_eq_true.mp hl _ h₂) h₁ ha v h

/-- In a supported unit without blocks, every call that returns gives a
    value of the result type of the function. -/
theorem shape_typed {p : C.program} (h : shape p) (hl : lowered p) :
    ∃ Γ, sigs p = some Γ ∧ ∀ n, WellCalled Γ (call (functions p) n) := by
  obtain ⟨Γ, hs, _, hn, _, hg⟩ := shape_sigs h
  exact ⟨Γ, hs, call_typed hs hn hg hl⟩

end LCC.Cparser.CSemantics.Scalars
