/-
  Assignments that are done first. The normal form of a compound literal is
  `*(a, (b, &x))` with the assignments `a`, `b` to a local object `x`, where
  the commas have the type `tag`. The driver does these assignments at the
  start of the full expression, or of the operand after `,`, `&&`, `||` or of
  the branch after `?` and `:`. `full e` is `e` in this form.

  An assignment moves over an operand only if neither of them has a call, or
  if the operand does not depend on the memory (`cross`). Otherwise the
  expression stays as it is, and is not the driver's output.

  `full_ref`: where `e` has a value, `full e` has the same one.
-/
import LCC.Cparser.ObjectOrder
import LCC.Cparser.ObjectSame

namespace LCC.Cparser.CSemantics.Objects.Temp

/-! ## The form -/

/-- StructPassing groups commas to the left. -/
def commas (a : C.exp) : C.exp → C.exp
  | .mk (.EBinop .Ocomma b c _) _ => commas (commas a b) c
  | b => .mk (.EBinop .Ocomma a b b.etyp) b.etyp

/-- An object at a fixed place. -/
def fixed : C.exp → Bool
  | .mk (.EVar _) _ => true
  | .mk (.EUnop (.Odot _) e) _ => fixed e
  | _ => false

/-- The type of a comma between an assignment to a literal and the literal. -/
def tag : C.typ := .TNamed ⟨"__compound", 0⟩ []

variable (N : Names)

/-- An array or function. -/
def byReference (t : C.typ) : Bool :=
  match (N.type t).map Ctypes.access_mode with
  | some .By_reference => true
  | _ => false

/-- The value does not depend on the memory. -/
def quiet : C.exp → Bool
  | .mk (.EConst c) t =>
      match c with
      | .CInt .. | .CFloat .. | .CEnum .. => true
      | _ => byReference N t
  | .mk (.ESizeof _) _ | .mk (.EAlignof _) _ => true
  | .mk (.EVar _) t => byReference N t
  | _ => false

/-- The operator stores in the left operand. -/
def stores (op : C.binary_operator) : Bool :=
  match Scalars.binary op with
  | .assign | .update _ => true
  | _ => false

/-- `ys` may be done before `xs` and `a`. -/
def cross (still' : Bool) (xs : List C.exp) (a : C.exp) (ys : List C.exp) : Bool :=
  ys.isEmpty || (xs.all still && still a && ys.all still) || (xs.isEmpty && still')

/-- Assignments before an expression. -/
def precede : List C.exp → C.exp → C.exp
  | [], e => e
  | x :: xs, e => commas (xs.foldl commas x) e

/-- The same, if it has the type of `e`. -/
def settled (e : C.exp) (r : List C.exp × C.exp) : C.exp :=
  if N.type (precede r.1 r.2).etyp == N.type e.etyp then precede r.1 r.2 else e

mutual
/-- The assignments to do first, and the rest. -/
def out : C.exp → List C.exp × C.exp
  | .mk (.EUnop op e) t =>
      match op, outLiteral e with
      | .Oderef, some (xs, id) => (xs, .mk (.EVar id) t)
      | _, _ => ((out e).1, .mk (.EUnop op (out e).2) t)
  | .mk (.ECast u e) t => ((out e).1, .mk (.ECast u (out e).2) t)
  | .mk (.EBinop op a b u) t =>
      match op with
      | .Ocomma =>
          if N.type (commas (out a).2 (settled N b (out b))).etyp == N.type t then
            ((out a).1, commas (out a).2 (settled N b (out b)))
          else ([], .mk (.EBinop op a b u) t)
      | .Ologand | .Ologor => ((out a).1, .mk (.EBinop op (out a).2 (settled N b (out b)) u) t)
      | op =>
          if cross (if stores op then fixed (out a).2 else quiet N (out a).2) (out a).1 (out a).2 (out b).1 then
            ((out b).1 ++ (out a).1, .mk (.EBinop op (out a).2 (out b).2 u) t)
          else ([], .mk (.EBinop op a b u) t)
  | .mk (.EConditional c a b) t =>
      ((out c).1, .mk (.EConditional (out c).2 (settled N a (out a)) (settled N b (out b))) t)
  | .mk (.ECall f as) t =>
      if cross (quiet N (out f).2) [] (out f).2 (outList as).1 then
        ((out f).1 ++ (outList as).1, .mk (.ECall (out f).2 (outList as).2) t)
      else ([], .mk (.ECall f as) t)
  | e => ([], e)

def outList : List C.exp → List C.exp × List C.exp
  | [] => ([], [])
  | a :: as =>
      if cross (quiet N (out a).2) (out a).1 (out a).2 (outList as).1 then
        ((outList as).1 ++ (out a).1, (out a).2 :: (outList as).2)
      else ([], a :: as)

/-- The assignments to a literal and its object. -/
def outLiteral : C.exp → Option (List C.exp × C.ident)
  | .mk (.EBinop op a r u) _ =>
      if op == .Ocomma && u == tag then (outLiteral r).map fun (xs, id) => (edge a :: xs, id) else none
  | .mk (.EUnop op e) _ =>
      match op, e with
      | .Oaddrof, .mk (.EVar id) _ => some ([], id)
      | _, _ => none
  | _ => none

/-- An assignment whose right side is an expression of its own. -/
def edge : C.exp → C.exp
  | .mk (.EBinop op a b u) t =>
      if op == .Oassign then .mk (.EBinop op a (settled N b (out b)) u) t else .mk (.EBinop op a b u) t
  | e => e
end

/-- An expression in the form of the driver. -/
def full (e : C.exp) : C.exp := settled N e (out N e)

/-! ## Commas -/

variable {N} {Γ : Ctx} {K : Composites} {α β : Type}

/-- What a comma does. -/
theorem comma_iff {s t : Ctypes.type} {q : Option Ctypes.type} {l : Option (Out Item)}
    {r : Mem → Option (Out Item)} {i : Item} {m : Mem} {X : Log} :
    evalBinary K .Ocomma s t q l r = some (i, m, X) ↔ ∃ v m₁ A w B, rvalue K s l = some (v, m₁, A) ∧
      rvalue K t (r m₁) = some (w, m, B) ∧ i = .value w ∧ X = settle A ++ B := by
  simp only [evalBinary, Scalars.binary]
  constructor
  · intro h
    obtain ⟨⟨v, m₁, A⟩, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨w, m₂, B⟩, h₂, h⟩ := Option.bind_eq_some_iff.mp h
    cases h; exact ⟨v, m₁, A, w, B, h₁, h₂, rfl, rfl⟩
  · rintro ⟨v, m₁, A, w, B, h₁, h₂, rfl, rfl⟩
    rw [h₁]; simp only [Option.bind_eq_bind, Option.bind_some, h₂]; rfl

theorem rvalue_value (t : Ctypes.type) (v : Val) (m : Mem) (X : Log) :
    rvalue K t (some (.value v, m, X)) = some (v, m, X ++ []) := rfl

/-- The grouping of commas does not matter. -/
theorem commas_eval : ∀ (b a : C.exp) {ta tb : Ctypes.type} {q : Option Ctypes.type} {m m' : Mem} {i : Item}
    {X : Log}, Γ.type a = some ta → Γ.type b = some tb →
    evalBinary Γ.names.toComposites .Ocomma ta tb q (eval Γ m a) (eval Γ · b) = some (i, m', X) →
    (∃ t, Γ.type (commas a b) = some t) ∧ ∃ X', eval Γ m (commas a b) = some (i, m', X') ∧ Less X X'
  | .mk d t, a, ta, tb, q, m, m', i, X, ha, hb, h => by
      have plain : ∀ e : C.exp, Γ.type e = some tb →
          evalBinary Γ.names.toComposites .Ocomma ta tb q (eval Γ m a) (eval Γ · e) = some (i, m', X) →
          (∃ t, Γ.type (.mk (.EBinop .Ocomma a e e.etyp) e.etyp) = some t) ∧
            ∃ X', eval Γ m (.mk (.EBinop .Ocomma a e e.etyp) e.etyp) = some (i, m', X') ∧ Less X X' := by
        intro e he h
        refine ⟨⟨tb, he⟩, X, ?_, .refl X⟩
        simp only [eval, ha, he, Option.bind_eq_bind, Option.bind_some]
        rw [← h]; rfl
      cases d with
      | EBinop op b c u =>
        cases op with
        | Ocomma =>
          obtain ⟨v, m₁, A, w, B, h₁, h₂, rfl, rfl⟩ := comma_iff.mp h
          obtain ⟨⟨j, m₂, C⟩, h₃, h₂⟩ := Option.bind_eq_some_iff.mp h₂
          simp only [eval] at h₃
          obtain ⟨t₁, ht₁, h₃⟩ := Option.bind_eq_some_iff.mp h₃
          obtain ⟨t₂, ht₂, h₃⟩ := Option.bind_eq_some_iff.mp h₃
          obtain ⟨x, m₃, B₁, y, B₂, h₄, h₅, rfl, rfl⟩ := comma_iff.mp h₃
          cases h₂
          obtain ⟨⟨tc, htc⟩, Z, h₆, hZ⟩ := commas_eval b a (q := none) ha ht₁
            (comma_iff.mpr ⟨v, m₁, A, x, B₁, h₁, h₄, rfl, rfl⟩)
          obtain ⟨hy, Z₂, h₇, hZ₂⟩ := commas_eval c (commas a b) (q := none) htc ht₂
            (comma_iff.mpr ⟨x, m₃, Z ++ [], w, B₂, by rw [h₆]; rfl, h₅, rfl, rfl⟩)
          refine ⟨by simpa only [commas] using hy, Z₂, by simpa only [commas] using h₇, Less.trans ?_ hZ₂⟩
          have := hZ.settle.append (.refl B₂)
          simpa only [settle_append, settle_settle, List.append_assoc, List.append_nil,
            show settle [] = [] from rfl] using this
        | _ => exact plain _ hb h
      | _ => exact plain _ hb h

theorem value_iff {e : C.exp} {t : Ctypes.type} (ht : Γ.type e = some t) (m : Mem) :
    value Γ m e = rvalue Γ.names.toComposites t (eval Γ m e) := by
  simp only [value, ht, Option.bind_eq_bind, Option.bind_some]

theorem value_type {e : C.exp} {m : Mem} {o : Out Val} (h : value Γ m e = some o) :
    ∃ t, Γ.type e = some t := by
  obtain ⟨t, ht, _⟩ := Option.bind_eq_some_iff.mp h; exact ⟨t, ht⟩

theorem perform_cons {x : C.exp} {xs : List C.exp} {m m₂ : Mem} {L : Log} :
    perform Γ (x :: xs) m = some ((), m₂, L) ↔ ∃ v m₁ A B, value Γ m x = some (v, m₁, A) ∧
      perform Γ xs m₁ = some ((), m₂, B) ∧ L = A ++ B := by
  simp only [perform]
  constructor
  · intro h
    obtain ⟨⟨v, m₁, A⟩, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨_, _, B⟩, h₂, h⟩ := Option.bind_eq_some_iff.mp h
    cases h; exact ⟨v, m₁, A, B, h₁, h₂, rfl⟩
  · rintro ⟨v, m₁, A, B, h₁, h₂, rfl⟩
    simp only [h₁, Option.bind_eq_bind, Option.bind_some, after, h₂]; rfl

theorem perform_append : ∀ {xs ys : List C.exp} {m m₂ : Mem} {L : Log},
    perform Γ (xs ++ ys) m = some ((), m₂, L) ↔ ∃ m₁ A B, perform Γ xs m = some ((), m₁, A) ∧
      perform Γ ys m₁ = some ((), m₂, B) ∧ L = A ++ B
  | [], ys, m, m₂, L => by
      simp only [List.nil_append, perform]
      constructor
      · exact fun h => ⟨m, [], L, rfl, h, rfl⟩
      · rintro ⟨_, _, _, h, h', rfl⟩; cases h; exact h'
  | x :: xs, ys, m, m₂, L => by
      simp only [List.cons_append, perform_cons, perform_append (xs := xs)]
      constructor
      · rintro ⟨v, m₁, A, _, h₁, ⟨m₃, B, C, h₂, h₃, rfl⟩, rfl⟩
        exact ⟨m₃, A ++ B, C, ⟨v, m₁, A, B, h₁, h₂, rfl⟩, h₃, by rw [List.append_assoc]⟩
      · rintro ⟨m₃, _, C, ⟨v, m₁, A, B, h₁, h₂, rfl⟩, h₃, rfl⟩
        exact ⟨v, m₁, A, B ++ C, h₁, ⟨m₃, B, C, h₂, h₃, rfl⟩, by rw [List.append_assoc]⟩

theorem value_commas {a b : C.exp} {m m₁ m₂ : Mem} {v w : Val} {A B : Log}
    (h₁ : value Γ m a = some (v, m₁, A)) (h₂ : value Γ m₁ b = some (w, m₂, B)) :
    ∃ X, value Γ m (commas a b) = some (w, m₂, X) ∧ eval Γ m (commas a b) = some (.value w, m₂, X) ∧
      Less (settle A ++ B) X := by
  obtain ⟨ta, ha⟩ := value_type h₁
  obtain ⟨tb, hb⟩ := value_type h₂
  rw [value_iff ha] at h₁
  rw [value_iff hb] at h₂
  obtain ⟨⟨t, ht⟩, X, h, hX⟩ := commas_eval b a (q := none) ha hb
    (comma_iff.mpr ⟨v, m₁, A, w, B, h₁, h₂, rfl, rfl⟩)
  exact ⟨X, by rw [value_iff ht, h, rvalue_value, List.append_nil], h, hX⟩

theorem value_fold : ∀ (xs : List C.exp) (x : C.exp) {m m₁ m₂ : Mem} {v : Val} {A L : Log},
    value Γ m x = some (v, m₁, A) → perform Γ xs m₁ = some ((), m₂, L) →
    ∃ w X, value Γ m (xs.foldl commas x) = some (w, m₂, X) ∧ Less (A ++ L) X
  | [], x, m, m₁, m₂, v, A, L, h₁, h₂ => by
      cases h₂; exact ⟨v, A, h₁, by simpa using Less.refl A⟩
  | y :: ys, x, m, m₁, m₂, v, A, L, h₁, h₂ => by
      obtain ⟨u, m₃, Y, B, h₃, h₄, rfl⟩ := perform_cons.mp h₂
      obtain ⟨Z, h₅, _, hZ⟩ := value_commas h₁ h₃
      obtain ⟨w, X, h₆, hX⟩ := value_fold ys (commas x y) h₅ h₄
      refine ⟨w, X, h₆, Less.trans ?_ hX⟩
      rw [← List.append_assoc]
      exact (((Less.complete A).append (.refl Y)).trans hZ).append (.refl B)

/-- The assignments go before the expression. -/
theorem precede_eval {xs : List C.exp} {e : C.exp} {t : Ctypes.type} (ht : Γ.type e = some t) {m m₁ m₂ : Mem}
    {L X : Log} {w : Val} (h₁ : perform Γ xs m = some ((), m₁, L))
    (h₂ : rvalue Γ.names.toComposites t (eval Γ m₁ e) = some (w, m₂, X)) :
    ∃ X', rvalue Γ.names.toComposites t (eval Γ m (precede xs e)) = some (w, m₂, X') ∧
      Less (settle L ++ X) X' := by
  cases xs with
  | nil => cases h₁; exact ⟨X, h₂, .refl X⟩
  | cons x xs =>
    obtain ⟨v, m₃, A, B, h₃, h₄, rfl⟩ := perform_cons.mp h₁
    obtain ⟨u, Y, h₅, hY⟩ := value_fold xs x h₃ h₄
    obtain ⟨Z, _, h₆, hZ⟩ := value_commas h₅ (by rw [value_iff ht]; exact h₂)
    refine ⟨Z, by simp only [precede]; rw [h₆, rvalue_value, List.append_nil], Less.trans ?_ hZ⟩
    exact hY.settle.append (.refl X)

/-! ## Assignments that are done first -/

/-- After `xs`, `c'` does what is left of `c`. -/
def Hoisted (Γ : Ctx) (xs : List C.exp) (c c' : Mem → Option (Out α)) : Prop := ∀ m a m₂ X,
  c m = some (a, m₂, X) → ∃ m₀ L X', perform Γ xs m = some ((), m₀, L) ∧ c' m₀ = some (a, m₂, X') ∧
    Less X (settle L ++ X')

theorem Hoisted.none (c : Mem → Option (Out α)) : Hoisted Γ [] c c :=
  fun m _ _ X h => ⟨m, [], X, rfl, h, .refl X⟩

/-- An operator with one operand. -/
theorem Hoisted.op {xs : List C.exp} {c c' : Mem → Option (Out α)} {f : Option (Out α) → Option (Out β)}
    (hf : ∀ L r r', RefAt L r r' → RefAt L (f r) (f r')) (hn : f Option.none = Option.none)
    (h : Hoisted Γ xs c c') :
    Hoisted Γ xs (fun m => f (c m)) (fun m => f (c' m)) := by
  intro m b m₂ Z e
  dsimp only at e ⊢
  cases hc : c m with
  | none => rw [hc, hn] at e; contradiction
  | some o =>
    obtain ⟨a, m₁, X⟩ := o
    obtain ⟨m₀, L, X', h₁, h₂, hX⟩ := h m a m₁ X hc
    obtain ⟨Z', h₃, hZ⟩ := hf L _ _ (show RefAt L (some (a, m₁, X)) (c' m₀) by rw [h₂]; exact .done hX)
      b m₂ Z (by rw [← hc]; exact e)
    exact ⟨m₀, L, Z', h₁, h₃, hZ⟩

theorem settled_ref {e : C.exp} {r : List C.exp × C.exp} {t : Ctypes.type} (ht : Γ.type e = some t)
    (hr : Γ.type r.2 = Γ.type e) (h : Hoisted Γ r.1 (eval Γ · e) (eval Γ · r.2)) :
    RefNext Γ.names.toComposites t (eval Γ · e) (eval Γ · (settled Γ.names e r)) := by
  intro m
  unfold settled
  split
  · intro w m₂ X hw
    obtain ⟨m₀, L, X', h₁, h₂, hX⟩ := Hoisted.op (f := rvalue Γ.names.toComposites t)
      (fun _ _ _ h => rvalue_ref h) rfl h m w m₂ X hw
    obtain ⟨Z, h₃, hZ⟩ := precede_eval (hr.trans ht) h₁ h₂
    exact ⟨Z, h₃, hX.trans hZ⟩
  · exact .refl _

theorem settled_type (e : C.exp) (r : List C.exp × C.exp) :
    Γ.type (settled Γ.names e r) = Γ.type e := by
  unfold settled
  split
  · rename_i h; exact beq_iff_eq.mp h
  · rfl

/-! ## Assignments that move over an operand -/

/-- The result is the same in every memory. -/
def Quiet (c : Mem → Option (Out α)) : Prop := ∃ r : Option α, ∀ m, c m = r.map fun a => (a, m, [])

theorem fixed_quiet : ∀ {a : C.exp}, fixed a → Quiet (eval Γ · a)
  | .mk (.EVar id) _, _ => by
      refine ⟨(Γ.find id.stamp).map (.place · POfs.zero), fun m => ?_⟩
      simp only [eval]; cases Γ.find id.stamp <;> rfl
  | .mk (.EUnop (.Odot f) e) _, h => by
      obtain ⟨r, hr⟩ := fixed_quiet (a := e) (by simpa only [fixed] using h)
      refine ⟨(Γ.type e).bind fun t => r.bind fun
        | .place b o => member Γ.names.toComposites f t b o
        | .value _ => none, fun m => ?_⟩
      have hr := hr m
      dsimp only at hr
      simp only [eval, hr, evalUnary]
      cases Γ.type e with
      | none => rfl
      | some t => cases r with
        | none => rfl
        | some i => cases i with
          | value => rfl
          | place b o =>
            simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]
            cases member Γ.names.toComposites f t b o <;> rfl

theorem quiet_quiet {a : C.exp} (h : quiet Γ.names a) {t : Ctypes.type} (ht : Γ.type a = some t) :
    Quiet (fun m => rvalue Γ.names.toComposites t (eval Γ m a)) := by
  have value : ∀ {v : Option Val}, (∀ m, eval Γ m a = v.map fun v => (.value v, m, [])) →
      Quiet (fun m => rvalue Γ.names.toComposites t (eval Γ m a)) := by
    intro v hv
    refine ⟨v, fun m => ?_⟩
    dsimp only; rw [hv]; cases v <;> rfl
  have place : ∀ {b : Option Block}, byReference Γ.names a.etyp →
      (∀ m, eval Γ m a = b.map fun b => (.place b POfs.zero, m, [])) →
      Quiet (fun m => rvalue Γ.names.toComposites t (eval Γ m a)) := by
    intro b hr hb
    refine ⟨b.map (.Vptr · POfs.zero), fun m => ?_⟩
    have : Ctypes.access_mode t = .By_reference := by
      unfold byReference at hr
      rw [show Γ.names.type a.etyp = some t from ht, Option.map_some] at hr
      split at hr
      · rename_i h; exact Option.some.inj h
      · contradiction
    dsimp only; rw [hb]
    cases b with
    | none => rfl
    | some b => simp only [Option.map_some, rvalue, fetch, this, Option.bind_eq_bind, Option.bind_some]; rfl
  rcases a with ⟨d, ty⟩
  cases d with
  | EConst c =>
    cases c with
    | CInt n k _ => exact value (v := some _) fun m => by simp only [eval]; rfl
    | CEnum _ n => exact value (v := some _) fun m => by simp only [eval]; rfl
    | CFloat f k => exact value (v := real f k) fun m => by simp only [eval]; cases real f k <;> rfl
    | CStr c =>
      exact place (b := Γ.layout.literal (.CStr c)) h fun m => by
        simp only [eval]; cases Γ.layout.literal _ <;> rfl
    | CWStr c k =>
      exact place (b := Γ.layout.literal (.CWStr c k)) h fun m => by
        simp only [eval]; cases Γ.layout.literal _ <;> rfl
  | ESizeof u =>
    exact value (v := (Γ.names.type u).map fun t =>
      Vptrofs (POfs.repr (Γ.names.size t))) fun m => by simp only [eval]; cases Γ.names.type u <;> rfl
  | EAlignof u =>
    exact value (v := (Γ.names.type u).map fun t =>
      Vptrofs (POfs.repr (Ctypes.alignof Γ.names.env t))) fun m => by
        simp only [eval]; cases Γ.names.type u <;> rfl
  | EVar id => exact place (b := Γ.find id.stamp) h fun m => by simp only [eval]; cases Γ.find id.stamp <;> rfl
  | _ => simp [quiet] at h

/-- `ys` may be done before `xs` and `c`. -/
def Cross (xs : List C.exp) (c : Mem → Option (Out α)) (ys : List C.exp) : Prop :=
  ys = [] ∨ (Moves c ∧ xs.all still ∧ ys.all still) ∨ (xs = [] ∧ Quiet c)

theorem cross_run {b : Bool} {xs ys : List C.exp} {a : C.exp} (h : cross b xs a ys)
    {c : Mem → Option (Out α)} (hm : still a → Moves c) (hq : b → Quiet c) : Cross xs c ys := by
  simp only [cross, Bool.or_eq_true, Bool.and_eq_true, List.isEmpty_iff] at h
  rcases h with (h | h) | h
  · exact .inl h
  · exact .inr (.inl ⟨hm h.1.2, h.1.1, h.2⟩)
  · exact .inr (.inr ⟨h.1, hq h.2⟩)

theorem perform_moves : ∀ {xs : List C.exp}, xs.all still → Moves (perform Γ xs)
  | [], _ => .done (fun _ _ => .rfl) (fun _ _ => .rfl) rfl
  | x :: xs, h => by
      simp only [List.all_cons, Bool.and_eq_true] at h
      exact MovesAfter.bind (value_moves h.1) fun _ X =>
        (after_moves (perform_moves h.2) X).mono (by simp) (by simp) (by simp)

theorem Moves.quiet {c : Mem → Option (Out α)} (h : Moves c) {m m' : Mem} {a : α} {X : Log}
    (e : c m = some (a, m', X)) : events X = [] := (h _ _ _ _ e).2.2.1

theorem Cross.run {xs ys : List C.exp} {c : Mem → Option (Out α)} (h : Cross xs c ys)
    {m m₀ m₁ m₂ : Mem} {a : α} {L X Y : Log} (h₁ : perform Γ xs m = some ((), m₀, L))
    (h₂ : c m₀ = some (a, m₁, X)) (h₃ : perform Γ ys m₁ = some ((), m₂, Y))
    (ha : apart (settle L ++ X) Y) : ∃ m₃ m₄ L' X', perform Γ ys m = some ((), m₃, Y) ∧
      perform Γ xs m₃ = some ((), m₄, L') ∧ c m₄ = some (a, m₂, X') ∧ settle L' ++ X' = settle L ++ X ∧
      (events Y = [] ∨ events L ++ events X = []) := by
  rcases h with rfl | ⟨hc, hx, hy⟩ | ⟨rfl, r, hr⟩
  · cases h₃; exact ⟨m, m₀, L, X, rfl, h₁, h₂, rfl, .inl rfl⟩
  · have hP : Moves fun m => (perform Γ xs m).bind fun r => (c r.2.1).bind fun s =>
        some (s.1, s.2.1, settle r.2.2 ++ s.2.2) :=
      MovesAfter.bind (perform_moves hx) fun _ L => MovesAfter.bind
        (k := fun s => some (s.1, s.2.1, settle L ++ s.2.2)) hc fun a Y =>
          show MovesAfter ([] ++ L ++ Y) (fun m => some (a, m, settle L ++ Y)) by logs_moves
    have e : (fun m => (perform Γ xs m).bind fun r => (c r.2.1).bind fun s =>
        some (s.1, s.2.1, settle r.2.2 ++ s.2.2)) m = some (a, m₁, settle L ++ X) := by
      simp only [h₁, Option.bind_some, h₂]
    obtain ⟨m₃, h₄, h₅⟩ := hP.swap (perform_moves hy) e h₃ ha
    obtain ⟨⟨_, m₄, L'⟩, h₆, h₅⟩ := Option.bind_eq_some_iff.mp h₅
    obtain ⟨⟨_, _, X'⟩, h₇, h₈⟩ := Option.bind_eq_some_iff.mp h₅
    simp only [Option.some.injEq, Prod.mk.injEq] at h₈
    obtain ⟨rfl, rfl, h₉⟩ := h₈
    exact ⟨m₃, m₄, L', X', h₄, h₆, h₇, h₉, .inl (Moves.quiet (perform_moves hy) h₃)⟩
  · cases h₁
    rw [hr] at h₂
    obtain ⟨a, rfl, h₂⟩ := Option.map_eq_some_iff.mp h₂
    cases h₂
    exact ⟨m₂, m₂, [], [], h₃, rfl, by rw [hr]; rfl, rfl, .inr rfl⟩

/-! ## Operators with two operands -/

/-- The left operand, as the operator uses it. -/
def left (K : Composites) (op : C.binary_operator) (s : Ctypes.type) (r : Option (Out Item)) :
    Option (Out Item) :=
  if stores op then r else (rvalue K s r).bind fun o => some (.value o.1, o.2)

/-- What the operator does with its operands. -/
def rest (K : Composites) (op : C.binary_operator) (s t : Ctypes.type) (u : Option Ctypes.type)
    (i : Item) (X : Log) (o : Out Val) : Option (Out Item) :=
  evalBinary K op s t u (some (i, o.2.1, X)) fun _ => some (.value o.1, o.2)

variable {op : C.binary_operator} {s t : Ctypes.type} {u : Option Ctypes.type}

theorem left_ref {L : Log} {r r' : Option (Out Item)} (h : RefAt L r r') :
    RefAt L (left K op s r) (left K op s r') := by
  unfold left
  split
  · exact h
  · exact (rvalue_ref h).bind fun _ _ _ _ hX => .done hX

theorem left_value {r : Option (Out Item)} {i : Item} {m : Mem} {X : Log}
    (h : left K op s r = some (i, m, X)) : stores op ∨ ∃ v, i = .value v := by
  unfold left at h
  split at h
  · rename_i hs; exact .inl hs
  · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact .inr ⟨_, h.1.symm⟩

/-- The operands are evaluated one after the other, then the operator is applied. -/
theorem binary_rest (hop : op ≠ .Ocomma ∧ op ≠ .Ologand ∧ op ≠ .Ologor) (r : Option (Out Item))
    (q : Mem → Option (Out Item)) :
    evalBinary K op s t u r q = (left K op s r).bind fun a => (rvalue K t (q a.2.1)).bind fun b =>
      rest K op s t u a.1 a.2.2 b := by
  obtain ⟨h₁, h₂, h₃⟩ := hop
  have valueRest : ∀ (v : Val) (m : Mem) (X : Log), rvalue K s (some (.value v, m, X)) = some (v, m, X) :=
    fun v m X => by rw [rvalue_value, List.append_nil]
  have valueRest' : ∀ (v : Val) (m : Mem) (X : Log), rvalue K t (some (.value v, m, X)) = some (v, m, X) :=
    fun v m X => by rw [rvalue_value, List.append_nil]
  cases op <;> first | contradiction | skip
  all_goals
    simp only [left, stores, Scalars.binary, Bool.false_eq_true, if_false, if_true, rest, evalBinary,
      Option.bind_eq_bind]
  all_goals first
    | (rcases rvalue K s r with _ | ⟨_, _, _⟩
       · rfl
       · simp only [Option.bind_some, valueRest]
         rcases rvalue K t (q _) with _ | ⟨_, _, _⟩
         · rfl
         · simp only [Option.bind_some, valueRest']; done)
    | (rcases r with _ | ⟨_ | _, _, _⟩
       · rfl
       · simp only [Option.bind_some]
         rcases rvalue K t (q _) with _ | ⟨_, _, _⟩
         · rfl
         · simp only [Option.bind_some, valueRest']
       · simp only [Option.bind_some]
         rcases rvalue K t (q _) with _ | ⟨_, _, _⟩ <;> rfl)

end LCC.Cparser.CSemantics.Objects.Temp
