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

/-- A number. -/
def number : C.exp → Bool
  | .mk (.EConst (.CInt ..)) _ | .mk (.EConst (.CFloat ..)) _ | .mk (.EConst (.CEnum ..)) _
  | .mk (.ESizeof _) _ | .mk (.EAlignof _) _ => true
  | _ => false

/-- No argument becomes a `_Bool`, so that no conversion uses a pointer. -/
def direct (t : C.typ) : Bool :=
  match (N.type t).map Cop.classify_fun with
  | some (.fun_case_f ts _ _) => ts.all (!isBool ·)
  | _ => false

/-- The conversion of the argument to its parameter does not depend on the memory. -/
def steady (plain : Bool) (a : C.exp) : Bool := number a || (plain && quiet N a)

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
      if cross (quiet N (out f).2) [] (out f).2 (outList (direct N f.etyp) as).1 then
        ((out f).1 ++ (outList (direct N f.etyp) as).1, .mk (.ECall (out f).2 (outList (direct N f.etyp) as).2) t)
      else ([], .mk (.ECall f as) t)
  | e => ([], e)

/-- `plain` arguments do not become a `_Bool`. -/
def outList (plain : Bool) : List C.exp → List C.exp × List C.exp
  | [] => ([], [])
  | a :: as =>
      if cross (steady N plain (out a).2) (out a).1 (out a).2 (outList plain as).1 then
        ((outList plain as).1 ++ (out a).1, (out a).2 :: (outList plain as).2)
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
    evalBinary K .Ocomma s t q l r = some (i, m, X) ↔ ∃ v m₁ A w B, load K s l = some (v, m₁, A) ∧
      load K t (r m₁) = some (w, m, B) ∧ i = .value w ∧ X = settle A ++ B := by
  simp only [evalBinary, Scalars.binary]
  constructor
  · intro h
    obtain ⟨⟨v, m₁, A⟩, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨w, m₂, B⟩, h₂, h⟩ := Option.bind_eq_some_iff.mp h
    cases h; exact ⟨v, m₁, A, w, B, h₁, h₂, rfl, rfl⟩
  · rintro ⟨v, m₁, A, w, B, h₁, h₂, rfl, rfl⟩
    rw [h₁]; simp only [Option.bind_eq_bind, Option.bind_some, h₂]; rfl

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
    value Γ m e = load Γ.names.toComposites t (eval Γ m e) := by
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
  exact ⟨X, by rw [value_iff ht, h, load_value], h, hX⟩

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
    (h₂ : load Γ.names.toComposites t (eval Γ m₁ e) = some (w, m₂, X)) :
    ∃ X', load Γ.names.toComposites t (eval Γ m (precede xs e)) = some (w, m₂, X') ∧
      Less (settle L ++ X) X' := by
  cases xs with
  | nil => cases h₁; exact ⟨X, h₂, .refl X⟩
  | cons x xs =>
    obtain ⟨v, m₃, A, B, h₃, h₄, rfl⟩ := perform_cons.mp h₁
    obtain ⟨u, Y, h₅, hY⟩ := value_fold xs x h₃ h₄
    obtain ⟨Z, _, h₆, hZ⟩ := value_commas h₅ (by rw [value_iff ht]; exact h₂)
    refine ⟨Z, by simp only [precede]; rw [h₆, load_value], Less.trans ?_ hZ⟩
    exact hY.settle.append (.refl X)

/-! ## Assignments that are done first -/

/-- After `xs`, `c'` does what is left of `c`. -/
def Hoisted (Γ : Ctx) (xs : List C.exp) (c c' : Mem → Option (Out α)) : Prop := ∀ m a m₂ X,
  c m = some (a, m₂, X) → ∃ m₀ L X', perform Γ xs m = some ((), m₀, L) ∧ c' m₀ = some (a, m₂, X') ∧
    Less X (settle L ++ X')

theorem Hoisted.none (c : Mem → Option (Out α)) : Hoisted Γ [] c c :=
  fun m _ _ X h => ⟨m, [], X, rfl, h, .refl X⟩

/-- An operator with one operand. -/
theorem Hoisted.op {xs : List C.exp} {c c' : Mem → Option (Out α)} {f f' : Option (Out α) → Option (Out β)}
    (h : Hoisted Γ xs c c') (hf : ∀ L r r', RefAt L r r' → RefAt L (f r) (f' r')) (hn : f Option.none = Option.none) :
    Hoisted Γ xs (fun m => f (c m)) (fun m => f' (c' m)) := by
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
    obtain ⟨m₀, L, X', h₁, h₂, hX⟩ := h.op (f := load Γ.names.toComposites t)
      (fun _ _ _ h => load_ref h) rfl m w m₂ X hw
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
      refine ⟨(Γ.type e).bind fun t => r.bind fun i => i.base.bind fun p =>
        member Γ.names.toComposites f t p.1 p.2, fun m => ?_⟩
      have hr := hr m
      dsimp only at hr
      simp only [eval, hr, evalUnary]
      cases Γ.type e with
      | none => rfl
      | some t => cases r with
        | none => rfl
        | some i =>
          simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]
          cases i.base with
          | none => rfl
          | some p =>
            simp only [Option.bind_some]
            cases member Γ.names.toComposites f t p.1 p.2 <;> rfl

theorem quiet_quiet {a : C.exp} (h : quiet Γ.names a) {t : Ctypes.type} (ht : Γ.type a = some t) :
    Quiet (fun m => load Γ.names.toComposites t (eval Γ m a)) := by
  have value : ∀ {v : Option Val}, (∀ m, eval Γ m a = v.map fun v => (.value v, m, [])) →
      Quiet (fun m => load Γ.names.toComposites t (eval Γ m a)) := by
    intro v hv
    refine ⟨v, fun m => ?_⟩
    dsimp only; rw [hv]; cases v <;> rfl
  have place : ∀ {b : Option Block}, byReference Γ.names a.etyp →
      (∀ m, eval Γ m a = b.map fun b => (.place b POfs.zero, m, [])) →
      Quiet (fun m => load Γ.names.toComposites t (eval Γ m a)) := by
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
    | some b => simp only [Option.map_some, load, fetch, this, Option.bind_eq_bind, Option.bind_some]; rfl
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
  | [], _ => .done (fun _ _ => id) (fun _ _ => .rfl) rfl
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
  if stores op then r else (load K s r).bind fun o => some (.value o.1, o.2)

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
  · exact (load_ref h).bind fun _ _ _ _ hX => .done hX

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
    evalBinary K op s t u r q = (left K op s r).bind fun a => (load K t (q a.2.1)).bind fun b =>
      rest K op s t u a.1 a.2.2 b := by
  obtain ⟨h₁, h₂, h₃⟩ := hop
  cases op <;> first | contradiction | skip
  all_goals
    simp only [left, stores, Scalars.binary, Bool.false_eq_true, if_false, if_true, rest, evalBinary,
      Option.bind_eq_bind, rvalue, Option.bind_some]
  case Oassign | Oadd_assign | Osub_assign | Omul_assign | Odiv_assign | Omod_assign | Oand_assign | Oor_assign | Oxor_assign | Oshl_assign | Oshr_assign =>
    cases r with
    | none => rfl
    | some x =>
      obtain ⟨v, m, X⟩ := x
      rcases h : load K t (q m) with _ | ⟨w, m', Y⟩ <;> simp only [Option.bind_some, h, load_value] <;> rfl
  all_goals
    cases load K s r with
    | none => rfl
    | some x =>
      obtain ⟨v, m, X⟩ := x
      rcases h : load K t (q m) with _ | ⟨w, m', Y⟩ <;> cases h' : look s v <;>
        simp only [Option.bind_some, Option.map_some, Option.map_none, Option.bind_none, h, h', load_value, use]

theorem less_pair {X X' Y Y' L₁ L₂ : Log} (hX : Less X (settle L₁ ++ X')) (hY : Less Y (settle L₂ ++ Y'))
    (he : events L₂ = [] ∨ events L₁ ++ events X' = []) :
    Less (X ++ Y) (settle (L₂ ++ L₁) ++ (X' ++ Y')) where
  cover a ha := by
    have h₁ : a ∈ settle L₁ ++ X' ∨ a ∈ settle L₂ ++ Y' := by
      simp only [settle_append, List.mem_append] at ha ⊢
      rcases ha with (h | h) | (h | h) <;> simp [h]
    rcases h₁ with h | h
    · exact (hX.append (.refl Y)).cover a (List.mem_append_left _ h)
    · exact ((Less.refl X).append hY).cover a (List.mem_append_right _ h)
  events := by
    have h₁ := hX.events
    have h₂ := hY.events
    simp only [events_append, events_settle] at h₁ h₂ ⊢
    rw [← h₁, ← h₂]
    rcases he with h | h
    · simp [h]
    · obtain ⟨h₃, h₄⟩ := List.append_eq_nil_iff.mp h
      simp [h₃, h₄]

/-- Complete accesses do not count for a sequence point. -/
theorem effects_settle (X : Log) : effects (settle X) = [] := by
  simp only [effects, List.filter_eq_nil_iff, settle, List.mem_map]
  rintro a ⟨c, _, rfl⟩
  cases c with
  | event => simp
  | bytes k => cases k <;> simp

theorem less_pair_effects {X X' Y Y' L₁ L₂ : Log} (hX : Less X (settle L₁ ++ X'))
    (hY : Less Y (settle L₂ ++ Y')) : ∀ a ∈ effects (X' ++ Y'), a ∈ effects (X ++ Y) ∨
      Finished (effects (X ++ Y)) a := by
  have := (hX.effects).append hY.effects
  simp only [effects_append, effects_settle, List.nil_append] at this ⊢
  exact this.cover

theorem of_guard {p q : Prop} [Decidable p] [Decidable q] (hpq : p → q) {γ : Type} {k : Unit → Option γ}
    {c : γ} (h : ((guard p : Option Unit).bind k) = some c) : k () = some c ∧ q := by
  by_cases hp : p
  · simp only [_root_.guard, if_pos hp] at h; exact ⟨h, hpq hp⟩
  · simp only [_root_.guard, if_neg hp] at h; cases h

theorem binary_ops (hop : op ≠ .Ocomma ∧ op ≠ .Ologand ∧ op ≠ .Ologor) :
    Scalars.binary op ≠ .comma ∧ Scalars.binary op ≠ .both ∧ Scalars.binary op ≠ .either := by
  obtain ⟨h₁, h₂, h₃⟩ := hop
  cases op <;> first | contradiction | exact ⟨nofun, nofun, nofun⟩

theorem use_iff {t : Ctypes.type} {v : Val} {m : Mem} {Y : Log} {o : Out Val} :
    use t (v, m, Y) = some o ↔ ∃ Z, look t v = some Z ∧ o = (v, m, Y ++ Z) := by
  rw [use_bind, Option.bind_eq_some_iff]
  exact ⟨fun ⟨Z, h, e⟩ => ⟨Z, h, (Option.some.inj e).symm⟩, fun ⟨Z, h, e⟩ => ⟨Z, h, by rw [e]⟩⟩

/-- What an operator with two values does with them. -/
theorem use_two {γ : Type} {s t : Ctypes.type} {v w : Val} {m m' : Mem} {X Y : Log} {k : Out Val → Out Val → Option γ}
    {c : γ} (h : ((use s (w, m, X)).bind fun a => (use t (v, m', Y)).bind (k a)) = some c) :
    ∃ Z Z', look s w = some Z ∧ look t v = some Z' ∧ k (w, m, X ++ Z) (v, m', Y ++ Z') = some c := by
  obtain ⟨_, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨Z, hz, rfl⟩ := use_iff.mp h₁
  obtain ⟨_, h₃, h₄⟩ := Option.bind_eq_some_iff.mp h₂
  obtain ⟨Z', hz', rfl⟩ := use_iff.mp h₃
  exact ⟨Z, Z', hz, hz', h₄⟩

theorem use_one {γ : Type} {t : Ctypes.type} {v : Val} {m : Mem} {Y : Log} {k : Out Val → Option γ}
    {c : γ} (h : (use t (v, m, Y)).bind k = some c) : ∃ Z, look t v = some Z ∧ k (v, m, Y ++ Z) = some c := by
  obtain ⟨_, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨Z, hz, rfl⟩ := use_iff.mp h₁
  exact ⟨Z, hz, h₂⟩

theorem use_some {t : Ctypes.type} {v : Val} {Z : Log} (h : look t v = some Z) (m : Mem) (X : Log) :
    use t (v, m, X) = some (v, m, X ++ Z) := by rw [use_bind, h]; rfl

theorem rvalue_use (t : Ctypes.type) (v : Val) (m : Mem) (X : Log) :
    rvalue K t (some (.value v, m, X)) = use t (v, m, X) := by rw [rvalue, load_value, Option.bind_some]

theorem apart_left {X Y Z Z' : Log} (h : apart (X ++ Z) (Y ++ Z')) : apart X Y :=
  apart_less (fun _ h => .inl (List.mem_append_left _ h)) (fun _ h => .inl (List.mem_append_left _ h)) h

theorem rest_apart (hop : op ≠ .Ocomma ∧ op ≠ .Ologand ∧ op ≠ .Ologor) {i : Item}
    (hi : stores op ∨ ∃ v, i = .value v) {v : Val} {m : Mem} {X Y : Log} {o : Out Item}
    (h : rest K op s t u i X (v, m, Y) = some o) : apart X Y := by
  revert h
  unfold rest evalBinary
  split
  · obtain hi | ⟨w, rfl⟩ := hi
    · cases hi
    intro h
    simp only [load_value, rvalue_use, Option.bind_eq_bind, Option.bind_some] at h
    obtain ⟨Z, _, h⟩ := use_one h
    exact apart_left (Z := []) (by rw [List.append_nil]; exact (of_guard id h).2)
  · split
    · rename_i o hb
      obtain hi | ⟨w, rfl⟩ := hi
      · simp only [stores, hb, Bool.false_eq_true] at hi
      intro h
      simp only [rvalue_use, Option.bind_eq_bind] at h
      obtain ⟨Z, Z', _, _, h⟩ := use_two h
      exact apart_left (of_guard id h).2
    · rename_i hb; exact absurd hb (binary_ops hop).1
    · rename_i hb; exact absurd hb (binary_ops hop).2.1
    · rename_i hb; exact absurd hb (binary_ops hop).2.2
    · intro h
      simp only [rvalue_use, Option.bind_eq_bind, Option.bind_some] at h
      obtain ⟨Z, _, h⟩ := use_one h
      exact apart_left (Z := []) (by rw [List.append_nil]; exact (of_guard id h).2)
    · intro h
      simp only [rvalue_use, Option.bind_eq_bind, Option.bind_some] at h
      obtain ⟨Z, _, h⟩ := use_one h
      obtain ⟨⟨old, R⟩, hR, h⟩ := Option.bind_eq_some_iff.mp h
      exact apart_left (of_guard id h).2
    · intro h; cases h

/-- The rest of an operator with smaller logs. -/
theorem rest_less (hop : op ≠ .Ocomma ∧ op ≠ .Ologand ∧ op ≠ .Ologor) {i j : Item}
    (hi : stores op ∨ ∃ v, i = .value v) {v : Val} {m m' : Mem} {X X' Y Y' L₁ L₂ Z : Log}
    (hX : Less X (settle L₁ ++ X')) (hY : Less Y (settle L₂ ++ Y'))
    (he : events L₂ = [] ∨ events L₁ ++ events X' = [])
    (h : rest K op s t u i X (v, m, Y) = some (j, m', Z)) :
    ∃ Z', rest K op s t u i X' (v, m, Y') = some (j, m', Z') ∧ Less Z (settle (L₂ ++ L₁) ++ Z') := by
  have tru : ∀ {q : Prop} [Decidable q], q → (guard q : Option Unit) = some () := fun h => if_pos h
  revert h
  unfold rest evalBinary
  split
  · obtain hi | ⟨w, rfl⟩ := hi
    · cases hi
    intro h
    simp only [load_value, rvalue_use, Option.bind_eq_bind, Option.bind_some] at h ⊢
    obtain ⟨Z₂, hz₂, h⟩ := use_one h
    have hY := less_left hY (.refl Z₂)
    obtain ⟨h, hp⟩ := of_guard (apart_less hX.drop hY.drop) h
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact ⟨_, by simp only [use_some hz₂, tru hp, Option.bind_some, ha, hb]; rfl, less_pair hX hY he⟩
  · split
    · rename_i o hb
      obtain hi | ⟨w, rfl⟩ := hi
      · simp only [stores, hb, Bool.false_eq_true] at hi
      intro h
      simp only [rvalue_use, Option.bind_eq_bind] at h ⊢
      obtain ⟨Z₁, Z₂, hz₁, hz₂, h⟩ := use_two h
      have hX := less_left hX (.refl Z₁)
      have hY := less_left hY (.refl Z₂)
      have he : events L₂ = [] ∨ events L₁ ++ events (X' ++ Z₁) = [] := he.imp id fun h => by
        rw [events_append, events_look hz₁, List.append_nil]; exact h
      obtain ⟨h, hp⟩ := of_guard (apart_less hX.drop hY.drop) h
      obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      exact ⟨_, by simp only [use_some hz₁, use_some hz₂, tru hp, Option.bind_some, ha]; rfl, less_pair hX hY he⟩
    · rename_i hb; exact absurd hb (binary_ops hop).1
    · rename_i hb; exact absurd hb (binary_ops hop).2.1
    · rename_i hb; exact absurd hb (binary_ops hop).2.2
    · intro h
      simp only [rvalue_use, Option.bind_eq_bind, Option.bind_some] at h ⊢
      obtain ⟨Z₂, hz₂, h⟩ := use_one h
      have hY := less_left hY (.refl Z₂)
      have hXY := less_pair hX hY he
      obtain ⟨h, hp⟩ := of_guard (apart_less hX.drop hY.drop) h
      obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨_, m₂, W⟩, hb, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨h, hq⟩ := of_guard (apart_less (less_pair_effects hX hY) fun _ h => .inl h) h
      cases h
      refine ⟨X' ++ (Y' ++ Z₂) ++ W, by
        simp only [use_some hz₂, tru hp, Option.bind_some, ha, hb, tru hq]; rfl, ?_⟩
      have := hXY.append (.refl W)
      simpa only [List.append_assoc] using this
    · intro h
      simp only [rvalue_use, Option.bind_eq_bind, Option.bind_some] at h ⊢
      obtain ⟨Z₂, hz₂, h⟩ := use_one h
      have hY := less_left hY (.refl Z₂)
      obtain ⟨⟨old, R⟩, hR, h⟩ := Option.bind_eq_some_iff.mp h
      have hR' : events R = [] := by
        have := (load_moves (K := K) (t := s) (r := fun m => some (i, m, []))
          (.done (fun _ _ => id) (fun _ _ => .rfl) rfl)) m old m R (by
            simp only [load, Option.bind_eq_bind, Option.bind_some, hR]; rfl)
        exact this.2.2.1
      have hXR : Less (X ++ R) (settle L₁ ++ (X' ++ R)) := less_left hX (.refl R)
      obtain ⟨h, hp⟩ := of_guard (apart_less hXR.drop hY.drop) h
      obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨u', hu, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨_, m₂, W⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨h, hq⟩ := of_guard (apart_less (less_pair_effects hX hY) fun _ h => .inl h) h
      cases h
      refine ⟨X' ++ R ++ (Y' ++ Z₂) ++ W, by
        simp only [use_some hz₂, hR, tru hp, Option.bind_some, ha, hu, hb, hc, tru hq]; rfl, ?_⟩
      have := (less_pair hXR hY (he.imp id fun h => by rw [events_append, hR', List.append_nil]; exact h)).append
        (.refl W)
      simpa only [List.append_assoc] using this
    · intro h; cases h

/-- Accesses in progress conflict like complete ones. -/
theorem apart_settled {X Y : Log} (h : apart X (settle Y)) : apart X Y := by
  rw [apart_iff] at h ⊢
  intro a ha b hb
  by_cases hp : ∃ c lo hi, b = .bytes .pending c lo hi
  · obtain ⟨c, lo, hi, rfl⟩ := hp
    refine Eq.trans ?_ (h a ha _ (Less.mem_settle_iff.mpr (.inr ⟨c, lo, hi, rfl, hb⟩)))
    cases a with
    | event => rfl
    | bytes k => cases k <;> rfl
  · exact h a ha b (Less.mem_settle_iff.mpr (.inl ⟨hb, fun c lo hi e => hp ⟨c, lo, hi, e⟩⟩))

theorem binary_hoisted (hop : op ≠ .Ocomma ∧ op ≠ .Ologand ∧ op ≠ .Ologor) {xs ys : List C.exp}
    {l l' r r' : Mem → Option (Out Item)} (hl : Hoisted Γ xs l l')
    (hr : Hoisted Γ ys (fun m => load K t (r m)) (fun m => load K t (r' m)))
    (hc : Cross xs (fun m => left K op s (l' m)) ys) :
    Hoisted Γ (ys ++ xs) (fun m => evalBinary K op s t u (l m) r) (fun m => evalBinary K op s t u (l' m) r') := by
  intro m j m' Z h
  dsimp only at h ⊢
  rw [binary_rest hop] at h
  obtain ⟨⟨i, m₁, X⟩, h₁, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨v, m₂, Y⟩, h₂, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h₂ h
  have hl' : Hoisted Γ xs (fun m => left K op s (l m)) (fun m => left K op s (l' m)) :=
    hl.op (f := left K op s) (fun _ _ _ h => left_ref h) (by unfold left; split <;> rfl)
  obtain ⟨m₀, L₁, X', p₁, h₃, hX⟩ := hl' m _ _ _ h₁
  obtain ⟨m₃, L₂, Y', p₂, h₄, hY⟩ := hr m₁ _ _ _ h₂
  -- the operands do not conflict
  have ha : apart X Y := rest_apart hop (left_value h₁) h
  have ha' : apart (settle L₁ ++ X') L₂ := apart_settled
    (apart_less hX.cover (fun a h => hY.cover a (List.mem_append_left _ h)) ha)
  obtain ⟨m₄, m₅, L₁', X'', q₁, q₂, h₅, hlog, he⟩ := hc.run p₁ h₃ p₂ ha'
  have hX' : Less X (settle L₁' ++ X'') := hlog ▸ hX
  have he' : events L₂ = [] ∨ events L₁' ++ events X'' = [] := he.imp id fun h => by
    have := congrArg events hlog
    simp only [events_append, events_settle] at this
    rw [this]; exact h
  obtain ⟨Z', h₆, hZ⟩ := rest_less hop (left_value h₁) hX' hY he' h
  refine ⟨m₅, L₂ ++ L₁', Z', perform_append.mpr ⟨m₄, L₂, L₁', q₁, q₂, rfl⟩, ?_, hZ⟩
  rw [binary_rest hop]
  exact Option.bind_eq_some_iff.mpr ⟨_, h₅, Option.bind_eq_some_iff.mpr ⟨_, h₄, h₆⟩⟩

theorem more_hoisted {xs ys : List C.exp} {q q' : Mem → Option (Out Val)}
    {rs rs' : Mem → Option (Out (List Val))} (hq : Hoisted Γ xs q q') (hr : Hoisted Γ ys rs rs')
    (hc : Cross xs q' ys) :
    Hoisted Γ (ys ++ xs) (fun m => evalMore (q m) rs) (fun m => evalMore (q' m) rs') := by
  intro m vs m₂ Z h
  obtain ⟨⟨v, m₁, X⟩, h₁, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨ws, _, Y⟩, h₂, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨h, ha⟩ := of_guard id h
  cases h
  obtain ⟨m₀, L₁, X', p₁, h₃, hX⟩ := hq m _ _ _ h₁
  obtain ⟨m₃, L₂, Y', p₂, h₄, hY⟩ := hr m₁ _ _ _ h₂
  have ha' : apart (settle L₁ ++ X') L₂ := apart_settled
    (apart_less hX.cover (fun a h => hY.cover a (List.mem_append_left _ h)) ha)
  obtain ⟨m₄, m₅, L₁', X'', q₁, q₂, h₅, hlog, he⟩ := hc.run p₁ h₃ p₂ ha'
  have hX' : Less X (settle L₁' ++ X'') := hlog ▸ hX
  have he' : events L₂ = [] ∨ events L₁' ++ events X'' = [] := he.imp id fun h => by
    have := congrArg events hlog
    simp only [events_append, events_settle] at this
    rw [this]; exact h
  refine ⟨m₅, L₂ ++ L₁', X'' ++ Y', perform_append.mpr ⟨m₄, L₂, L₁', q₁, q₂, rfl⟩, ?_,
    less_pair hX' hY he'⟩
  have hg : apart X'' Y' := apart_less hX'.drop hY.drop ha
  simp only [evalMore, h₅, Option.bind_eq_bind, Option.bind_some, h₄, _root_.guard, if_pos hg]; rfl

theorem call_hoisted {φ : Oracle} {t : Ctypes.type} {xs ys : List C.exp} {f f' : Mem → Option (Out Item)}
    {as as' : Mem → List Ctypes.type → Option (Out (List Val))} (hf : Hoisted Γ xs f f')
    (ha : ∀ ts r cc, Cop.classify_fun t = .fun_case_f ts r cc → Hoisted Γ ys (as · ts) (as' · ts))
    (hc : Cross [] (fun m => load K t (f' m)) ys) :
    Hoisted Γ (xs ++ ys) (fun m => evalCall K φ t (f m) as) (fun m => evalCall K φ t (f' m) as') := by
  intro m i m₂ Z h
  obtain ⟨⟨v, m₁, X⟩, h₁, h⟩ := Option.bind_eq_some_iff.mp h
  have hf' : Hoisted Γ xs (fun m => load K t (f m)) (fun m => load K t (f' m)) :=
    hf.op (f := load K t) (fun _ _ _ h => load_ref h) rfl
  obtain ⟨m₀, L₁, X', p₁, h₃, hX⟩ := hf' m _ _ _ h₁
  cases v with
  | Vptr b o =>
    obtain ⟨h, ho⟩ := of_guard id h
    split at h
    · rename_i ts r cc hcl
      obtain ⟨⟨vs, _, Y⟩, h₂, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨h, hap⟩ := of_guard id h
      obtain ⟨⟨w, _, W⟩, h₆, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      obtain ⟨m₃, L₂, Y', p₂, h₄, hY⟩ := ha ts r cc hcl m₁ _ _ _ h₂
      have ha' : apart (settle [] ++ X') L₂ := apart_settled
        (apart_less hX.drop (fun a h => hY.cover a (List.mem_append_left _ h)) hap)
      obtain ⟨m₄, m₅, L, X'', q₁, q₂, h₅, hlog, he⟩ := hc.run (m := m₀) rfl h₃ p₂ ha'
      cases q₂
      have hlog : X'' = X' := hlog
      subst hlog
      refine ⟨m₄, L₁ ++ L₂, settle (X'' ++ Y') ++ W, perform_append.mpr ⟨m₀, L₁, L₂, p₁, q₁, rfl⟩, ?_, ?_⟩
      · have hg : apart X'' Y' := apart_less hX.drop hY.drop hap
        simp only [evalCall, h₅, Option.bind_eq_bind, Option.bind_some, _root_.guard, if_pos ho, hcl, h₄,
          if_pos hg, h₆]
        rfl
      · have h₇ : Less (X ++ Y) (settle (L₁ ++ L₂) ++ (X'' ++ Y')) := by
          have h₈ := hX.append hY
          refine ⟨fun a ha => h₈.cover a ?_, ?_⟩
          · simp only [settle_append, List.mem_append] at ha ⊢
            rcases ha with (h | h) | (h | h) <;> simp [h]
          · rw [← h₈.events]
            simp only [events_append, events_settle, List.append_assoc]
            congr 1
            rcases he with h | h
            · simp [h]
            · have : events X'' = [] := h
              simp [this]
        have := h₇.settle
        rw [settle_append (settle _), settle_settle] at this
        exact less_left this (.refl W)
    · cases h
  | _ => cases h

/-! ## Expressions -/

theorem moves_left {op : C.binary_operator} {s : Ctypes.type} {c : Mem → Option (Out Item)} (h : Moves c) :
    Moves (fun m => left K op s (c m)) := by
  unfold left
  split
  · exact h
  · exact MovesAfter.bind (X := []) (k := fun o => some (Item.value o.1, o.2)) (load_moves h) fun a Y =>
      show MovesAfter ([] ++ Y) (fun m => some (Item.value a, m, Y)) by logs_moves

theorem Quiet.map {γ : Type} {c : Mem → Option (Out α)} (h : Quiet c) (f : α → Mem → Option (Out γ))
    (g : α → Option γ) (hf : ∀ a m, f a m = (g a).map fun b => (b, m, [])) :
    Quiet fun m => (c m).bind fun o => f o.1 o.2.1 := by
  obtain ⟨r, hr⟩ := h
  refine ⟨r.bind g, fun m => ?_⟩
  dsimp only
  rw [hr m]
  cases r with
  | none => rfl
  | some a => exact hf a m

theorem quiet_left {op : C.binary_operator} {s : Ctypes.type} {a : C.exp} (hs : Γ.type a = some s)
    (h : (if stores op then fixed a else quiet Γ.names a) = true) :
    Quiet (fun m => left Γ.names.toComposites op s (eval Γ m a)) := by
  unfold left
  split at h
  · rename_i h'; simp only [h', if_true]; exact fixed_quiet h
  · rename_i h'
    simp only [h', Bool.false_eq_true, if_false]
    obtain ⟨r, hr⟩ := quiet_quiet h hs
    refine ⟨r.map .value, fun m => ?_⟩
    have := hr m
    dsimp only at this ⊢
    rw [this]; cases r <;> rfl

theorem number_cast {v : Val} (hv : ∀ b o, v ≠ .Vptr b o) (s t : Ctypes.type) (m m' : Mem) :
    Cop.sem_cast v s t m = Cop.sem_cast v s t m' := by
  cases v with
  | Vptr b o => exact absurd rfl (hv b o)
  | _ => simp only [Cop.sem_cast]

theorem number_converted {a : C.exp} (h : number a) (s t : Ctypes.type) :
    Quiet (fun m => converted Γ.names.toComposites s t (eval Γ m a)) := by
  have key : ∀ v : Option Val, (∀ x ∈ v, ∀ b o, x ≠ .Vptr b o) →
      (∀ m, eval Γ m a = v.map fun v => (.value v, m, [])) →
      Quiet (fun m => converted Γ.names.toComposites s t (eval Γ m a)) := by
    intro v hv he
    refine ⟨v.bind fun x => (if isBool t then look s x else some []).bind fun _ => Cop.sem_cast x s t Mem.empty, fun m => ?_⟩
    dsimp only
    rw [he]
    cases v with
    | none => exact converted_none ..
    | some x =>
      have key : operand Γ.names.toComposites s t (some (.value x, m, [])) =
          (if isBool t then look s x else some []).bind fun _ => some (x, m, []) := by
        unfold operand
        split
        · rw [rvalue_value]
          cases hz : look s x with
          | none => rfl
          | some Z =>
            have : Z = [] := List.eq_nil_iff_forall_not_mem.mpr fun a ha =>
              let ⟨_, h, _⟩ := look_reads hz a ha
              hv x rfl _ _ h
            subst this; rfl
        · exact load_value ..
      simp only [Option.map_some, converted, key, Option.bind_eq_bind, Option.bind_some]
      cases (if isBool t then look s x else some []) with
      | none => rfl
      | some Z =>
        simp only [Option.bind_some, number_cast (hv x rfl) s t m Mem.empty]
        cases Cop.sem_cast x s t Mem.empty <;> rfl
  rcases a with ⟨d, ty⟩
  cases d with
  | EConst c =>
    cases c with
    | CInt n k _ =>
      refine key (some _) ?_ fun m => by simp only [eval]; rfl
      rintro _ ⟨⟩ b o; unfold Scalars.literal; split <;> exact nofun
    | CEnum _ n =>
      refine key (some _) ?_ fun m => by simp only [eval]; rfl
      rintro _ ⟨⟩ b o; unfold Scalars.literal; split <;> exact nofun
    | CFloat f k =>
      refine key (real f k) ?_ fun m => by simp only [eval]; cases real f k <;> rfl
      intro x hx b o e
      subst e
      simp only [real, Option.mem_def] at hx
      cases k with
      | FLongDouble | FFloat16 => cases hx
      | _ =>
        obtain ⟨_, _, hx⟩ := Option.bind_eq_some_iff.mp hx
        cases hx
    | _ => simp [number] at h
  | ESizeof u =>
    refine key ((Γ.names.type u).map fun t => Vptrofs (POfs.repr (Γ.names.size t))) ?_ fun m => by
      simp only [eval]; cases Γ.names.type u <;> rfl
    intro x hx b o e
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hx
    revert e; unfold Vptrofs; split <;> exact nofun
  | EAlignof u =>
    refine key ((Γ.names.type u).map fun t => Vptrofs (POfs.repr (Ctypes.alignof Γ.names.env t))) ?_ fun m => by
      simp only [eval]; cases Γ.names.type u <;> rfl
    intro x hx b o e
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hx
    revert e; unfold Vptrofs; split <;> exact nofun
  | _ => simp [number] at h

/-- Only a conversion to `_Bool` looks at the memory. -/
theorem cast_quiet {t : Ctypes.type} (ht : isBool t = false) (v : Val) (s : Ctypes.type) (m m' : Mem) :
    Cop.sem_cast v s t m = Cop.sem_cast v s t m' := by
  cases v with
  | Vptr b o =>
    have : Cop.classify_cast s t ≠ .cast_case_i2bool ∧ Cop.classify_cast s t ≠ .cast_case_l2bool := by
      unfold Cop.classify_cast
      split <;> (repeat' split) <;> simp_all [isBool]
    simp only [Cop.sem_cast]
    split <;> simp_all
  | _ => simp only [Cop.sem_cast]

theorem quiet_converted {a : C.exp} (h : quiet Γ.names a) {s t : Ctypes.type} (hs : Γ.type a = some s)
    (ht : isBool t = false) : Quiet (fun m => converted Γ.names.toComposites s t (eval Γ m a)) := by
  obtain ⟨r, hr⟩ := quiet_quiet h hs
  refine ⟨r.bind fun v => Cop.sem_cast v s t Mem.empty, fun m => ?_⟩
  have hr := hr m
  dsimp only at hr ⊢
  simp only [converted, operand, ht, Bool.false_eq_true, if_false, hr]
  cases r with
  | none => rfl
  | some v =>
    simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, cast_quiet ht v s m Mem.empty]
    cases Cop.sem_cast v s t Mem.empty <;> rfl

/-- The default conversions give no `_Bool`. -/
theorem further_direct {t : Ctypes.type} {as : List C.exp} {us : List Ctypes.type} (h : Γ.further t as = some us) :
    us.all (!isBool ·) := by
  have key : ∀ (es : List C.exp) us, es.mapM (fun e => (Γ.type e).map Ctypes.default_argument_conversion) = some us →
      us.all (!isBool ·) := by
    intro es
    induction es with
    | nil => intro us h; cases h; rfl
    | cons e es ih =>
      intro us h
      rw [List.mapM_cons] at h
      obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨us, hus, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      obtain ⟨x, _, rfl⟩ := Option.map_eq_some_iff.mp hu
      rw [List.all_cons, ih us hus, Bool.and_true]
      cases x with
      | Tint sz _ _ => cases sz <;> rfl
      | _ => rfl
  unfold Ctx.further at h
  split at h
  · split at h
    · exact key _ _ h
    · cases h; rfl
  · cases h; rfl

/-- A part that does not depend on the memory. -/
theorem Hoisted.step {γ : Type} {x : Option γ} {xs : List C.exp} {c c' : γ → Mem → Option (Out α)}
    (h : ∀ a, x = some a → Hoisted Γ xs (c a) (c' a)) :
    Hoisted Γ xs (fun m => x.bind fun a => c a m) (fun m => x.bind fun a => c' a m) := by
  intro m a m₂ X e
  obtain ⟨y, rfl, e⟩ := Option.bind_eq_some_iff.mp e
  exact h y rfl m a m₂ X e

mutual
theorem out_spec : ∀ e : C.exp, Γ.type (out Γ.names e).2 = Γ.type e ∧
    Hoisted Γ (out Γ.names e).1 (eval Γ · e) (eval Γ · (out Γ.names e).2)
  | .mk (.EConst _) _ | .mk (.ESizeof _) _ | .mk (.EAlignof _) _ | .mk (.EVar _) _
  | .mk (.ECompound _ _) _ => by simp only [out]; exact ⟨by trivial, .none _⟩
  | .mk (.EUnop op e) t => by
      obtain ⟨ht, h⟩ := out_spec e
      simp only [out]
      split
      · rename_i xs id hl
        refine ⟨rfl, ?_⟩
        simp only [eval]
        intro m i m₂ X hi
        obtain ⟨te, hte, hi⟩ := Option.bind_eq_some_iff.mp hi
        simp only [evalUnary] at hi
        obtain ⟨⟨v, m₁, Y⟩, h₁, hi⟩ := Option.bind_eq_some_iff.mp hi
        obtain ⟨m₀, L, X', p, h₃, hX⟩ := outLiteral_spec e xs id hl te m _ _ _ h₁
        obtain ⟨b, hb, h₃⟩ := Option.map_eq_some_iff.mp h₃
        simp only [Prod.mk.injEq] at h₃
        obtain ⟨rfl, rfl, rfl⟩ := h₃
        cases hi
        exact ⟨m₀, L, [], p, by rw [hb]; rfl, hX⟩
      · refine ⟨rfl, ?_⟩
        simp only [eval, ht]
        exact .step fun t _ => h.op (f := evalUnary _ _ t) (fun _ _ _ h => evalUnary_ref h) (by
          unfold evalUnary; split <;> first | rfl | (split <;> rfl))
  | .mk (.ECast u e) t => by
      obtain ⟨ht, h⟩ := out_spec e
      simp only [out]
      refine ⟨rfl, ?_⟩
      simp only [eval, ht]
      exact .step fun s _ => .step fun t _ => h.op
        (f := fun r => (converted Γ.names.toComposites s t r).bind fun o => some (Item.value o.1, o.2.1, o.2.2))
        (fun _ _ _ h => (converted_ref h).bind fun _ _ _ _ hX => .done hX) (by rw [converted_none]; rfl)
  | .mk (.EConditional c a b) t => by
      obtain ⟨hc, h⟩ := out_spec c
      obtain ⟨ha, h₁⟩ := out_spec a
      obtain ⟨hb, h₂⟩ := out_spec b
      simp only [out]
      refine ⟨rfl, ?_⟩
      simp only [eval, hc, settled_type]
      refine .step fun q _ => .step fun s hs => .step fun t ht => .step fun u _ =>
        h.op (f := fun r => evalConditional _ q s t u r _ _)
          (f' := fun r => evalConditional _ q s t u r _ _)
          (fun _ _ _ h => evalConditional_ref h (settled_ref hs ha h₁) (settled_ref ht hb h₂)) rfl
  | .mk (.EBinop op a b u) t => by
      obtain ⟨ha, h₁⟩ := out_spec a
      obtain ⟨hb, h₂⟩ := out_spec b
      have hseq : ∀ op, Hoisted Γ (out Γ.names a).1 (eval Γ · (.mk (.EBinop op a b u) t))
          (eval Γ · (.mk (.EBinop op (out Γ.names a).2 (settled Γ.names b (out Γ.names b)) u) t)) := by
        intro op
        simp only [eval, ha, settled_type]
        exact .step fun s _ => .step fun t' ht => h₁.op (f := fun r => evalBinary _ op s t' _ r _)
          (f' := fun r => evalBinary _ op s t' _ r _)
          (fun _ _ _ h => evalBinary_ref h (settled_ref ht hb h₂)) (by
            unfold evalBinary; split <;> first | rfl | (split <;> rfl))
      simp only [out]
      split
      · split
        · rename_i hty
          refine ⟨beq_iff_eq.mp hty, ?_⟩
          intro m i m₂ X hi
          obtain ⟨m₀, L, X', p, h₃, hX⟩ := hseq _ m i m₂ X hi
          simp only [eval] at h₃
          obtain ⟨ta, hta, h₃⟩ := Option.bind_eq_some_iff.mp h₃
          obtain ⟨tb, htb, h₃⟩ := Option.bind_eq_some_iff.mp h₃
          obtain ⟨_, Z, h₄, hZ⟩ := commas_eval _ _ hta htb h₃
          exact ⟨m₀, L, Z, p, h₄, hX.trans ((Less.refl _).append hZ)⟩
        · exact ⟨rfl, .none _⟩
      · exact ⟨rfl, hseq _⟩
      · exact ⟨rfl, hseq _⟩
      · rename_i n₁ n₂ n₃
        have hop : op ≠ .Ocomma ∧ op ≠ .Ologand ∧ op ≠ .Ologor := ⟨n₁, n₂, n₃⟩
        by_cases hc : cross (if stores op then fixed (out Γ.names a).2 else quiet Γ.names (out Γ.names a).2)
          (out Γ.names a).1 (out Γ.names a).2 (out Γ.names b).1
        · rw [if_pos hc]
          refine ⟨rfl, ?_⟩
          simp only [eval, ha, hb]
          refine .step fun s hs => .step fun t' _ => binary_hoisted hop h₁
            (h₂.op (f := load _ t') (fun _ _ _ h => load_ref h) rfl)
            (cross_run hc (fun h => moves_left (eval_moves _ h)) fun h => quiet_left (ha.trans hs) h)
        · rw [if_neg hc]; exact ⟨rfl, .none _⟩
  | .mk (.ECall f as) t => by
      obtain ⟨hf, h₁⟩ := out_spec f
      obtain ⟨ha, h₂⟩ := outList_spec (direct Γ.names f.etyp) as
      simp only [out]
      split
      · rename_i hc
        refine ⟨rfl, ?_⟩
        simp only [eval, hf, further_map, ha]
        refine .step fun tf ht => .step fun us hu => call_hoisted h₁ (fun ts _ _ hts => h₂ _ fun hd => by
            simp only [direct, show Γ.names.type f.etyp = some tf from ht, Option.map_some, hts] at hd
            rw [List.all_append, hd, further_direct ((further_map Γ tf as).trans hu)]; rfl)
          (cross_run hc (fun h => load_moves (eval_moves _ h)) fun h => quiet_quiet h (hf.trans ht))
      · exact ⟨rfl, .none _⟩

theorem outList_spec (plain : Bool) : ∀ as : List C.exp, (outList Γ.names plain as).2.map (fun e => Γ.names.type e.etyp) =
      as.map (fun e => Γ.names.type e.etyp) ∧
    ∀ ts, (plain = true → ts.all (!isBool ·) = true) →
      Hoisted Γ (outList Γ.names plain as).1 (evalArgs Γ · as ts) (evalArgs Γ · (outList Γ.names plain as).2 ts)
  | [] => by simp only [outList]; exact ⟨by trivial, fun _ _ => .none _⟩
  | a :: as => by
      obtain ⟨ha, h₁⟩ := out_spec a
      obtain ⟨hs, h₂⟩ := outList_spec plain as
      simp only [outList]
      split
      · rename_i hc
        refine ⟨by simp only [List.map_cons, hs]; congr 1, fun ts hp => ?_⟩
        cases ts with
        | nil => simp only [evalArgs]; exact fun _ _ _ _ h => nomatch h
        | cons t ts =>
          simp only [evalArgs, ha]
          refine .step fun s hs => more_hoisted
            (h₁.op (f := converted _ s t) (fun _ _ _ h => converted_ref h) (converted_none ..))
            (h₂ ts fun h => by have := hp h; rw [List.all_cons, Bool.and_eq_true] at this; exact this.2)
            (cross_run hc (fun h => converted_moves (eval_moves _ h)) fun h => by
              simp only [steady, Bool.or_eq_true, Bool.and_eq_true] at h
              rcases h with h | ⟨h', h⟩
              · exact number_converted h s t
              · have := hp h'
                rw [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at this
                exact quiet_converted h (ha.trans hs) this.1)
      · exact ⟨rfl, fun _ _ => .none _⟩

theorem outLiteral_spec : ∀ (e : C.exp) (xs : List C.exp) (id : C.ident),
    outLiteral Γ.names e = some (xs, id) → ∀ t, Hoisted Γ xs (fun m => load Γ.names.toComposites t (eval Γ m e))
      (fun m => (Γ.find id.stamp).map fun b => (.Vptr b POfs.zero, m, []))
  | .mk (.EConst _) _ | .mk (.ESizeof _) _ | .mk (.EAlignof _) _ | .mk (.EVar _) _
  | .mk (.ECompound _ _) _ | .mk (.ECast _ _) _ | .mk (.EConditional _ _ _) _ | .mk (.ECall _ _) _ => by
      intro xs id h; simp [outLiteral] at h
  | .mk (.EUnop op e) t' => by
      intro xs id h t
      simp only [outLiteral] at h
      split at h
      · cases h
        intro m v m₂ X hv
        simp only [eval, evalUnary] at hv
        obtain ⟨i, Y, _, h₁, k₂, rfl⟩ := load_iff.mp hv
        obtain ⟨s, _, h₁⟩ := Option.bind_eq_some_iff.mp h₁
        obtain ⟨⟨j, m₃, Z⟩, h₂, h₁⟩ := Option.bind_eq_some_iff.mp h₁
        obtain ⟨b, hb, h₂⟩ := Option.bind_eq_some_iff.mp h₂
        cases h₂; cases h₁; cases k₂
        exact ⟨m, [], [], rfl, by rw [hb]; rfl, .refl _⟩
      · contradiction
  | .mk (.EBinop op a r u) t' => by
      intro xs id h t
      simp only [outLiteral] at h
      split at h
      · rename_i hop
        simp only [Bool.and_eq_true, beq_iff_eq] at hop
        obtain ⟨rfl, -⟩ := hop
        obtain ⟨⟨ys, id'⟩, hr, h⟩ := Option.map_eq_some_iff.mp h
        cases h
        intro m v m₂ X hv
        obtain ⟨i, Y, _, h₁, k₂, rfl⟩ := load_iff.mp hv
        simp only [eval] at h₁
        obtain ⟨ta, hta, h₁⟩ := Option.bind_eq_some_iff.mp h₁
        obtain ⟨tr, htr, h₁⟩ := Option.bind_eq_some_iff.mp h₁
        obtain ⟨x, m₃, A, w, B, h₂, h₃, rfl, rfl⟩ := comma_iff.mp h₁
        cases k₂
        obtain ⟨m₀, L, X', p, h₄, hX⟩ := outLiteral_spec r ys id' hr tr m₃ _ _ _ h₃
        obtain ⟨A', h₅, hA⟩ := edge_spec a m x m₃ A (by rw [value_iff hta]; exact h₂)
        refine ⟨m₀, A' ++ L, X', perform_cons.mpr ⟨x, m₃, A', L, h₅, p, rfl⟩, h₄, ?_⟩
        rw [List.append_nil, settle_append, List.append_assoc]
        exact hA.settle.append hX
      · contradiction

theorem edge_spec : ∀ (e : C.exp) (m : Mem), Ref (value Γ m e) (value Γ m (edge Γ.names e))
  | .mk (.EConst _) _, _ | .mk (.ESizeof _) _, _ | .mk (.EAlignof _) _, _ | .mk (.EVar _) _, _
  | .mk (.ECompound _ _) _, _ | .mk (.ECast _ _) _, _ | .mk (.EConditional _ _ _) _, _ | .mk (.ECall _ _) _, _
  | .mk (.EUnop _ _) _, _ => by simp only [edge]; exact .refl _
  | .mk (.EBinop op a b u) t, m => by
      obtain ⟨hb, h₂⟩ := out_spec b
      simp only [edge]
      split
      · simp only [value, eval, settled_type]
        refine RefAt.step fun t' => load_ref ?_
        refine RefAt.step fun s => RefAt.step' fun t ht => ?_
        exact evalBinary_ref (.refl _) (settled_ref ht hb h₂)
      · exact .refl _
end

/-! ## Full expressions -/

theorem full_type (e : C.exp) : Γ.type (full Γ.names e) = Γ.type e := settled_type ..

theorem full_next {e : C.exp} {t : Ctypes.type} (ht : Γ.type e = some t) :
    RefNext Γ.names.toComposites t (eval Γ · e) (eval Γ · (full Γ.names e)) :=
  settled_ref ht (out_spec e).1 (out_spec e).2

/-- Where `e` has a value, `full e` has the same one. -/
theorem full_ref (e : C.exp) (m : Mem) : Ref (value Γ m e) (value Γ m (full Γ.names e)) := by
  simp only [value, full_type]
  exact RefAt.step' fun t ht => full_next ht m

theorem full_valueAt (e : C.exp) (t : Ctypes.type) (m : Mem) :
    Ref (valueAt Γ t m e) (valueAt Γ t m (full Γ.names e)) := by
  simp only [valueAt, full_type]
  exact RefAt.step' fun s hs => converted_next (full_next hs m)

theorem full_test (e : C.exp) (m : Mem) : Ref (test Γ m e) (test Γ m (full Γ.names e)) := by
  simp only [test, full_type]
  exact RefAt.step' fun t ht => (used_ref (full_next ht m)).bind fun _ _ _ _ hX => RefAt.step fun _ => .done hX

end LCC.Cparser.CSemantics.Objects.Temp
