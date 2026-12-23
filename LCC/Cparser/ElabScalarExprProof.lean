/-
  Typed expressions have the same value and the same effects on both
  sides. The stores of the two semantics are related by one fixed
  injection from the objects of a function to the stamps of its variables,
  so scopes, lifetimes and jumps need no invariant of their own.
-/
import LCC.Cparser.ElabScalarCheck

namespace LCC.Cparser.ElabProof.Scalars

open CSemantics.Scalars (kindType ctype)

/-! ## Related results -/

/-- Both computations fail, or both succeed with related results. -/
inductive Both {α β : Type _} (R : α → β → Prop) : Option α → Option β → Prop where
  | none : Both R none none
  | some {a b} : R a b → Both R (some a) (some b)

theorem Both.bind {α β γ δ : Type _} {R : α → β → Prop} {S : γ → δ → Prop}
    {a : Option α} {b : Option β} {g : α → Option γ} {h : β → Option δ}
    (r : Both R a b) (s : ∀ x y, R x y → Both S (g x) (h y)) : Both S (a >>= g) (b >>= h) := by
  cases r with
  | none => exact .none
  | some r => exact s _ _ r

theorem Both.map {α β γ δ : Type _} {R : α → β → Prop} {S : γ → δ → Prop}
    {a : Option α} {b : Option β} {g : α → γ} {h : β → δ}
    (r : Both R a b) (s : ∀ x y, R x y → S (g x) (h y)) : Both S (g <$> a) (h <$> b) := by
  cases r with
  | none => exact .none
  | some r => exact .some (s _ _ r)

theorem Both.of_eq {α : Type _} {R : α → α → Prop} (refl : ∀ x, R x x) {a b : Option α}
    (h : a = b) : Both R a b := by
  subst h
  cases a with
  | none => exact .none
  | some x => exact .some (refl x)

/-! ## Stores and scopes -/

/-- `f` gives the stamp of each of the `n` objects of an activation. -/
def Injective (f : Nat → Nat) (n : Nat) : Prop := ∀ i < n, ∀ j < n, f i = f j → i = j

def Agree (f : Nat → Nat) (n : Nat) (ρ : Store) (σ : CSemantics.Scalars.Store) : Prop :=
  ∀ i < n, ρ i = σ (f i)

theorem Agree.set {f n ρ σ i} (h : Agree f n ρ σ) (inj : Injective f n) (hi : i < n) (v : Val) :
    Agree f n (ρ.set i v) (σ.set (f i) v) := by
  intro j hj
  simp only [Store.set, CSemantics.Scalars.Store.set]
  by_cases eq : j = i
  · subst eq; simp
  · rw [if_neg eq, if_neg fun same => eq (inj j hj i hi same), h j hj]

theorem Agree.clear {f n ρ σ} (h : Agree f n ρ σ) (inj : Injective f n) (is : List Nat)
    (within : ∀ i ∈ is, i < n) : Agree f n (ρ.clear is) (σ.clear (is.map f)) := by
  intro j hj
  simp only [Store.clear, CSemantics.Scalars.Store.clear]
  by_cases mem : j ∈ is
  · rw [if_pos mem, if_pos (List.mem_map_of_mem mem)]
  · rw [if_neg mem, if_neg, h j hj]
    intro other
    obtain ⟨i, hi, same⟩ := List.mem_map.mp other
    exact mem (inj i (within i hi) j hj same ▸ hi)

/-- The entries in scope have distinct objects with their own stamps. -/
structure Good (f : Nat → Nat) (n : Nat) (Θ : Ctx) : Prop where
  bound : ∀ e ∈ Θ.entries, e.loc < n
  stamp : ∀ e ∈ Θ.entries, f e.loc = e.id.stamp
  below : ∀ e ∈ Θ.entries, e.loc < Θ.next
  distinct : ∀ e ∈ Θ.entries, ∀ e' ∈ Θ.entries, e.loc = e'.loc → e = e'

theorem Good.past {f n Θ} (h : Good f n Θ) (m : Nat) : Good f n (Θ.past m) :=
  ⟨h.bound, h.stamp, fun e he => Nat.lt_of_lt_of_le (h.below e he) (Nat.le_add_right ..),
    h.distinct⟩

theorem Good.declare {f n Θ} (h : Good f n Θ) (k : Kind) (i : C.ident) (room : Θ.next < n)
    (at_ : f Θ.next = i.stamp) : Good f n (Θ.declare k i) := by
  constructor
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact room
    · exact h.bound e he
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact at_
    · exact h.stamp e he
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (h.below e he)
  · intro e he e' he' same
    rcases List.mem_cons.mp he with rfl | he <;> rcases List.mem_cons.mp he' with rfl | he'
    · rfl
    · exact absurd same.symm (Nat.ne_of_lt (h.below e' he'))
    · exact absurd same (Nat.ne_of_lt (h.below e he))
    · exact h.distinct e he e' he' same

theorem find_mem {Θ : Ctx} {x e} (h : Θ.find x = some e) : e ∈ Θ.entries ∧ e.name = x :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem env_find (Θ : Ctx) (x : String) :
    Θ.env.find x = (Θ.find x).map fun e => ⟨e.kind, e.loc⟩ := by
  obtain ⟨es, n⟩ := Θ
  simp only [Env.find, Ctx.env, Ctx.find]
  induction es with
  | nil => rfl
  | cons e es ih =>
      rw [List.map_cons, List.lookup_cons, List.find?_cons, ih, Bool.beq_comm]
      cases e.name == x <;> rfl

theorem sigs_lookup (Δ : Globals) (x : String) :
    Δ.sigs.lookup x = (Δ.find x).map Callable.sig := by
  simp only [Globals.sigs, Globals.find]
  induction Δ with
  | nil => rfl
  | cons g Δ ih =>
      rw [List.map_cons, List.lookup_cons, List.find?_cons, ih, Bool.beq_comm]
      cases g.name == x <;> rfl

/-! ## Operators at related types -/

theorem machineType_eq (k : Kind) : machineType k = kindType k := by cases k <;> rfl

theorem number_eq (k : Kind) (n : Int) : number k n = CSemantics.Scalars.literal k n := by
  cases k <;> rfl

theorem convert_eq (j k : Kind) (v : Val) :
    Value.convert ⟨j, v⟩ k = (CSemantics.Scalars.convert v (ty j) (ty k)).map (⟨k, ·⟩) := by
  simp only [Value.convert, CSemantics.Scalars.convert, ctype, machineType_eq]
  change (Cop.sem_cast .. >>= fun v => some (⟨k, v⟩ : Value)) = _
  simp only [bind, Option.bind_some]
  cases Cop.sem_cast v (kindType j) (kindType k) Mem.empty <;> rfl

theorem truth_eq (k : Kind) (v : Val) :
    Value.truth ⟨k, v⟩ = CSemantics.Scalars.truth v (ty k) := by
  simp only [Value.truth, CSemantics.Scalars.truth, ctype, machineType_eq]
  rfl

theorem unary_eq (op : Cop.unary_operation) (k : Kind) (v : Val) :
    Value.unary op ⟨k, v⟩ = (CSemantics.Scalars.unop op v (ty k)).map
      (⟨if op = .Onotbool then .IInt else promote k, ·⟩) := by
  simp only [Value.unary, CSemantics.Scalars.unop, ctype, machineType_eq]
  simp only [bind, Option.bind_some]
  cases Cop.sem_unary_operation op v (kindType k) Mem.empty <;> rfl

theorem binary_eq (op : Cop.binary_operation) (j k : Kind) (v w : Val) :
    Value.binary op ⟨j, v⟩ ⟨k, w⟩ = (CSemantics.Scalars.binop op v (ty j) w (ty k)).map
      (⟨binaryKind op j k, ·⟩) := by
  simp only [Value.binary, CSemantics.Scalars.binop, ctype, machineType_eq]
  simp only [bind, Option.bind_some]
  cases Cop.sem_binary_operation (PTree.empty _) op v (kindType j) w (kindType k) Mem.empty <;> rfl

theorem step_eq (d : Cop.incr_or_decr) (k : Kind) (v : Val) :
    Value.step d ⟨k, v⟩ = (CSemantics.Scalars.stepped d v (ty k)).map (⟨k, ·⟩) := by
  have kind : kindType (usual k .IInt) = Cop.incrdecr_type (kindType k) := by cases k <;> rfl
  cases d <;> simp only [Value.step, binary_eq, convert_eq, bind, Option.bind_map, binaryKind,
    isComparison, isShift, Bool.false_eq_true, ↓reduceIte, CSemantics.Scalars.stepped,
    CSemantics.Scalars.binop, CSemantics.Scalars.convert, ctype, Option.bind_some, kind,
    Cop.sem_incrdecr, Cop.sem_binary_operation, Function.comp_def, Option.map_bind] <;> rfl

/-! ## Types and footprints -/

/-- The operators of Cabs, read through those of the typed tree. -/
def unaryView : Unary → CSemantics.Scalars.Unary
  | .value op => .value op
  | .plus => .same
  | .step d b => .step d b
  | .none => .none

def binaryView : Binary → CSemantics.Scalars.Binary
  | .value op => .value op
  | .comma => .comma
  | .both => .both
  | .either => .either
  | .assign => .assign
  | .update op => .update op

theorem unaryTo_view {op op'} (h : unaryTo op = some op') :
    CSemantics.Scalars.unary op' = unaryView (unary op) := by
  cases op <;> simp [unaryTo] at h <;> subst h <;> rfl

theorem binaryTo_view (op : binary_operator) :
    CSemantics.Scalars.binary (binaryTo op) = binaryView (binary op) := by cases op <;> rfl

variable {Δ : Globals} {Θ : Ctx}

theorem TypedExpr.etyp {e t k} (h : TypedExpr Δ Θ e t k) : t.etyp = ty k := by
  cases h <;> rfl

theorem TypedExpr.kindOf {e t k} (h : TypedExpr Δ Θ e t k) :
    kindOf Δ.sigs Θ.env e = some k := by
  induction h using TypedExpr.rec (motive_2 := fun _ _ _ _ => True) with
  | const h => simp [Scalars.kindOf, h]
  | char => simp [Scalars.kindOf]
  | var h => simp [Scalars.kindOf, env_find, h]
  | @unary op _ a _ _ _ _ hk _ ih =>
      simp only [unaryKind] at hk
      rw [Scalars.kindOf]
      split at hk <;> rename_i eq <;> simp only [eq]
      · exact hk
      · simpa [ih] using hk
      · simpa [ih] using hk
      · split at hk <;> simp_all
      · contradiction
  | @binary op _ _ _ _ _ _ _ _ hk _ _ ha hb =>
      simp only [binaryKinds] at hk
      rw [Scalars.kindOf]
      split at hk <;> rename_i eq <;> simp only [eq]
      · cases hk; simp [ha, hb]
      · cases hk; exact hb
      · cases hk; rfl
      · cases hk; rfl
      · split at hk <;> cases hk; exact ha
      · split at hk <;> cases hk; exact ha
  | cond _ _ _ _ ha hb => simp [Scalars.kindOf, ha, hb]
  | cast h => simpa [Scalars.kindOf] using h
  | call _ h => simp [Scalars.kindOf, sigs_lookup, h]
  | nil => trivial
  | cons => trivial

/-- The stamp of a name in scope. -/
def Ctx.stamp (Θ : Ctx) (x : String) : Nat := ((Θ.find x).map (·.id.stamp)).getD 0

/-- Every listed name is in scope. -/
def Ctx.has (Θ : Ctx) (xs : List String) : Prop := ∀ x ∈ xs, (Θ.find x).isSome

theorem Ctx.has_append {xs ys} : Θ.has (xs ++ ys) ↔ Θ.has xs ∧ Θ.has ys := by
  simp only [Ctx.has, List.mem_append]
  exact ⟨fun h => ⟨fun x hx => h x (.inl hx), fun x hx => h x (.inr hx)⟩,
    fun h x hx => hx.elim (h.1 x) (h.2 x)⟩

theorem Ctx.has_nil : Θ.has [] := fun _ h => nomatch h

mutual
  theorem TypedExpr.vars {e t k} (h : TypedExpr Δ Θ e t k) :
      Θ.has (vars e) ∧ CSemantics.Scalars.vars t = (vars e).map Θ.stamp := by
    cases h with
    | const => simp [Scalars.vars, CSemantics.Scalars.vars, Ctx.has_nil]
    | char => simp [Scalars.vars, CSemantics.Scalars.vars, Ctx.has_nil]
    | @var x e h =>
        rw [Scalars.vars, CSemantics.Scalars.vars]
        refine ⟨fun y hy => ?_, by simp [Ctx.stamp, h]⟩
        rw [List.mem_singleton.mp hy, h]; rfl
    | unary _ _ ha => rw [Scalars.vars, CSemantics.Scalars.vars]; exact ha.vars
    | binary _ ha hb =>
        rw [Scalars.vars, CSemantics.Scalars.vars, List.map_append, ha.vars.2, hb.vars.2]
        exact ⟨Ctx.has_append.mpr ⟨ha.vars.1, hb.vars.1⟩, rfl⟩
    | cond hc ha hb =>
        rw [Scalars.vars, CSemantics.Scalars.vars, List.map_append, List.map_append,
          hc.vars.2, ha.vars.2, hb.vars.2]
        exact ⟨Ctx.has_append.mpr ⟨Ctx.has_append.mpr ⟨hc.vars.1, ha.vars.1⟩, hb.vars.1⟩, rfl⟩
    | cast _ ha => rw [Scalars.vars, CSemantics.Scalars.vars]; exact ha.vars
    | call _ _ _ _ hs => rw [Scalars.vars, CSemantics.Scalars.vars]; exact hs.vars

  theorem TypedArgs.vars {es ts n} (h : TypedArgs Δ Θ es ts n) :
      Θ.has (varsList es) ∧ CSemantics.Scalars.varsList ts = (varsList es).map Θ.stamp := by
    cases h with
    | nil => rw [varsList, CSemantics.Scalars.varsList]; exact ⟨Ctx.has_nil, rfl⟩
    | cons h hs =>
        rw [varsList, CSemantics.Scalars.varsList, List.map_append, h.vars.2, hs.vars.2]
        exact ⟨Ctx.has_append.mpr ⟨h.vars.1, hs.vars.1⟩, rfl⟩
end

/-- A typed lvalue is a variable in scope. -/
theorem TypedExpr.place {a t k x} (h : TypedExpr Δ Θ a t k) (hx : place a = some x) :
    ∃ e, Θ.find x = some e ∧ e.kind = k ∧ CSemantics.Scalars.place t = some e.id.stamp ∧
      a = .VARIABLE x := by
  cases h <;> simp only [Scalars.place, reduceCtorEq, Option.some.injEq] at hx
  subst hx
  rename_i found
  exact ⟨_, found, rfl, rfl, rfl⟩

theorem TypedExpr.no_place {a t k} (h : TypedExpr Δ Θ a t k) (hx : Scalars.place a = none) :
    CSemantics.Scalars.place t = none := by
  cases h <;> first | rfl | simp [Scalars.place] at hx

theorem TypedExpr.place_list {a t k} (h : TypedExpr Δ Θ a t k) :
    Θ.has (Scalars.place a).toList ∧
      (CSemantics.Scalars.place t).toList = (Scalars.place a).toList.map Θ.stamp := by
  cases hx : Scalars.place a with
  | none => rw [h.no_place hx]; exact ⟨Ctx.has_nil, rfl⟩
  | some x =>
      obtain ⟨e, found, _, eq, _⟩ := h.place hx
      rw [eq]
      refine ⟨fun y hy => ?_, by simp [Ctx.stamp, found]⟩
      rw [List.mem_singleton.mp hy, found]; rfl

mutual
  theorem TypedExpr.writes {e t k} (h : TypedExpr Δ Θ e t k) :
      Θ.has (writes e) ∧ CSemantics.Scalars.writes t = (writes e).map Θ.stamp := by
    cases h with
    | const => simp [Scalars.writes, CSemantics.Scalars.writes, Ctx.has_nil]
    | char => simp [Scalars.writes, CSemantics.Scalars.writes, Ctx.has_nil]
    | var => simp [Scalars.writes, CSemantics.Scalars.writes, Ctx.has_nil]
    | @unary op _ _ _ _ _ to _ ha =>
        rw [Scalars.writes, CSemantics.Scalars.writes, unaryTo_view to]
        cases unary op <;> simp only [unaryView]
        case step =>
          rw [List.map_append, ha.writes.2, ha.place_list.2]
          exact ⟨Ctx.has_append.mpr ⟨ha.place_list.1, ha.writes.1⟩, rfl⟩
        all_goals exact ha.writes
    | @binary op _ _ _ _ _ _ _ _ _ ha hb =>
        rw [Scalars.writes, CSemantics.Scalars.writes, binaryTo_view]
        cases binary op <;> simp only [binaryView]
        case assign | update =>
          rw [List.map_append, List.map_append, ha.writes.2, hb.writes.2, ha.place_list.2]
          exact ⟨Ctx.has_append.mpr ⟨Ctx.has_append.mpr ⟨ha.place_list.1, ha.writes.1⟩,
            hb.writes.1⟩, rfl⟩
        all_goals
          rw [List.map_append, ha.writes.2, hb.writes.2]
          exact ⟨Ctx.has_append.mpr ⟨ha.writes.1, hb.writes.1⟩, rfl⟩
    | cond hc ha hb =>
        rw [Scalars.writes, CSemantics.Scalars.writes, List.map_append, List.map_append,
          hc.writes.2, ha.writes.2, hb.writes.2]
        exact ⟨Ctx.has_append.mpr ⟨Ctx.has_append.mpr ⟨hc.writes.1, ha.writes.1⟩,
          hb.writes.1⟩, rfl⟩
    | cast _ ha => rw [Scalars.writes, CSemantics.Scalars.writes]; exact ha.writes
    | call _ _ _ _ hs => rw [Scalars.writes, CSemantics.Scalars.writes]; exact hs.writes

  theorem TypedArgs.writes {es ts n} (h : TypedArgs Δ Θ es ts n) :
      Θ.has (writesList es) ∧
        CSemantics.Scalars.writesList ts = (writesList es).map Θ.stamp := by
    cases h with
    | nil => rw [writesList, CSemantics.Scalars.writesList]; exact ⟨Ctx.has_nil, rfl⟩
    | cons h hs =>
        rw [writesList, CSemantics.Scalars.writesList, List.map_append, h.writes.2, hs.writes.2]
        exact ⟨Ctx.has_append.mpr ⟨h.writes.1, hs.writes.1⟩, rfl⟩
end

/-- Distinct names in scope have distinct stamps. -/
theorem Good.stamp_inj {f n} (g : Good f n Θ) (inj : Injective f n) {x y}
    (hx : (Θ.find x).isSome) (hy : (Θ.find y).isSome) (h : Θ.stamp x = Θ.stamp y) : x = y := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hx
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hy
  simp only [Ctx.stamp, ha, hb, Option.map_some, Option.getD_some] at h
  have ma := find_mem ha
  have mb := find_mem hb
  have same := inj _ (g.bound a ma.1) _ (g.bound b mb.1)
    (by rw [g.stamp a ma.1, g.stamp b mb.1, h])
  rw [← ma.2, ← mb.2, g.distinct a ma.1 b mb.1 same]

theorem Good.contains {f n} (g : Good f n Θ) (inj : Injective f n) {xs x}
    (all : Θ.has xs) (hx : (Θ.find x).isSome) :
    (xs.map Θ.stamp).contains (Θ.stamp x) = xs.contains x := by
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]
  constructor
  · intro h
    obtain ⟨y, hy, same⟩ := List.mem_map.mp h
    exact g.stamp_inj inj (all y hy) hx same ▸ hy
  · exact List.mem_map_of_mem

private theorem all_contains {f n} (g : Good f n Θ) (inj : Injective f n) {xs ys}
    (hx : Θ.has xs) (hy : Θ.has ys) :
    (xs.map Θ.stamp).all (fun i => !(ys.map Θ.stamp).contains i) =
      xs.all (fun x => !ys.contains x) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      rw [List.map_cons, List.all_cons, List.all_cons, g.contains inj hy (hx x (by simp)),
        ih (fun y h => hx y (List.mem_cons_of_mem _ h))]

theorem TypedExpr.apart_eq {f n} (g : Good f n Θ) (inj : Injective f n) {a t k b u l}
    (ha : TypedExpr Δ Θ a t k) (hb : TypedExpr Δ Θ b u l) :
    CSemantics.Scalars.apart t u = apart a b := by
  rw [CSemantics.Scalars.apart, apart, ha.vars.2, hb.vars.2, ha.writes.2, hb.writes.2,
    all_contains g inj ha.writes.1 hb.vars.1, all_contains g inj hb.writes.1 ha.vars.1]

private theorem TypedArgs.apart_one {f n} (g : Good f n Θ) (inj : Injective f n) {a t k es ts m}
    (ha : TypedExpr Δ Θ a t k) (hs : TypedArgs Δ Θ es ts m) :
    ts.all (CSemantics.Scalars.apart t) = es.all (apart a) := by
  induction es generalizing ts m with
  | nil => cases hs; rfl
  | cons e es ih =>
      cases hs with
      | cons h hs => rw [List.all_cons, List.all_cons, ha.apart_eq g inj h, ih hs]

theorem TypedArgs.apart_eq {f n} (g : Good f n Θ) (inj : Injective f n) {es ts m}
    (hs : TypedArgs Δ Θ es ts m) : CSemantics.Scalars.apartAll ts = apartAll es := by
  induction es generalizing ts m with
  | nil => cases hs; rfl
  | cons e es ih =>
      cases hs with
      | cons h hs =>
          rw [CSemantics.Scalars.apartAll, apartAll, TypedArgs.apart_one g inj h hs, ih hs]

/-! ## Values and effects -/

/-- The callable functions give the same results by name and by stamp. -/
def Calls (Δ : Globals) (φ : Call) (ψ : CSemantics.Scalars.Oracle) : Prop :=
  ∀ x g i, Δ.find x = some g → g.id = some i → ∀ vs, φ x vs = ψ i.stamp vs

/-- The same value, of the static type, and related stores. -/
def Result (f : Nat → Nat) (n : Nat) (k : Kind) (a : Value × Store)
    (b : Val × CSemantics.Scalars.Store) : Prop := a.1 = ⟨k, b.1⟩ ∧ Agree f n a.2 b.2

variable {f : Nat → Nat} {n : Nat} {φ : Call} {ψ : CSemantics.Scalars.Oracle}

theorem Both.convert {j k : Kind} {v : Val} :
    Both (fun (a : Value) b => a = ⟨k, b⟩) (Value.convert ⟨j, v⟩ k)
      (CSemantics.Scalars.convert v (ty j) (ty k)) := by
  rw [convert_eq]
  cases CSemantics.Scalars.convert v (ty j) (ty k) with
  | none => exact .none
  | some w => exact .some rfl

theorem Both.guard {b c : Bool} (h : b = c) :
    Both (fun _ _ => True) (guard (b = true) : Option Unit) (guard (c = true)) := by
  subst h
  cases b
  · exact .none
  · exact .some trivial

theorem Good.read {Θ e x} (g : Good f n Θ) (hx : Θ.find x = some e) {ρ σ} (h : Agree f n ρ σ) :
    ρ e.loc = σ e.id.stamp := by
  have m := (find_mem hx).1
  rw [h _ (g.bound e m), g.stamp e m]

theorem Good.write {Θ e x} (g : Good f n Θ) (inj : Injective f n) (hx : Θ.find x = some e)
    {ρ σ} (h : Agree f n ρ σ) (v : Val) : Agree f n (ρ.set e.loc v) (σ.set e.id.stamp v) := by
  have m := (find_mem hx).1
  exact g.stamp e m ▸ h.set inj (g.bound e m) v

theorem Both.refl {α : Type _} (a : Option α) : Both Eq a a := .of_eq (fun _ => rfl) rfl

mutual
  theorem TypedExpr.sim {e t k} (h : TypedExpr Δ Θ e t k) (calls : Calls Δ φ ψ)
      (g : Good f n Θ) (inj : Injective f n) {ρ σ} (agree : Agree f n ρ σ) :
      Both (Result f n k) (evalExpr Δ.sigs φ Θ.env ρ e) (CSemantics.Scalars.evalExp ψ σ t) := by
    cases h with
    | const lit eq =>
        rw [evalExpr, CSemantics.Scalars.evalExp, lit, eq]
        exact .some ⟨rfl, agree⟩
    | char lit eq =>
        rw [evalExpr, CSemantics.Scalars.evalExp, lit, eq]
        exact .some ⟨rfl, agree⟩
    | var hx =>
        rw [evalExpr, CSemantics.Scalars.evalExp, env_find, hx]
        simp only [Option.map_some, bind, Option.bind_some, g.read hx agree]
        exact (Both.refl _).bind fun v w eq => .some ⟨by rw [eq], agree⟩
    | @unary op op' a a' j _ to kind ha =>
        rw [evalExpr, CSemantics.Scalars.evalExp, unaryTo_view to]
        simp only [unaryKind] at kind
        cases hop : unary op with
        | none => simp [hop] at kind
        | plus =>
            simp only [hop, Option.some.injEq] at kind
            subst kind
            simp only [unaryView]
            rw [show CSemantics.Scalars.evalExp ψ σ a' = CSemantics.Scalars.evalExp ψ σ a' >>= some
              by cases CSemantics.Scalars.evalExp ψ σ a' <;> rfl]
            exact (ha.sim calls g inj agree).bind fun ⟨a, ρ'⟩ ⟨v, σ'⟩ ⟨eq, agree'⟩ => .some ⟨by rw [eq], agree'⟩
        | value u =>
            have result : (if u = .Onotbool then .IInt else promote j) = k := by
              rw [hop] at kind
              split at kind <;> simp_all
            simp only [unaryView]
            refine (ha.sim calls g inj agree).bind fun ⟨a, ρ'⟩ ⟨v, σ'⟩ ⟨eq, agree'⟩ => ?_
            dsimp only at eq agree' ⊢
            rw [eq, unary_eq, ha.etyp, result]
            cases CSemantics.Scalars.unop u v (ty j) with
            | none => exact .none
            | some w => exact .some ⟨rfl, agree'⟩
        | step d first =>
            simp only [hop] at kind
            split at kind <;> cases kind
            rename_i isPlace
            obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp isPlace
            obtain ⟨e, found, eq, placed, _⟩ := ha.place hx
            subst eq
            simp only [unaryView, hx, placed, bind, Option.bind_some, env_find, found,
              Option.map_some, g.read found agree, ha.etyp]
            refine (Both.refl _).bind fun v w eq => ?_
            subst eq
            rw [step_eq]
            cases CSemantics.Scalars.stepped d v (ty e.kind) with
            | none => exact .none
            | some w =>
                refine .some ⟨?_, g.write inj found agree w⟩
                cases first <;> rfl
    | @binary op a b a' b' k l c r kinds ha hb =>
        rw [evalExpr, CSemantics.Scalars.evalExp, binaryTo_view]
        simp only [binaryKinds] at kinds
        cases hop : binary op with
        | value o =>
            simp only [hop, Option.some.injEq, Prod.mk.injEq] at kinds
            obtain ⟨_, rfl⟩ := kinds
            simp only [binaryView]
            refine (Both.guard (ha.apart_eq g inj hb).symm).bind fun _ _ _ => ?_
            refine (ha.sim calls g inj agree).bind fun ⟨a, ρ'⟩ ⟨v, σ'⟩ ⟨eq, agree'⟩ => ?_
            refine (hb.sim calls g inj agree').bind fun ⟨b, ρ''⟩ ⟨w, σ''⟩ ⟨eq', agree''⟩ => ?_
            dsimp only at eq eq' agree'' ⊢
            rw [eq, eq', binary_eq, ha.etyp, hb.etyp]
            cases CSemantics.Scalars.binop o v (ty k) w (ty l) with
            | none => exact .none
            | some w => exact .some ⟨rfl, agree''⟩
        | comma =>
            simp only [hop, Option.some.injEq, Prod.mk.injEq] at kinds
            obtain ⟨_, rfl⟩ := kinds
            simp only [binaryView]
            exact (ha.sim calls g inj agree).bind fun _ _ ⟨_, agree'⟩ => hb.sim calls g inj agree'
        | both =>
            simp only [hop, Option.some.injEq, Prod.mk.injEq] at kinds
            obtain ⟨_, rfl⟩ := kinds
            simp only [binaryView]
            refine (ha.sim calls g inj agree).bind fun ⟨a, ρ'⟩ ⟨v, σ'⟩ ⟨eq, agree'⟩ => ?_
            dsimp only at eq agree' ⊢
            rw [eq, truth_eq, ha.etyp]
            refine (Both.refl _).bind fun b _ same => ?_
            subst same
            cases b
            · exact .some ⟨rfl, agree'⟩
            · refine (hb.sim calls g inj agree').bind fun ⟨b, ρ''⟩ ⟨w, σ''⟩ ⟨eq', agree''⟩ => ?_
              dsimp only at eq' agree'' ⊢
              rw [eq', truth_eq, hb.etyp]
              exact (Both.refl _).bind fun b _ same => .some ⟨by rw [same]; rfl, agree''⟩
        | either =>
            simp only [hop, Option.some.injEq, Prod.mk.injEq] at kinds
            obtain ⟨_, rfl⟩ := kinds
            simp only [binaryView]
            refine (ha.sim calls g inj agree).bind fun ⟨a, ρ'⟩ ⟨v, σ'⟩ ⟨eq, agree'⟩ => ?_
            dsimp only at eq agree' ⊢
            rw [eq, truth_eq, ha.etyp]
            refine (Both.refl _).bind fun b _ same => ?_
            subst same
            cases b
            · refine (hb.sim calls g inj agree').bind fun ⟨b, ρ''⟩ ⟨w, σ''⟩ ⟨eq', agree''⟩ => ?_
              dsimp only at eq' agree'' ⊢
              rw [eq', truth_eq, hb.etyp]
              exact (Both.refl _).bind fun b _ same => .some ⟨by rw [same]; rfl, agree''⟩
            · exact .some ⟨rfl, agree'⟩
        | assign =>
            simp only [hop] at kinds
            split at kinds <;> cases kinds
            rename_i isPlace
            obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp isPlace
            obtain ⟨e, found, eq, placed, _⟩ := ha.place hx
            subst eq
            have free : (!(CSemantics.Scalars.writes b').contains e.id.stamp) =
                (!(writes b).contains x) := by
              have := g.contains inj hb.writes.1 (x := x) (by rw [found]; rfl)
              rw [hb.writes.2, ← this]
              simp [Ctx.stamp, found]
            simp only [binaryView, hx, placed, bind, Option.bind_some, env_find, found,
              Option.map_some, ha.etyp, hb.etyp, free]
            refine (Both.guard rfl).bind fun _ _ _ => ?_
            refine (hb.sim calls g inj agree).bind fun ⟨b, ρ'⟩ ⟨v, σ'⟩ ⟨eq, agree'⟩ => ?_
            dsimp only at eq agree' ⊢
            rw [eq]
            refine Both.convert.bind fun a v eq => ?_
            subst eq
            exact .some ⟨rfl, g.write inj found agree' v⟩
        | update o =>
            simp only [hop] at kinds
            split at kinds <;> cases kinds
            rename_i isPlace
            obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp isPlace
            obtain ⟨e, found, eq, placed, _⟩ := ha.place hx
            subst eq
            have free : (!(CSemantics.Scalars.writes b').contains e.id.stamp) =
                (!(writes b).contains x) := by
              have := g.contains inj hb.writes.1 (x := x) (by rw [found]; rfl)
              rw [hb.writes.2, ← this]
              simp [Ctx.stamp, found]
            simp only [binaryView, hx, placed, bind, Option.bind_some, env_find, found,
              Option.map_some, ha.etyp, hb.etyp, free]
            refine (Both.guard rfl).bind fun _ _ _ => ?_
            refine (hb.sim calls g inj agree).bind fun ⟨b, ρ'⟩ ⟨v, σ'⟩ ⟨eq, agree'⟩ => ?_
            dsimp only at eq agree' ⊢
            rw [eq, g.read found agree']
            refine (Both.refl _).bind fun w _ same => ?_
            subst same
            rw [binary_eq]
            cases CSemantics.Scalars.binop o w (ty e.kind) v (ty l) with
            | none => exact .none
            | some w =>
                refine Both.convert.bind fun a v eq => ?_
                subst eq
                exact .some ⟨rfl, g.write inj found agree' v⟩
    | @cond c a b c' a' b' j k l hc ha hb =>
        rw [evalExpr, CSemantics.Scalars.evalExp, ha.kindOf, hb.kindOf]
        simp only [bind, Option.bind_some]
        refine (hc.sim calls g inj agree).bind fun ⟨a, ρ'⟩ ⟨v, σ'⟩ ⟨eq, agree'⟩ => ?_
        dsimp only at eq agree' ⊢
        rw [eq, truth_eq, hc.etyp]
        refine (Both.refl _).bind fun b _ same => ?_
        subst same
        cases b
        · refine (hb.sim calls g inj agree').bind fun ⟨b, ρ''⟩ ⟨w, σ''⟩ ⟨eq', agree''⟩ => ?_
          dsimp only at eq' agree'' ⊢
          rw [eq', hb.etyp]
          exact Both.convert.bind fun a v eq => .some ⟨eq, agree''⟩
        · refine (ha.sim calls g inj agree').bind fun ⟨b, ρ''⟩ ⟨w, σ''⟩ ⟨eq', agree''⟩ => ?_
          dsimp only at eq' agree'' ⊢
          rw [eq', ha.etyp]
          exact Both.convert.bind fun a v eq => .some ⟨eq, agree''⟩
    | cast hs ha =>
        rw [evalExpr, CSemantics.Scalars.evalExp, hs]
        refine (ha.sim calls g inj agree).bind fun ⟨a, ρ'⟩ ⟨v, σ'⟩ ⟨eq, agree'⟩ => ?_
        dsimp only at eq agree' ⊢
        rw [eq, ha.etyp]
        exact Both.convert.bind fun a v eq => .some ⟨eq, agree'⟩
    | @call x d i ps es ts free known callable params hs =>
        rw [evalExpr, CSemantics.Scalars.evalExp, env_find, free, sigs_lookup, known]
        simp only [Option.map_none, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
          Option.map_some, bind, Option.bind_some]
        refine (Both.guard (hs.apart_eq g inj).symm).bind fun _ _ _ => ?_
        refine (hs.sim calls g inj agree params rfl).bind fun ⟨vs, ρ'⟩ ⟨ws, σ'⟩ ⟨eq, agree'⟩ => ?_
        dsimp only at eq agree' ⊢
        rw [eq, calls x d i known callable]
        exact (Both.refl _).bind fun b _ same => .some ⟨by rw [same], agree'⟩

  theorem TypedArgs.sim {es ts m} (h : TypedArgs Δ Θ es ts m) (calls : Calls Δ φ ψ)
      (g : Good f n Θ) (inj : Injective f n) {ρ σ} (agree : Agree f n ρ σ)
      {ps : List (C.ident × C.typ)} {ks : List Kind} (params : ps.map paramKind = ks.map some)
      (len : ks.length = m) :
      Both (fun a b => a.1 = b.1 ∧ Agree f n a.2 b.2) (evalArgs Δ.sigs φ Θ.env ρ es ks)
        (CSemantics.Scalars.evalArgs ψ σ ts (ps.map Prod.snd)) := by
    cases h with
    | nil =>
        cases ks <;> cases ps <;> simp at params len
        rw [evalArgs, List.map_nil, CSemantics.Scalars.evalArgs]
        exact .some ⟨rfl, agree⟩
    | cons h hs =>
        cases ks <;> cases ps <;> simp at params len
        rename_i k ks p ps
        obtain ⟨kind, params⟩ := params
        have : p.2 = ty k := by
          obtain ⟨i, t⟩ := p
          simp only [paramKind] at kind
          split at kind <;> cases kind
          rename_i eq
          cases eq
          rfl
        rw [evalArgs, List.map_cons, CSemantics.Scalars.evalArgs, this]
        refine (h.sim calls g inj agree).bind fun ⟨a, ρ'⟩ ⟨v, σ'⟩ ⟨eq, agree'⟩ => ?_
        dsimp only at eq agree' ⊢
        rw [eq, h.etyp]
        refine Both.convert.bind fun a v eq => ?_
        subst eq
        refine (hs.sim calls g inj agree' params len).bind
          fun ⟨vs, ρ'⟩ ⟨ws, σ'⟩ ⟨eq, agree'⟩ => ?_
        exact .some ⟨by simp only at eq ⊢; rw [eq], agree'⟩
end

end LCC.Cparser.ElabProof.Scalars
