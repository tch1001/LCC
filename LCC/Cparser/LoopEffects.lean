/-
  A common symbolic language for loop expressions and effects. Variables
  resolve by stamp. A local initialization and its hoisted assignment have
  the same representation, while assignments require a target slot.
-/
import LCC.Cparser.TypedLoopSemantics

namespace LCC.Cparser.LoopProof
open CSemantics CSemantics.Loops

abbrev State := Nat → Option Int32

inductive Term where
  | invalid
  | lit (n : Int)
  | var (i : Nat)
  | un (op : C.unary_operator) (a : Term)
  | bin (op : C.binary_operator) (a b : Term)
  | cond (c a b : Term)
  deriving DecidableEq, Repr

def Term.eval (σ : State) : Term → Option Int32
  | .invalid => none
  | .lit n => some (I32.repr n)
  | .var i => σ i
  | .un op a => do unary op (← a.eval σ)
  | .bin op a b => do binary op (← a.eval σ) (fun _ => b.eval σ)
  | .cond c a b => do if (← c.eval σ) == I32.zero then b.eval σ else a.eval σ

def term : C.exp → Term
  | ⟨.EConst (.CInt n .IInt _), .TInt .IInt []⟩ => .lit n
  | ⟨.EVar id, .TInt .IInt []⟩ => .var id.stamp
  | ⟨.EUnop op e, .TInt .IInt []⟩ => .un op (term e)
  | ⟨.EBinop op a b (.TInt .IInt []), .TInt .IInt []⟩ => .bin op (term a) (term b)
  | ⟨.EConditional c a b, .TInt .IInt []⟩ => .cond (term c) (term a) (term b)
  | ⟨.ECast (.TInt .IInt []) a, .TInt .IInt []⟩ => term a
  | _ => .invalid

@[simp] theorem term_eval (σ : State) (a : C.exp) :
    (term a).eval σ = evalExp σ a := by
  induction a using evalExp.induct <;> simp_all [term, Term.eval, evalExp]

def Term.truth (a : Term) (σ : State) : Option Bool :=
  (a.eval σ).map (· != I32.zero)

@[simp] theorem term_test (ρ : Store) (a : C.exp) :
    (term a).truth (read ρ) = test ρ a := by simp [Term.truth, test]

def put (σ : State) (i : Nat) (v : Int32) : State :=
  fun j => if j == i then some v else σ j

@[simp] theorem read_write (ρ : Store) (i : Nat) (v : Int32) :
    read ((i, some v) :: ρ) = put (read ρ) i v := by
  funext j
  simp only [CSemantics.read, put, List.lookup_cons]
  cases j == i <;> rfl

theorem read_empty {ρ : Store} {i : Nat} (h : ρ.lookup i = none) :
    read ((i, none) :: ρ) = read ρ := by
  funext j
  simp only [CSemantics.read, List.lookup_cons]
  cases he : j == i
  · rfl
  · have : j = i := beq_iff_eq.mp he
    rw [this, h]
    rfl

inductive Act where
  | invalid
  | skip
  | demand (a : Term)
  | assign (i : Nat) (a : Term)
  deriving DecidableEq, Repr

def Act.exec (σ : State) : Act → Option State
  | .invalid => none
  | .skip => some σ
  | .demand a => do
    let _ ← a.eval σ
    return σ
  | .assign i a => do return put σ i (← a.eval σ)

def core : C.exp → Act
  | ⟨.EBinop .Oassign ⟨.EVar id, .TInt .IInt []⟩ a (.TInt .IInt []), .TInt .IInt []⟩ =>
      .assign id.stamp (term a)
  | a => .demand (term a)

def effect (e : C.exp) : Act := core (lowerEffect e)

def clause : C.stmt → Act
  | ⟨.Sskip, _⟩ => .skip
  | ⟨.Sdo e, _⟩ => effect e
  | _ => .invalid

def initializer : C.decl → Act
  | ⟨.Storage_auto, id, .TInt .IInt [], some (.Init_single e)⟩ => .assign id.stamp (term e)
  | ⟨.Storage_auto, _, .TInt .IInt [], none⟩ => .skip
  | _ => .invalid

theorem effect_source {ρ τ : Store} {e : C.exp} (h : execExp ρ e = some τ) :
    (effect e).exec (read ρ) = some (read τ) := by
  unfold effect execExp at *
  generalize lowerEffect e = a at *
  unfold execCore at h
  unfold core
  split
  · rename_i id a
    simp only [write, bind, Option.bind_eq_some_iff] at h
    obtain ⟨v, hv, hw⟩ := h
    split at hw
    · cases hw
      simp [Act.exec, hv]
    · contradiction
  · simp only [bind, Option.bind_eq_some_iff] at h
    obtain ⟨v, hv, h⟩ := h
    cases h
    simp [Act.exec, hv]

theorem declare_source {ρ τ : Store} {d : C.decl} (h : declare ρ d = some τ) :
    (initializer d).exec (read ρ) = some (read τ) := by
  unfold declare guard at h
  split at h
  · rename_i id init
    split at h
    · rename_i hf
      have hn : ρ.lookup id.stamp = none := Option.isNone_iff_eq_none.mp hf
      rcases init with _ | (_ | _ | _ | _)
      · simp at h
        subst τ
        exact congrArg some (read_empty hn).symm
      · simp only [bind, Option.bind_eq_some_iff] at h
        simp at h
        obtain ⟨_, ⟨v, hv, rfl⟩, rfl⟩ := h
        simp [initializer, Act.exec, hv]
      all_goals simp at h
    · contradiction
  · contradiction

def Live (ids : List Nat) (ρ : Store) : Prop := ∀ i ∈ ids, (ρ.lookup i).isSome

def Act.valid (ids : List Nat) : Act → Bool
  | .invalid => false
  | .assign i _ => ids.contains i
  | _ => true

theorem Live.push {ids : List Nat} {ρ : Store} (h : Live ids ρ) (i : Nat) (v : Int32) :
    Live ids ((i, some v) :: ρ) := by
  intro j hj
  simp only [List.lookup_cons]
  split
  · rfl
  · exact h j hj

theorem effect_target {ids : List Nat} {ρ : Store} {σ : State} {e : C.exp}
    (hl : Live ids ρ) (hk : (effect e).valid ids)
    (h : (effect e).exec (read ρ) = some σ) :
    ∃ τ, execExp ρ e = some τ ∧ read τ = σ ∧ Live ids τ := by
  unfold effect execExp at *
  generalize lowerEffect e = a at *
  unfold core at hk h
  unfold execCore
  split
  · rename_i id a
    simp [Act.valid] at hk
    simp only [Act.exec, term_eval, bind, Option.bind_eq_some_iff] at h
    obtain ⟨v, hv, hs⟩ := h
    cases hs
    exact ⟨_, by simp [hv, write, hl _ hk], read_write _ _ _, hl.push _ _⟩
  · simp only [Act.exec, term_eval, bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, hv, hs⟩ := h
    cases hs
    exact ⟨ρ, by simp [hv], rfl, hl⟩

def simple : C.stmt → Bool
  | ⟨.Sskip, _⟩ | ⟨.Sdo _, _⟩ => true
  | _ => false

theorem clause_source {ρ τ : Store} {s : C.stmt}
    (hs : simple s) (h : action ρ s = some τ) :
    (clause s).exec (read ρ) = some (read τ) := by
  rcases s with ⟨d, l⟩
  cases d <;> try contradiction
  · simp [action, evalStmt] at h
    cases h
    rfl
  · rename_i e
    cases he : execExp ρ e <;> simp [action, evalStmt, he] at h
    subst τ
    exact effect_source he

theorem clause_target {ids : List Nat} {ρ : Store} {σ : State} {s : C.stmt}
    (hl : Live ids ρ) (hk : (clause s).valid ids)
    (h : (clause s).exec (read ρ) = some σ) :
    ∃ τ, action ρ s = some τ ∧ read τ = σ ∧ Live ids τ := by
  rcases s with ⟨d, l⟩
  cases d <;> try contradiction
  · exact ⟨_, by simp [action, evalStmt], Option.some.inj h, hl⟩
  · rename_i e
    obtain ⟨τ, ht, he, hv⟩ := effect_target (e := e) hl hk h
    exact ⟨τ, by simp [action, evalStmt, ht], he, hv⟩

def slots (ρ : Store) : List Nat := ρ.map Prod.fst

theorem live_slots (ρ : Store) : Live (slots ρ) ρ := by
  induction ρ with
  | nil => simp [Live, slots]
  | cons p ρ ih =>
    rcases p with ⟨i, v⟩
    intro j hj
    simp only [slots, List.map_cons, List.mem_cons] at hj
    simp only [List.lookup_cons]
    cases he : j == i
    · exact ih j (hj.resolve_left (fun h => by simp [h] at he))
    · rfl

theorem locals_read {ds : List C.decl} {ρ τ : Store}
    (h : ds.foldlM enterLocal ρ = some τ) : read τ = read ρ := by
  induction ds generalizing ρ with
  | nil => cases h; rfl
  | cons d ds ih =>
    rw [List.foldlM_cons] at h
    cases he : enterLocal ρ d <;> rw [he] at h
    · contradiction
    rw [ih h]
    unfold enterLocal at he
    split at he
    · rename_i hi
      unfold declare at he
      split at he
      · rename_i id init
        cases init with
        | some _ => contradiction
        | none =>
          have ha := declare_source (d := ⟨.Storage_auto, id, .TInt .IInt [], none⟩) he
          exact (Option.some.inj ha).symm
      · contradiction
    · contradiction

end LCC.Cparser.LoopProof
