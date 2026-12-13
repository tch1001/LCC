/-
  LCC — Lean C Compiler
  Reference collectors insert a fixed set of identifiers into any input.
  These theorems quantify over all budgets, including truncated traversals.
-/
import LCC.Cparser.CleanupProof

namespace LCC.Cparser.Cleanup
open LCC.C

structure Collector (f : IdSet → IdSet) : Prop where
  extend : ∀ r, List.Sublist r (f r)
  union : ∀ r i, i ∈ f r ↔ i ∈ r ∨ i ∈ f []

namespace Collector

private theorem empty : Collector (fun r => r) :=
  ⟨fun _ => List.Sublist.refl _, by simp⟩

private theorem comp {f g : IdSet → IdSet} (hf : Collector f) (hg : Collector g) :
    Collector (fun r => g (f r)) where
  extend r := (hf.extend r).trans (hg.extend _)
  union r i := by rw [hg.union, hf.union, hg.union (f []), or_assoc]

private theorem one (j : ident) : Collector (addId j) where
  extend r := by
    unfold addId
    split
    · exact List.Sublist.refl _
    · exact List.Sublist.cons _ (List.Sublist.refl _)
  union r i := by
    simp [addId, idMem]
    split
    · rename_i h
      simp_all
    · simp [or_comm]

private theorem types (n : Nat) :
    (∀ t, Collector (addTypFuel n t)) ∧ (∀ ts, Collector (addVarsFuel n ts)) := by
  induction n with
  | zero => constructor <;> intro <;> exact empty
  | succ n ih =>
    constructor
    · intro t
      cases t <;> first | exact empty | exact one _ | exact ih.1 _ | skip
      rename_i _ params _ _
      cases params
      · exact ih.1 _
      · refine (ih.1 _).comp (ih.2 _)
    · intro ts
      cases ts with
      | nil => exact empty
      | cons a _ =>
        cases a
        refine (ih.1 _).comp (ih.2 _)

private structure Expressions (n : Nat) : Prop where
  init : ∀ i, Collector (addInitFuel n i)
  inits : ∀ l, Collector (addInitsFuel n l)
  fields : ∀ i l, Collector (addInitsWithFieldsFuel n i l)
  expr : ∀ e, Collector (addExpFuel n e)
  exprs : ∀ es, Collector (addExpsFuel n es)

private theorem expressions (n : Nat) : Expressions n := by
  induction n with
  | zero => constructor <;> intros <;> exact empty
  | succ n h =>
    constructor
    · intro i
      cases i
      · exact h.expr _
      · exact h.inits _
      · exact h.fields _ _
      · refine (one _).comp (h.init _)
    · rintro (_ | ⟨i, is⟩)
      · exact empty
      · refine (h.init _).comp (h.inits _)
    · rintro id (_ | ⟨⟨_, i⟩, is⟩)
      · exact one _
      · refine (h.init _).comp (h.fields _ _)
    · rintro ⟨d, t⟩
      have ty := (types n).1 t
      cases d with
      | EConst c =>
        cases c <;> first | exact ty | refine ty.comp (one _)
      | ESizeof _ | EAlignof _ => refine ty.comp ((types n).1 _)
      | EVar _ => refine ty.comp (one _)
      | EUnop => refine ty.comp (h.expr _)
      | EBinop => refine (ty.comp (h.expr _)).comp (h.expr _)
      | EConditional => refine ((ty.comp (h.expr _)).comp (h.expr _)).comp (h.expr _)
      | ECast => refine (ty.comp ((types n).1 _)).comp (h.expr _)
      | ECompound => refine (ty.comp ((types n).1 _)).comp (h.init _)
      | ECall => refine (ty.comp (h.expr _)).comp (h.exprs _)
    · rintro (_ | ⟨e, es⟩)
      · exact empty
      · refine (h.expr _).comp (h.exprs _)

private theorem decl (n : Nat) (d : C.decl) : Collector (addDeclFuel n d) := by
  rcases d with ⟨_, _, t, _ | i⟩
  · exact (types n).1 _
  · refine ((types n).1 _).comp ((expressions n).init _)

private theorem operands (n : Nat) (l : List C.asm_operand) :
    Collector (addAsmOperandsFuel n l) := by
  induction n generalizing l with
  | zero => exact empty
  | succ n ih =>
    cases l
    · exact empty
    · refine ((expressions n).expr _).comp (ih _)

private theorem statements (n : Nat) :
    (∀ s, Collector (addStmtFuel n s)) ∧ (∀ ss, Collector (addStmtsFuel n ss)) := by
  induction n with
  | zero => constructor <;> intro <;> exact empty
  | succ n ih =>
    have e := (expressions n).expr
    have s := ih.1
    constructor
    · rintro ⟨d, _⟩
      cases d with
      | Sskip | Sbreak | Scontinue | Sgoto => exact empty
      | Sdo => exact e _
      | Sseq => refine (s _).comp (s _)
      | Sif => refine ((e _).comp (s _)).comp (s _)
      | Swhile | Sdowhile | Sswitch => refine (e _).comp (s _)
      | Sfor => refine (((s _).comp (e _)).comp (s _)).comp (s _)
      | Slabeled l _ =>
        cases l <;> first | exact s _ | refine (e _).comp (s _)
      | Sreturn x => cases x <;> first | exact empty | exact e _
      | Sblock => exact ih.2 _
      | Sdecl => exact decl n _
      | Sasm => refine (operands n _).comp (operands n _)
    · intro ss
      cases ss
      · exact empty
      · refine (s _).comp (ih.2 _)

private theorem locals (n : Nat) (ds : List C.decl) :
    Collector (fun r => ds.foldl (fun acc d => addDeclFuel n d acc) r) := by
  induction ds with
  | nil => exact empty
  | cons d ds ih => exact (decl n d).comp ih

private theorem fundef (n : Nat) (f : C.fundef) : Collector (addFundefFuel n f) := by
  have ty := ((types n).1 f.fd_ret).comp ((types n).2 f.fd_params)
  exact (ty.comp (locals n f.fd_locals)).comp ((statements n).1 f.fd_body)

private theorem fields (n : Nat) (fs : List field) : Collector (addFieldsFuel n fs) := by
  induction n generalizing fs with
  | zero => exact empty
  | succ n ih =>
    cases fs
    · exact empty
    · refine ((types n).1 _).comp (ih _)

private theorem enum (n : Nat) (l : List enumerator) : Collector (addEnumFuel n l) := by
  induction n generalizing l with
  | zero => exact empty
  | succ n ih =>
    rcases l with _ | ⟨⟨_, _, _ | e⟩, es⟩
    · exact empty
    · exact ih _
    · refine ((expressions n).expr _).comp (ih _)

end Collector

/-- Collect a declaration's direct references with the production budgets,
    independently of whether the declaration is reachable. -/
def collectGlob (g : globdecl) : IdSet → IdSet :=
  match g.gdesc with
  | .Gdecl d => addDeclAt d
  | .Gfundef f => addFundefAt f
  | .Gcompositedef _ _ _ fields =>
    addFieldsFuel (Cutil.budget_of_nodes fields.length) fields
  | .Gtypedef _ t => addTypFuel 10000 t
  | .Genumdef _ _ items =>
    addEnumFuel (Cutil.budget_of_nodes (Cutil.enumerators_nodes items)) items
  | .Gcompositedecl .. | .Gpragma _ => fun r => r

theorem collectGlob_spec (g : globdecl) : Collector (collectGlob g) := by
  unfold collectGlob
  split
  · exact Collector.decl _ _
  · exact Collector.fundef _ _
  · exact Collector.fields _ _
  · exact (Collector.types _).1 _
  · exact Collector.enum _ _
  · exact Collector.empty
  · exact Collector.empty

def dependencies (g : globdecl) : IdSet := collectGlob g []

/-- A reference to a tag or an enumerator activates the entire enum. -/
def mentioned (g : globdecl) (r : IdSet) : Bool :=
  match g.gdesc with
  | .Gdecl d => idMem d.id r
  | .Gfundef f => idMem f.fd_name r
  | .Gcompositedef _ id _ _ | .Gcompositedecl _ id _ | .Gtypedef id _ => idMem id r
  | .Genumdef id _ items => idMem id r || items.any (fun x => idMem x.1 r)
  | .Gpragma _ => false

theorem mentioned_iff (g : globdecl) (r : IdSet) :
    mentioned g r ↔ ∃ i ∈ r, supplies i g := by
  cases hd : g.gdesc <;> simp [supplies, mentioned, hd, idMem]
  constructor
  · rintro (h | ⟨i, ⟨n, e, hg⟩, hi⟩)
    · exact ⟨_, h, Or.inl rfl⟩
    · exact ⟨i, hi, Or.inr ⟨n, e, hg⟩⟩
  · rintro ⟨j, hj, rfl | ⟨n, e, hg⟩⟩
    · exact Or.inl hj
    · exact Or.inr ⟨j, ⟨n, e, hg⟩, hj⟩

theorem mentioned_mono {g : globdecl} {r s : IdSet} (h : r ⊆ s)
    (hm : mentioned g r) : mentioned g s := by
  obtain ⟨i, hi, hg⟩ := (mentioned_iff g r).mp hm
  exact (mentioned_iff g s).mpr ⟨i, h hi, hg⟩

theorem keep_iff (g : globdecl) (r : IdSet) :
    keepGlobdecl r g ↔ exported g ∨ mentioned g r := by
  cases hd : g.gdesc <;> simp [keepGlobdecl, exported, mentioned, hd]

def scanStep (g : globdecl) (r : IdSet) : IdSet :=
  if mentioned g r then collectGlob g r else r

theorem scan_cons (g : globdecl) (gs : C.program) (r : IdSet) :
    addNeededOne (g :: gs) r = addNeededOne gs (scanStep g r) := by
  rcases g with ⟨d, _⟩
  cases d <;> simp [addNeededOne, scanStep, mentioned, collectGlob]
  all_goals rfl

theorem initial_cons (g : globdecl) (gs : C.program) (r : IdSet) :
    addInitial (g :: gs) r = addInitial gs (if exported g then collectGlob g r else r) := by
  rcases g with ⟨d, _⟩
  cases d <;> simp [addInitial, exported, collectGlob]

end LCC.Cparser.Cleanup
