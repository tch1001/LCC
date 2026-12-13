/-
  LCC — Lean C Compiler
  Reference collectors insert a fixed set of identifiers into any input.
  The recursive proofs visit each constructor of the actual C syntax.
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

mutual

private theorem types (t : typ) : Collector (addTyp t) := by
  cases t with
  | TVoid | TInt | TFloat => exact empty
  | TNamed | TStruct | TUnion | TEnum => exact one _
  | TPtr t _ | TArray t _ _ => exact types t
  | TFun t ps _ _ =>
    cases ps with
    | none => exact types t
    | some ps => exact (types t).comp (vars ps)

private theorem vars (ps : List (ident × typ)) : Collector (addVars ps) := by
  rcases ps with _ | ⟨⟨_, t⟩, rest⟩
  · exact empty
  · exact (types t).comp (vars rest)

end

mutual

private theorem init (i : C.init) : Collector (addInit i) := by
  cases i with
  | Init_single e => exact expr e
  | Init_array il => exact inits il
  | Init_struct id il => exact fieldsInit id il
  | Init_union id _ i => exact (one id).comp (init i)

private theorem inits (l : List C.init) : Collector (addInits l) := by
  cases l with
  | nil => exact empty
  | cons i rest => exact (init i).comp (inits rest)

private theorem fieldsInit (id : ident) (l : List (field × C.init)) :
    Collector (addInitsWithFields id l) := by
  rcases l with _ | ⟨⟨_, i⟩, rest⟩
  · exact one id
  · exact (init i).comp (fieldsInit id rest)

private theorem expr (e : exp) : Collector (addExp e) := by
  rcases e with ⟨d, t⟩
  have ty := types t
  cases d with
  | EConst c => cases c <;> first | exact ty | refine ty.comp (one _)
  | ESizeof _ | EAlignof _ => refine ty.comp (types _)
  | EVar _ => refine ty.comp (one _)
  | EUnop _ a => exact ty.comp (expr a)
  | EBinop _ a b _ => exact (ty.comp (expr a)).comp (expr b)
  | EConditional c a b => exact ((ty.comp (expr c)).comp (expr a)).comp (expr b)
  | ECast t a => exact (ty.comp (types t)).comp (expr a)
  | ECompound t i => exact (ty.comp (types t)).comp (init i)
  | ECall f args => exact (ty.comp (expr f)).comp (exprs args)

private theorem exprs (es : List exp) : Collector (addExps es) := by
  cases es with
  | nil => exact empty
  | cons e rest => exact (expr e).comp (exprs rest)

end

private theorem decl (d : C.decl) : Collector (addDecl d) := by
  rcases d with ⟨_, _, t, _ | i⟩
  · exact types t
  · exact (types t).comp (init i)

private theorem operands (l : List C.asm_operand) : Collector (addAsmOperands l) := by
  induction l with
  | nil => exact empty
  | cons op _ ih => exact (expr op.2.2).comp ih

mutual

private theorem statement (s : stmt) : Collector (addStmt s) := by
  rcases s with ⟨d, _⟩
  cases d with
  | Sskip | Sbreak | Scontinue | Sgoto => exact empty
  | Sdo e => exact expr e
  | Sseq a b => exact (statement a).comp (statement b)
  | Sif e a b => exact ((expr e).comp (statement a)).comp (statement b)
  | Swhile e b | Sdowhile b e | Sswitch e b => exact (expr e).comp (statement b)
  | Sfor a e n b =>
    exact (((statement a).comp (expr e)).comp (statement n)).comp (statement b)
  | Slabeled l b => cases l <;> first | exact statement b | refine (expr _).comp (statement b)
  | Sreturn x => cases x <;> first | exact empty | exact expr _
  | Sblock ss => exact statements ss
  | Sdecl d => exact decl d
  | Sasm _ _ outputs inputs _ => exact (operands outputs).comp (operands inputs)

private theorem statements (ss : List stmt) : Collector (addStmts ss) := by
  cases ss with
  | nil => exact empty
  | cons s rest => exact (statement s).comp (statements rest)

end

private theorem locals (ds : List C.decl) :
    Collector (fun r => ds.foldl (fun acc d => addDecl d acc) r) := by
  induction ds with
  | nil => exact empty
  | cons d ds ih => exact (decl d).comp ih

private theorem fundef (f : C.fundef) : Collector (addFundef f) := by
  have ty := (types f.fd_ret).comp (vars f.fd_params)
  exact (ty.comp (locals f.fd_locals)).comp (statement f.fd_body)

private theorem fields (fs : List field) : Collector (addFields fs) := by
  induction fs with
  | nil => exact empty
  | cons f _ ih => exact (types f.fld_typ).comp ih

private theorem enum (l : List enumerator) : Collector (addEnum l) := by
  induction l with
  | nil => exact empty
  | cons x _ ih =>
    rcases x with ⟨_, _, _ | e⟩
    · exact ih
    · exact (expr e).comp ih

end Collector

theorem addInit_spec (i : C.init) : Collector (addInit i) := Collector.init i

/-- Collect all direct references of a declaration independently of
    whether the declaration is reachable. -/
def collectGlob (g : globdecl) : IdSet → IdSet :=
  match g.gdesc with
  | .Gdecl d => addDecl d
  | .Gfundef f => addFundef f
  | .Gcompositedef _ _ _ fields =>
    addFields fields
  | .Gtypedef _ t => addTyp t
  | .Genumdef _ _ items =>
    addEnum items
  | .Gcompositedecl .. | .Gpragma _ => fun r => r

theorem collectGlob_spec (g : globdecl) : Collector (collectGlob g) := by
  unfold collectGlob
  split
  · exact Collector.decl _
  · exact Collector.fundef _
  · exact Collector.fields _
  · exact Collector.types _
  · exact Collector.enum _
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
