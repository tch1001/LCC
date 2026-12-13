/-
  LCC — Lean C Compiler
  Exact effect of Cleanup on the reversed elaborator buffer, and preservation
  of complete ordered declaration lists for every reference the pass found.
-/
import LCC.Cparser.Cleanup

namespace LCC.Cparser.Cleanup
open LCC.C

/-- Only variable declarations and function definitions have corresponding
    entries in the debug collector. Other discarded declarations are silent. -/
def removalFor (g : globdecl) : Option RemovalEvent :=
  match g.gdesc with
  | .Gdecl d => some (.globalDeclaration d.id)
  | .Gfundef f => some (.functionDefinition f.fd_name)
  | _ => none

/-- Global declarations which Cleanup must retain even if unreferenced. -/
def exported (g : globdecl) : Bool :=
  match g.gdesc with
  | .Gdecl d => visibleDecl d
  | .Gfundef f => visibleFundef f
  | .Gpragma _ => true
  | _ => false

/-- Ordered result specification for the tail-recursive accumulator loop. -/
theorem simplifyGlobdecls_eq (p : C.program) (r : IdSet) (acc : C.program)
    (ev : List RemovalEvent) :
    simplifyGlobdecls p r acc ev =
      ⟨(p.filter (keepGlobdecl r)).reverse ++ acc,
       ev.reverse ++ p.filterMap (fun g => if keepGlobdecl r g then none else removalFor g)⟩ := by
  induction p generalizing acc ev with
  | nil => simp [simplifyGlobdecls]
  | cons g gs ih =>
    by_cases h : keepGlobdecl r g = true
    · simp [simplifyGlobdecls, h, ih]
    · simp only [simplifyGlobdecls, if_neg h, ih, List.filter_cons, List.filterMap_cons]
      cases hd : g.gdesc <;> simp [removalFor, hd]

/-- The actual result contains the retained declarations in *source order*
    and the callbacks in *buffer order*. No assumption about saturation. -/
theorem programWithEvents_spec (p : C.program) :
    programWithEvents p =
      ⟨(p.filter (keepGlobdecl (references p))).reverse,
       p.filterMap (fun g => if keepGlobdecl (references p) g then none else removalFor g)⟩ := by
  change simplifyGlobdecls p (references p) [] [] = _
  simp [simplifyGlobdecls_eq]

theorem program_eq (p : C.program) :
    program p = p.reverse.filter (keepGlobdecl (references p)) := by
  simp [program, programWithEvents_spec, List.filter_reverse]

theorem program_sublist (p : C.program) : (program p).Sublist p.reverse := by
  rw [program_eq]
  exact List.filter_sublist

theorem program_mem (p : C.program) (g : globdecl) :
    g ∈ program p ↔ g ∈ p ∧ keepGlobdecl (references p) g := by
  simp [program_eq]

theorem keep_exported {g : globdecl} (r : IdSet) (h : exported g) :
    keepGlobdecl r g := by
  unfold exported at h
  unfold keepGlobdecl
  cases hd : g.gdesc <;> simp_all

/-- A query that only asks for retained definitions has the same complete
    answer, with multiplicities and shadowing order unchanged. -/
theorem query_eq (p : C.program) (q : globdecl → Bool)
    (covered : ∀ g, q g → keepGlobdecl (references p) g) :
    (program p).filter q = p.reverse.filter q := by
  rw [program_eq, List.filter_filter]
  congr 1
  funext g
  cases h : q g
  · rfl
  · simp [covered g h]

theorem exports_eq (p : C.program) :
    (program p).filter exported = p.reverse.filter exported :=
  query_eq p exported (fun _ h => keep_exported _ h)

/-- Which declarations supply a particular elaborated identifier? An enum
    supplies both its tag and the identifiers of its enumerators. -/
def supplies (i : ident) (g : globdecl) : Bool :=
  match g.gdesc with
  | .Gdecl d => d.id == i
  | .Gfundef f => f.fd_name == i
  | .Gcompositedecl _ j _ | .Gcompositedef _ j _ _ | .Gtypedef j _ => j == i
  | .Genumdef j _ items => j == i || items.any (fun x => x.1 == i)
  | .Gpragma _ => false

theorem keep_supplies {i : ident} {r : IdSet} (hi : i ∈ r) {g : globdecl}
    (h : supplies i g) : keepGlobdecl r g := by
  have hm : idMem i r := by simp [idMem, hi]
  unfold supplies at h
  unfold keepGlobdecl
  cases hd : g.gdesc <;> simp [hd] at h ⊢
  all_goals first | exact Or.inr (h ▸ hm) | exact h ▸ hm | skip
  rcases h with rfl | ⟨v, init, he⟩
  · exact Or.inl hm
  · exact Or.inr ⟨i, ⟨v, init, he⟩, hm⟩

/-- Resolution of a collected identifier retains all its declarations, even
    when a forward declaration and a definition have the same identifier. -/
theorem resolution_eq (p : C.program) {i : ident} (hi : i ∈ references p) :
    (program p).filter (supplies i) = p.reverse.filter (supplies i) :=
  query_eq p _ (fun _ h => keep_supplies hi h)

end LCC.Cparser.Cleanup
