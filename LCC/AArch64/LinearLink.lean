/- Separate compilation at the Linear and unexpanded Asm boundaries.
   Linking here is CompCert's program linker, before object emission. -/
import LCC.AArch64.LinearRun

namespace LCC.AArch64.LinearBackend

section PartialPrograms
variable {A B V : Type} [Linker A] [Linker V]

private theorem matched_defs (f : A → Res B) (p : Program A V)
    {xs : List (Ident × Globdef A V)} {ys : List (Ident × Globdef B V)}
    (h : ListForall2 (match_ident_globdef (fun _ x y => f x = .ok y) Eq p) xs ys) :
    transf_globdefs (fun _ x => f x) (fun _ (v : V) => .ok v) xs = .ok ys := by
  induction h with
  | nil => rfl
  | @cons x y xs ys head _ ih =>
    rcases x with ⟨i, g⟩
    rcases y with ⟨i', g'⟩
    change i = i' ∧ match_globdef (fun _ x y => f x = .ok y) Eq p g g' at head
    obtain ⟨rfl, head⟩ := head
    cases head with
    | fun_def _ translated =>
      simp only [transf_globdefs, translated, ih, Res.bind_def, Res.bind, Res.pure_def]
    | var_def preserved =>
      cases preserved with
      | intro eq =>
        cases eq
        simp only [transf_globdefs, transf_globvar, ih, Res.bind_def, Res.bind, Res.pure_def]

/-- For a context-independent partial program transformation the matching
    relation recovers the actual successful translation. -/
theorem matched_translation (f : A → Res B) {p : Program A V} {q : Program B V}
    (h : match_program (fun _ x y => f x = .ok y) Eq p q) :
    transform_partial_program f p = .ok q := by
  obtain ⟨defs, entry, publicEq⟩ := h
  have tr := matched_defs f p defs
  simp only [transform_partial_program, transform_partial_program2, tr, Res.bind_def, Res.bind,
    Res.pure_def, ← publicEq, ← entry]

end PartialPrograms

variable {a : Archi.AbiKind} {syms : Asmgen.Symbols}

/-- A single ABI and a single set of global symbol decisions are used
    across all translation units. -/
def translated (a : Archi.AbiKind) (syms : Asmgen.Symbols) (p : Linear.program)
    (tp : Asm.Program) : Prop := compile a syms p = .ok tp

instance link_translation (a : Archi.AbiKind) (syms : Asmgen.Symbols) :
    TransfLink (translated a syms) where
  transf_link := by
    intro p₁ p₂ tp₁ tp₂ p linked h₁ h₂
    letI : ABI := ⟨a⟩
    obtain ⟨mp₁, s₁, g₁⟩ := compile_inv h₁
    obtain ⟨mp₂, s₂, g₂⟩ := compile_inv h₂
    obtain ⟨mp, lm, s⟩ := (TransfPartialLink (V := Unit) Stacking.transf_function).transf_link
      linked (Stackingproof.transf_program_match s₁) (Stackingproof.transf_program_match s₂)
    obtain ⟨tp, lt, g⟩ := (TransfPartialLink (V := Unit) (Asmgen.transf_function syms)).transf_link
      lm (Asmgen.transf_program_match g₁) (Asmgen.transf_program_match g₂)
    have stacked : Stacking.transf_program p = .ok mp :=
      matched_translation Stacking.transf_fundef s
    have emitted : Asmgen.transf_program syms mp = .ok tp :=
      matched_translation (Asmgen.transf_fundef syms) g
    refine ⟨tp, lt, ?_⟩
    simp only [translated, compile, stacked, Res.bind_def, Res.bind, emitted]

/-- Run both passes independently on each unit. -/
def compile_units (a : Archi.AbiKind) (syms : Asmgen.Symbols) :
    NList Linear.program → Res (NList Asm.Program)
  | .nbase p => do return .nbase (← compile a syms p)
  | .ncons p ps => do
    let tp ← compile a syms p
    return .ncons tp (← compile_units a syms ps)

variable {ps : NList Linear.program} {ts : NList Asm.Program} {p : Linear.program}

theorem compile_units_match (ok : compile_units a syms ps = .ok ts) :
    NListForall2 (translated a syms) ps ts := by
  induction ps generalizing ts with
  | nbase p =>
    simp only [compile_units, Res.bind_def, Res.pure_def] at ok
    cases h : compile a syms p <;> simp only [h, Res.bind] at ok <;> try contradiction
    cases ok
    exact .nbase_forall2 h
  | ncons p ps ih =>
    simp only [compile_units, Res.bind_def, Res.pure_def] at ok
    cases h : compile a syms p <;> simp only [h, Res.bind] at ok <;> try contradiction
    cases rest : compile_units a syms ps <;> simp only [rest] at ok <;> try contradiction
    cases ok
    exact .ncons_forall2 h (ih rest)

/-- The target link succeeds and returns exactly the code obtained by
    compiling the linked source. This holds for any nonempty unit list. -/
theorem compile_link (ok : compile_units a syms ps = .ok ts) (linked : link_list ps = some p) :
    ∃ tp, link_list ts = some tp ∧ compile a syms p = .ok tp :=
  link_list_match (translated a syms) (compile_units_match ok) linked

theorem separate_correct [ExternalCalls] (rel : Asm.Relocation)
    (ok : compile_units a syms ps = .ok ts) (linked : link_list ps = some p) :
    ∃ tp, link_list ts = some tp ∧
      Smallstep.ForwardSimulation (Linear.semantics (abi := ⟨a⟩) p) (Asm.semantics a rel tp) ∧
      Smallstep.BackwardSimulation (Linear.semantics (abi := ⟨a⟩) p) (Asm.semantics a rel tp) := by
  obtain ⟨tp, lt, tr⟩ := compile_link ok linked
  exact ⟨tp, lt, compile_forward rel tr, compile_backward rel tr⟩

theorem separate_execution [ExternalCalls] (rel : Asm.Relocation) {fuel : Nat} {n : Int32}
    (ok : compile_units a syms ps = .ok ts) (linked : link_list ps = some p)
    (run : Linear.run p fuel = some n) :
    ∃ tp, link_list ts = some tp ∧
      ∀ b, ProgramBehaves (Asm.semantics a rel tp) b ↔ b = .Terminates E0 n := by
  obtain ⟨tp, lt, tr⟩ := compile_link ok linked
  have checked : check a syms p fuel = some (tp, n) := by simp [check, tr, run]
  exact ⟨tp, lt, (check_correct rel checked).2.2⟩

end LCC.AArch64.LinearBackend
