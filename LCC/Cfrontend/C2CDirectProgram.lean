/-
  Direct whole-program theorem for a single closed int main. The actual
  program converter still inserts its runtime declarations. They must not
  displace the entry point or introduce global-variable initialization.
-/
import LCC.Cfrontend.C2CDirectStmt
import Std.Data.HashMap.Lemmas

namespace LCC.Cfrontend.C2CProof.Direct
open Ctypes Csyntax Cparser

private def start (loc : C.location) : C2C.State :=
  { currentLocation := loc }

private def closeProgram (gl : List (Ident × C2C.globdef)) : C2C.C2CM Csyntax.program := do
  modify fun st => { st with comp_env := PTree.empty composite }
  let main ← C2C.intern_string (← C2C.getFlags).main_function_name
  let publics := C2C.public_globals (← get).decl_atom gl
  C2C.debug_set_struct_ofs (PTree.empty composite) []
  Diagnostics.check_errors
  pure { prog_defs := gl, prog_main := main, prog_public := publics,
         prog_types := [], prog_comp_env := PTree.empty composite,
         prog_comp_env_eq := rfl }

def finish (gl : List (Ident × C2C.globdef)) : C2C.C2CM Csyntax.program := do
  let gl2 ← C2C.globals_for_strings gl
  let gl3 ← C2C.add_helper_functions gl2
  closeProgram gl3

private theorem cleanup (stamp : Nat) (loc : C.location) (s : C.stmt) :
    C2C.cleanupGlobals (unit stamp loc s) {} {} =
      .ok ((unit stamp loc s, start loc), {}) := by
  simp [C2C.cleanupGlobals, unit, start]
  rfl

/- The continuation of cleanup in convertProgramCore, exposed by the
    definitional equality below for rewriting through the private worker. -/
open C2C in
def afterCleanup (hook : PragmaHook) (p : C.program) : C2CM Csyntax.program := do
  let env := translEnv Env.empty p
  let typs ← convertCompositedefs env [] p
  match build_composite_env typs with
  | .error msg =>
      fatal_error s!"incorrect struct or union definition: {← string_of_errmsg msg}"
  | .ok ce =>
      modify fun st => { st with comp_env := ce }
      let gl1 ← convertGlobdecls hook env [] p
      let gl2 ← globals_for_strings gl1
      let gl3 ← add_helper_functions gl2
      modify fun st => { st with comp_env := PTree.empty composite }
      let main ← intern_string (← getFlags).main_function_name
      let publics := public_globals (← get).decl_atom gl3
      -- `Ctypes.program` carries the proof that `prog_comp_env` is built
      -- from `prog_types`, so the record is built by `make_program`
      -- (which recomputes `build_composite_env typs = OK ce`).
      match make_program typs gl3 publics main with
      | .error msg =>
          fatal_error s!"incorrect struct or union definition: {← string_of_errmsg msg}"
      | .ok p' =>
          debug_set_struct_ofs ce typs
          Diagnostics.check_errors
          pure p'

private theorem prepare (stamp : Nat) (loc : C.location) (s : C.stmt) (hook : C2C.PragmaHook) :
    C2C.convertProgram {} hook (unit stamp loc s) {} {} =
      (C2C.convertGlobdecls hook Env.empty [] (unit stamp loc s) >>= finish) (start loc) {} := by
  change (C2C.cleanupGlobals (unit stamp loc s) >>= afterCleanup hook) {} {} = _
  simp only [bind, StateT.bind, Except.bind, cleanup]
  rfl

private theorem run_decl (stamp : Nat) (loc : C.location) (s : C.stmt) (hook : C2C.PragmaHook) :
    C2C.convertGlobdecls hook Env.empty [] (unit stamp loc s) (start loc) {} =
      ((do let g ← C2C.convertFundef loc Env.empty (main stamp s)
           pure [g]) : C2C.C2CM _) (start loc) {} := by
  rfl

private theorem fold_empty {α β δ : Type} (n : Nat) (f : δ → α → β → δ) (z : δ) :
    OCamlHashtbl.fold f z (OCamlHashtbl.create n) = z := by
  unfold OCamlHashtbl.fold
  rw [← Array.foldl_toList]
  simp only [OCamlHashtbl.create, Array.toList_replicate]
  generalize OCamlHashtbl.power2Above 16 n = k
  induction k <;> simp_all [List.replicate_succ]

private theorem foldM_empty {α β δ : Type} (n : Nat) (f : δ → α → β → C2C.C2CM δ) (z : δ) :
    OCamlHashtbl.foldM f z (OCamlHashtbl.create n) = pure z := by
  unfold OCamlHashtbl.foldM
  rw [← Array.foldlM_toList]
  simp only [OCamlHashtbl.create, Array.toList_replicate]
  generalize OCamlHashtbl.power2Above 16 n = k
  induction k <;> simp_all [List.replicate_succ]

private theorem strings_empty (gl : List (Ident × C2C.globdef)) (st : C2C.State)
    (d : Diagnostics.DiagState)
    (hs : st.stringTable = {}) (hw : st.wstringTable = {}) :
    ∃ st', C2C.globals_for_strings gl st d = .ok ((gl, st'), d) ∧
      st'.atoms = st.atoms ∧ st'.flags = st.flags := by
  unfold C2C.globals_for_strings
  simp only [StateT.bind, bind, StateT.get, get, getThe, MonadStateOf.get, StateT.pure, pure,
    Except.bind, Except.pure, hs, hw, Std.HashMap.toList_empty, C2C.Proof.ordered_empty,
    fold_empty, foldM_empty, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]
  simp

theorem intern_lookup (t : Atoms.Table) (s : String) :
    Atoms.lookup (Atoms.intern_string t s).2 s = some (Atoms.intern_string t s).1 := by
  unfold Atoms.intern_string Atoms.lookup
  split <;> simp_all

private theorem intern_preserve {t : Atoms.Table} {id : Ident} {s : String}
    (h : Atoms.lookup t s = some id) (name : String) :
    Atoms.lookup (Atoms.intern_string t name).2 s = some id := by
  unfold Atoms.intern_string Atoms.lookup
  unfold Atoms.lookup at h
  split
  · exact h
  next hn =>
    have ne : name ≠ s := by intro heq; subst name; simp [h] at hn
    simp [Std.HashMap.getElem?_insert, ne, h]

private abbrev Helper := String × Ctypes.type × List Ctypes.type

private theorem helper_decl (name : String) (ty : Ctypes.type) (args : List Ctypes.type)
    (st : C2C.State) (d : Diagnostics.DiagState) :
    ∃ id fd, C2C.helper_function_declaration (name, ty, args) st d =
      .ok (((id, .Gfun fd), { st with atoms := (Atoms.intern_string st.atoms name).2 }), d) := by
  exact ⟨_, _, rfl⟩

private theorem helpers (xs : List Helper) (st : C2C.State) (id : Ident)
    (d : Diagnostics.DiagState) (hmain : Atoms.lookup st.atoms "main" = some id) :
    ∃ defs st', (xs.mapM C2C.helper_function_declaration : C2C.C2CM _) st d =
        .ok ((defs, st'), d) ∧
      FunctionsOnly defs ∧ Atoms.lookup st'.atoms "main" = some id ∧ st'.flags = st.flags := by
  induction xs generalizing st with
  | nil =>
    refine ⟨[], st, rfl, ?_, hmain, rfl⟩
    simp [FunctionsOnly]
  | cons item xs ih =>
    obtain ⟨name, ty, args⟩ := item
    obtain ⟨a, f, hd⟩ := helper_decl name ty args st d
    obtain ⟨defs, st', htail, hf, hl, hflags⟩ :=
      ih { st with atoms := (Atoms.intern_string st.atoms name).2 } (intern_preserve hmain name)
    refine ⟨(a, .Gfun f) :: defs, st', ?_, ?_, hl, hflags⟩
    · rw [List.mapM_cons]
      simp only [bind, StateT.bind, Except.bind, hd, htail]
      rfl
    · intro x v hx
      simp at hx
      exact hf x v hx

private theorem add_helpers (gl : List (Ident × C2C.globdef)) (st : C2C.State) (id : Ident)
    (d : Diagnostics.DiagState) (hmain : Atoms.lookup st.atoms "main" = some id) :
    ∃ defs st', C2C.add_helper_functions gl st d = .ok ((defs ++ gl, st'), d) ∧
      FunctionsOnly defs ∧ Atoms.lookup st'.atoms "main" = some id ∧ st'.flags = st.flags := by
  obtain ⟨defs, st', h, hf, hl, hflags⟩ := helpers C2C.helper_functions st id d hmain
  refine ⟨defs, st', ?_, hf, hl, hflags⟩
  simp only [C2C.add_helper_functions, bind, StateT.bind, Except.bind, h]
  rfl

theorem bind_ok {α β : Type} {x : C2C.C2CM α} {st st' : C2C.State}
    {a : α} {d d' : Diagnostics.DiagState} (h : x st d = .ok ((a, st'), d'))
    (k : α → C2C.C2CM β) : (x >>= k) st d = k a st' d' := by
  simp only [bind, StateT.bind, Except.bind, h]

private theorem close_eq (gl : List (Ident × C2C.globdef)) (st : C2C.State) (id : Ident)
    (d : Diagnostics.DiagState) (hd : d.num_errors = 0)
    (hname : st.flags.main_function_name = "main") (hi : Atoms.intern_string st.atoms "main" = (id, st.atoms)) :
    closeProgram gl st d =
      .ok (({ prog_defs := gl, prog_main := id, prog_public := C2C.public_globals st.decl_atom gl,
               prog_types := [], prog_comp_env := PTree.empty composite, prog_comp_env_eq := rfl },
        { st with comp_env := PTree.empty composite }), d) := by
  cases d
  dsimp only at hd
  subst_vars
  cases hg : st.flags.option_g <;> simp only [closeProgram, bind, StateT.bind, Except.bind,
    C2C.intern_string, C2C.getFlags, StateT.get, get, getThe, MonadStateOf.get,
    StateT.set, set, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    pure, StateT.pure, Except.pure, hname, hi, C2C.debug_set_struct_ofs, hg]
  all_goals rfl

theorem assemble (id : Ident) (gd : C2C.globdef) (st : C2C.State)
    (d : Diagnostics.DiagState) (hd : d.num_errors = 0)
    (pre : List (Ident × C2C.globdef)) (hpre : FunctionsOnly pre)
    (hmain : Atoms.lookup st.atoms "main" = some id)
    (hflags : st.flags.main_function_name = "main")
    (hs : st.stringTable = {}) (hw : st.wstringTable = {}) :
    ∃ defs p st', finish (pre ++ [(id, gd)]) st d = .ok ((p, st'), d) ∧
      FunctionsOnly defs ∧ p.prog_defs = defs ++ [(p.prog_main, gd)] := by
  obtain ⟨st₁, hstr, ha, hf⟩ := strings_empty (pre ++ [(id, gd)]) st d hs hw
  obtain ⟨defs, st₂, hdefs, hfun, hlookup, hflags₂⟩ :=
    add_helpers (pre ++ [(id, gd)]) st₁ id d (by rw [ha]; exact hmain)
  have hfl : st₂.flags.main_function_name = "main" := by rw [hflags₂, hf]; exact hflags
  have hi : Atoms.intern_string st₂.atoms "main" = (id, st₂.atoms) := by
    unfold Atoms.lookup at hlookup
    simp [Atoms.intern_string, hlookup]
  let st' := { st₂ with comp_env := PTree.empty composite }
  let gl := defs ++ (pre ++ [(id, gd)])
  let p : Csyntax.program :=
    { prog_defs := gl, prog_main := id, prog_public := C2C.public_globals st₂.decl_atom gl,
      prog_types := [], prog_comp_env := PTree.empty composite, prog_comp_env_eq := rfl }
  refine ⟨defs ++ pre, p, st', ?_, ?_, by simp only [List.append_assoc]; rfl⟩
  · unfold finish
    rw [bind_ok hstr, bind_ok hdefs]
    exact close_eq gl st₂ id d hd hfl hi
  · intro x v
    simp [hfun x v, hpre x v]

/-- The public converter really installs the expected body as main, after
    a functions-only prefix of runtime declarations. No success assumption
    on a conversion or checker is needed for these units. -/
theorem convertProgram_shape {s : C.stmt} {u : statement} {last : C.location}
    (h : StmtCorrect s u last) (stamp : Nat) (loc : C.location) (hook : C2C.PragmaHook) :
    ∃ p st defs, C2C.convertProgram {} hook (unit stamp loc s) {} {} = .ok ((p, st), {}) ∧
      FunctionsOnly defs ∧ p.prog_defs = defs ++ [(p.prog_main, .Gfun (.Internal (entry u)))] := by
  obtain ⟨st, hc, ha, hf, hs, hw⟩ := h.convertMain stamp loc Env.empty (start loc) {}
  obtain ⟨defs, p, st', hp, hfun, hd⟩ := assemble (Atoms.intern_string (start loc).atoms "main").1
    (.Gfun (.Internal (entry u))) st {} rfl [] (by simp [FunctionsOnly])
      (by rw [ha]; exact intern_lookup _ _) (by rw [hf]; rfl) hs hw
  refine ⟨p, st', defs, ?_, hfun, hd⟩
  rw [prepare]
  simp only [bind, StateT.bind, Except.bind, run_decl, hc, pure, StateT.pure, Except.pure]
  exact hp

/-- Direct whole-program preservation for a singleton int main with no
    preloaded declarations, no locals and closed expressions. -/
theorem convertProgram_correct [ExternalCalls] {s : C.stmt} {stamp : Nat}
    {loc : C.location} {r : Int32} (h : ClosedStmt s)
    (hv : CSemantics.evalProgram (unit stamp loc s) = some r) (hook : C2C.PragmaHook) :
    ∃ p st, C2C.convertProgram {} hook (unit stamp loc s) {} {} = .ok ((p, st), {}) ∧
      ∀ beh, ProgramBehaves (Csem.semantics p) beh ↔ beh = .Terminates E0 r := by
  obtain ⟨u, last, hu⟩ := h.correct
  obtain ⟨p, st, defs, hc, hf, hd⟩ := convertProgram_shape hu stamp loc hook
  obtain ⟨m, hm⟩ := entry_initial hf hd
  exact ⟨p, st, hc, Exits.program hm (hu.entry_exits (unit_eval.mp hv) _ m)⟩

/-- The validator is complete on this grammar, including the call to
    the debug-aware production entry point with an empty event stream. -/
theorem checkedConvert_complete {s : C.stmt} {stamp : Nat} {loc : C.location} {r : Int32}
    (h : ClosedStmt s) (hv : CSemantics.evalProgram (unit stamp loc s) = some r) :
    ∃ p st, checkedConvert {} [] (unit stamp loc s) {} {} = some (p, st, {}, r) := by
  obtain ⟨u, last, hu⟩ := h.correct
  obtain ⟨p, st, defs, hc, hf, hd⟩ := convertProgram_shape hu stamp loc C2C.process_pragma
  obtain ⟨m, hm⟩ := entry_initial hf hd
  refine ⟨p, st, checkedConvert_iff.mpr ⟨hc, validate_iff.mpr ⟨hv, ?_⟩⟩⟩
  cases hm with
  | initial_state_intro _ _ _ hmem hs hp ht =>
    unfold evalTarget Cexec.do_initial_state
    simp only [hmem, bind, Option.bind_some, hs, hp, ht, ↓reduceIte]
    exact hu.entry_eval (unit_eval.mp hv) _ m

end LCC.Cfrontend.C2CProof.Direct
