/-
  LCC — Lean C Compiler
  The actual pre-Cleanup input of Elab.elab_file includes implicit
  static __func__ arrays, even in the closed signed-int fragment.
-/
import LCC.Cparser.CleanupSemantics

namespace LCC.Cparser.Cleanup
open CSemantics

private def intLiteral : C.init → Bool
  | .Init_single ⟨.EConst (.CInt _ .IInt ""), .TInt .IInt []⟩ => true
  | _ => false

/-- Recognize only a static, read-only array with the compiler's name and a
    full initializer of integer literals. No effectful initializer qualifies. -/
def funcArray (g : C.globdecl) : Option C.ident :=
  match g.gdesc with
  | .Gdecl ⟨.Storage_static, id, .TArray (.TInt .IChar [.AConst]) (some n) [],
             some (.Init_array xs)⟩ =>
    if id.name == "__func__" && n == Int.ofNat xs.length && xs.all intLiteral then
      some id
    else none
  | _ => none

theorem funcArray_elab (s : String) (k : Nat) (loc : C.location) :
    let (ty, init) := Elab.__func__type_and_init s
    let id : C.ident := ⟨"__func__", k⟩
    funcArray ⟨.Gdecl ⟨.Storage_static, id, ty, some init⟩, loc⟩ = some id := by
  simp [Elab.__func__type_and_init, Elab.init_char_array_string, funcArray,
    intLiteral, Cutil.intconst, List.all_map]
  rw [String.length_toList]
  split <;> omega

/-- Project the raw reverse-order buffer into the domain of evalProgram.
    Other static objects stay in the projection and cause rejection. -/
def scalarBuffer (p : C.program) : C.program :=
  p.reverse.filter (fun g => (funcArray g).isNone)

def arraysUnused (p : C.program) : Bool :=
  p.all fun g =>
    match funcArray g with
    | some id => !idMem id (references p)
    | none => true

private theorem funcArray_keep {g : C.globdecl} {id : C.ident}
    (ha : funcArray g = some id) (r : IdSet) : keepGlobdecl r g = idMem id r := by
  unfold funcArray at ha
  split at ha
  · rename_i hd
    split at ha
    · injection ha with he
      subst id
      simp [keepGlobdecl, hd, visibleDecl]
    · contradiction
  · contradiction

/-- Reachability is a separate, executable obligation. It suffices that
    Cleanup did not collect a reference to any of the implicit arrays. -/
theorem program_scalarBuffer (p : C.program) (hu : arraysUnused p) :
    program p = (scalarBuffer p).filter (keepGlobdecl (references p)) := by
  rw [program_eq, scalarBuffer, List.filter_filter]
  apply List.filter_congr
  intro g hg
  have hi := List.all_eq_true.mp hu g (List.mem_reverse.mp hg)
  cases ha : funcArray g with
  | none => simp
  | some id =>
    simp [ha] at hi
    simp [funcArray_keep ha, hi]

theorem scalarBuffer_preserved (p : C.program) (hu : arraysUnused p)
    {v : Int32} (h : evalProgram (scalarBuffer p) = some v) :
    evalProgram (program p) = some v := by
  rw [program_scalarBuffer p hu]
  exact evalProgram_filter _ _ h

/-- Instrument elab_file to return the buffer just before filtering.
    The same removal events and semantic checks run on the cleaned tree. -/
def bufferFile (prog : List definition) : Elab.ElabM C.program := do
  Elab.reset
  let env := Env.initial (← getThe Elab.ElabState).initial
  let mut env := env
  for d in prog do
    env := (← Elab.elab_definition false false false env d).2
  let raw := (← getThe Elab.ElabState).top_declarations
  let result := programWithEvents raw
  modifyThe Elab.ElabState fun s =>
    { s with
      cleanupRemovalEvents := result.removalEvents
      top_declarations := [] }
  let p := result.cleanedProgram
  let state ← getThe Elab.ElabState
  let cfg : Checks.CheckConfig :=
    { initialEnv := Env.initial state.initial
      attributeRegistry := state.attributeRegistry }
  Checks.unused_variables p cfg
  Checks.unknown_attrs_program p cfg
  Checks.non_linear_conditional p cfg
  return raw

/-- Extensional equality of actions, including aborts and diagnostic state. -/
theorem bufferFile_erase (prog : List definition) :
    program <$> bufferFile prog = Elab.elab_file prog := by
  unfold bufferFile Elab.elab_file Elab.elaborated_program
  simp only [map_bind, map_pure, bind_assoc, pure_bind]
  rfl

/-- Recover the actual pre-Cleanup buffer from an ordinary successful run.
    Clients need no extra premise about the instrumented elaborator. -/
theorem elab_file_buffer (prog : List definition) (es es' : Elab.ElabState)
    (ds ds' : Diagnostics.DiagState) (p : C.program)
    (he : Elab.elab_file prog es ds = .ok ((p, es'), ds')) :
    ∃ raw, bufferFile prog es ds = .ok ((raw, es'), ds') ∧ p = program raw ∧
      (arraysUnused raw → ∀ v, evalProgram (scalarBuffer raw) = some v →
        evalProgram p = some v) := by
  rw [← bufferFile_erase] at he
  change Except.map (fun r => ((program r.1.1, r.1.2), r.2)) (bufferFile prog es ds) = _ at he
  cases hb : bufferFile prog es ds with
  | error _ => rw [hb] at he; contradiction
  | ok result =>
    rcases result with ⟨⟨raw, final⟩, diagnostics⟩
    rw [hb] at he
    change Except.ok ((program raw, final), diagnostics) = _ at he
    cases he
    exact ⟨raw, rfl, rfl, fun hu _ => scalarBuffer_preserved raw hu⟩

theorem elab_file_preserved (prog : List definition) (es es' : Elab.ElabState)
    (ds ds' : Diagnostics.DiagState) (raw : C.program)
    (hb : bufferFile prog es ds = .ok ((raw, es'), ds'))
    (hu : arraysUnused raw) {v : Int32} (hv : evalProgram (scalarBuffer raw) = some v) :
    Elab.elab_file prog es ds = .ok ((program raw, es'), ds') ∧
    evalProgram (program raw) = some v := by
  refine ⟨?_, scalarBuffer_preserved _ hu hv⟩
  rw [← bufferFile_erase]
  change Except.map (fun r => ((program r.1.1, r.1.2), r.2)) (bufferFile prog es ds) = _
  rw [hb]
  rfl

end LCC.Cparser.Cleanup
