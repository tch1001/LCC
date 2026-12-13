/-
  Decidable source grammar for the direct whole-program result. A nonempty
  prototype prefix includes the mandatory debug declaration from Unblock.
-/
import LCC.Cfrontend.C2CDriver

namespace LCC.Cfrontend.C2CProof.Direct
open Cparser Driver.FrontendHook

def closedInt : C.exp → Bool
  | .mk (.EConst (.CInt _ .IInt _)) (.TInt .IInt []) => true
  | .mk (.EUnop .Oplus a) (.TInt .IInt [])
  | .mk (.EUnop .Ominus a) (.TInt .IInt [])
  | .mk (.EUnop .Onot a) (.TInt .IInt [])
  | .mk (.EUnop .Olognot a) (.TInt .IInt [])
  | .mk (.ECast (.TInt .IInt []) a) (.TInt .IInt []) => closedInt a
  | .mk (.EBinop op a b (.TInt .IInt [])) (.TInt .IInt []) =>
      (op == .Ocomma || op == .Ologand || op == .Ologor || (C2C.convertBinaryOp op).isSome)
        && closedInt a && closedInt b
  | .mk (.EConditional a b c) (.TInt .IInt []) => closedInt a && closedInt b && closedInt c
  | _ => false

theorem closedInt_sound {a : C.exp} (h : closedInt a) : ClosedInt a := by
  fun_induction closedInt a
  · exact .literal _ _
  · rename_i ih; exact .plus (ih h)
  · rename_i ih; exact .unary .neg (ih h)
  · rename_i ih; exact .unary .bitnot (ih h)
  · rename_i ih; exact .unary .lognot (ih h)
  · rename_i ih; exact .cast (ih h)
  · rename_i op a b ih₁ ih₂
    simp only [Bool.and_eq_true] at h
    have ha := ih₁ h.1.2
    have hb := ih₂ h.2
    have ho := h.1.1
    cases he : C2C.convertBinaryOp op with
    | some op' => exact .binary he ha hb
    | none =>
      rw [he] at ho
      cases op <;> first | contradiction | exact .comma ha hb | exact .logand ha hb | exact .logor ha hb
  · rename_i ih₁ ih₂ ih₃
    simp only [Bool.and_eq_true] at h
    exact .cond (ih₁ h.1.1) (ih₂ h.1.2) (ih₃ h.2)
  · contradiction

def closedStmt : C.stmt → Bool
  | .mk .Sskip _ => true
  | .mk (.Sdo a) _ | .mk (.Sreturn (some a)) _ => closedInt a
  | .mk (.Sseq s t) _ => closedStmt s && closedStmt t
  | .mk (.Sif a s t) _ => closedInt a && closedStmt s && closedStmt t
  | _ => false

theorem closedStmt_sound {s : C.stmt} (h : closedStmt s) : ClosedStmt s := by
  fun_induction closedStmt s
  · exact .skip _
  · exact .discard _ (closedInt_sound h)
  · exact .ret _ (closedInt_sound h)
  · rename_i ih₁ ih₂
    simp only [Bool.and_eq_true] at h
    exact .seq _ (ih₁ h.1) (ih₂ h.2)
  · rename_i ih₁ ih₂
    simp only [Bool.and_eq_true] at h
    exact .branch _ (closedInt_sound h.1.1) (ih₁ h.1.2) (ih₂ h.2)
  · contradiction

/-- Source-only syntactic test. The translated program and both evaluation
    results are absent. The grammar permits prototypes before main. -/
def closedProgram : C.program → Bool
  | [⟨.Gfundef ⟨.Storage_default, false, ⟨"main", _⟩, [], .TInt .IInt [], [], false, [], s⟩, _⟩] =>
      closedStmt s
  | g :: xs => prototype g && closedProgram xs
  | [] => false

private theorem skip_prototype {g : C.globdecl} {xs : C.program} {r : Int32} (hg : prototype g)
    (hv : CSemantics.evalProgram (g :: xs) = some r) : CSemantics.evalProgram xs = some r := by
  rcases prototype_cases hg with ⟨_, _, _, rfl⟩ | ⟨name, _, _, _, _, _, rfl, _⟩
  · contradiction
  · unfold CSemantics.evalProgram at hv
    rw [CSemantics.findMain] at hv
    split at hv
    · contradiction
    · exact hv

private def extend (init : Env.Initial) (g : C.globdecl) : Env.Initial :=
  { init with decls := g :: init.decls }

/-- Moving an initial declaration to Env.Initial leaves the exact
    conversion action unchanged, including debug state and diagnostics. -/
private theorem convert_cons (init : Env.Initial) (g : C.globdecl) (xs : C.program)
    (events : List Unblock.DebugEvent) :
    C2C.convertProgramWithDebugEvents init C2C.process_pragma events (g :: xs) =
      C2C.convertProgramWithDebugEvents (extend init g) C2C.process_pragma events xs := by
  have he : Env.initial_declarations init ++ g :: xs =
      Env.initial_declarations (extend init g) ++ xs := by
    simp [Env.initial_declarations, extend]
  let run := fun ys => (do
    C2C.DebugCallbacks.replayUnblockEvents events
    Diagnostics.reset
    C2C.resetPragmaReservations
    modify fun (st : C2C.State) =>
      { st with stringNum := 0, decl_atom := C2C.emptyAtoms,
                stringTable := {}, wstringTable := {} }
    let q ← C2C.cleanupGlobals ys
    afterCleanup C2C.process_pragma q : C2C.C2CM _)
  exact congrArg run he

theorem convertClosed (init : Env.Initial) (hi : (Env.initial_declarations init).all prototype)
    (p : C.program) (hp : closedProgram p) {r : Int32}
    (hv : CSemantics.evalProgram p = some r) (events : List Unblock.DebugEvent)
    (st : C2C.State) (hname : st.flags.main_function_name = "main") (d : Diagnostics.DiagState) :
    ∃ tp st', C2C.convertProgramWithDebugEvents init C2C.process_pragma events p st d =
        .ok ((tp, st'), d.reset) ∧ evalTarget tp = some r := by
  fun_induction closedProgram p generalizing init
  · rename_i stamp s loc
    obtain ⟨u, last, hu⟩ := (closedStmt_sound hp).correct
    obtain ⟨tp, st', defs, hc, hf, hd⟩ := convertWithPreload hu init hi
      C2C.process_pragma events stamp loc st hname d
    obtain ⟨m, hm⟩ := entry_initial hf hd
    refine ⟨tp, st', hc, ?_⟩
    cases hm with
    | initial_state_intro _ _ _ hmem hs hf ht =>
      unfold evalTarget Cexec.do_initial_state
      simp only [hmem, bind, Option.bind_some, hs, hf, ht, ↓reduceIte]
      exact hu.entry_eval (unit_eval.mp hv) _ m
  · rename_i g xs _ ih
    simp only [Bool.and_eq_true] at hp
    rw [convert_cons]
    exact ih (extend init g) (by simp [extend, Env.initial_declarations, hp.1,
      show init.decls.reverse.all prototype = true from hi]) hp.2 (skip_prototype hp.1 hv)
  · contradiction

/-- Direct theorem for the debug-aware converter on the syntactic
    fragment tested by closedProgram, with an arbitrary diagnostic state. -/
theorem convertClosed_correct [ExternalCalls] {p : C.program} {r : Int32}
    (hp : closedProgram p) (hv : CSemantics.evalProgram p = some r)
    (events : List Unblock.DebugEvent) (st : C2C.State)
    (hname : st.flags.main_function_name = "main") (d : Diagnostics.DiagState) :
    ∃ tp st', C2C.convertProgramWithDebugEvents initialEnvironment.1 C2C.process_pragma
        events p st d = .ok ((tp, st'), d.reset) ∧
      ∀ beh, ProgramBehaves (Csem.semantics tp) beh ↔ beh = .Terminates E0 r := by
  obtain ⟨tp, st', hc, he⟩ := convertClosed _ driver_prototypes p hp hv events st hname d
  exact ⟨tp, st', hc, evalTarget_sound he⟩

/-- A production trace requires only the source-side grammar and defined
    return value to infer acceptance of the converted target. -/
theorem validate_closed {p : C.program} {r : Int32} {tp : Csyntax.program}
    {events : List Unblock.DebugEvent} {st st' : C2C.State} {d d' : Diagnostics.DiagState}
    (hp : closedProgram p) (hv : CSemantics.evalProgram p = some r)
    (hname : st.flags.main_function_name = "main")
    (hc : C2C.convertProgramWithDebugEvents initialEnvironment.1 C2C.process_pragma
      events p st d = .ok ((tp, st'), d')) : validate p tp = some r := by
  obtain ⟨q, t, he, heval⟩ := convertClosed _ driver_prototypes p hp hv events st hname d
  cases he.symm.trans hc
  exact validate_iff.mpr ⟨hv, heval⟩

end LCC.Cfrontend.C2CProof.Direct
