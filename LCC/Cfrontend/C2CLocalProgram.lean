/-
  The actual driver conversion for a main function with automatic int
  locals, preceded by prototypes such as the Unblock debug declaration.
-/
import LCC.Cfrontend.C2CLocalFunction
import LCC.Cfrontend.C2CClosed

namespace LCC.Cfrontend.C2CProof.Direct
open Cparser Ctypes Csyntax Driver.FrontendHook

inductive LocalProgram : C.program → Prop where
  | unit {ids s} (stamp : Nat) (loc : C.location) : LocalBody ids s →
      LocalProgram (localUnit stamp loc ids s)
  | extern {g p} : prototype g → LocalProgram p → LocalProgram (g :: p)

variable {ids : List C.ident} {s : C.stmt} {stamp : Nat} {loc : C.location} {r : Int32}

/-- Csem resolves main to the converted local function with a valid
    initial memory. Q is the property established by the body proof. -/
def Installed (Q : Scope → Csyntax.statement → C.location → Prop) (tp : Csyntax.program) : Prop :=
  ∃ Γ u last m, Csem.initial_state tp (.Callstate (.Internal (localEntry Γ u)) [] .Kstop m) ∧
    Distinct Γ ∧ (Γ.map Prod.snd).Nodup ∧ Q Γ u last

theorem Installed.eval {tp : Csyntax.program} (h : Installed (fun Γ => LocalStmt Γ s) tp)
    (hv : CSemantics.evalProgram (localUnit stamp loc ids s) = some r) :
    evalTarget tp = some r := by
  obtain ⟨Γ, u, last, m, hm, hdist, hnodup, hb⟩ := h
  cases hm with
  | initial_state_intro _ _ _ hmem hsym hptr hty =>
    unfold evalTarget Cexec.do_initial_state
    simp only [hmem, bind, Option.bind_some, hsym, hptr, hty, ↓reduceIte]
    exact hb.entry_eval hv hdist hnodup _ _

variable {Q : Scope → Csyntax.statement → C.location → Prop}

theorem ConvertsBody.afterCleanup (h : ConvertsBody ids s Q)
    (stamp : Nat) (loc : C.location)
    (xs : C.program) (hp : xs.all prototype)
    (st : C2C.State) (hr : Ready st) (ha : Regular st.atoms)
    (d : Diagnostics.DiagState) (hd : d.num_errors = 0) :
    ∃ tp st', Direct.afterCleanup C2C.process_pragma (xs ++ localUnit stamp loc ids s) st d =
        .ok ((tp, st'), d) ∧ Installed Q tp := by
  let pgm := xs ++ localUnit stamp loc ids s
  let fd := localMain stamp ids s
  let env := C2C.translEnv Env.empty pgm
  have hc := composite_function env fd loc xs hp st d
  let st₀ := { st with currentLocation := loc, comp_env := PTree.empty composite }
  obtain ⟨acc, st₁, he, hf, hr₁, ha₁⟩ := prefix_conversion Regular
    (fun _ name h => h.intern name) env C2C.process_pragma (localUnit stamp loc ids s)
    xs hp [] (by simp [FunctionsOnly]) st₀ ⟨hr.name, hr.strings, hr.wstrings⟩ ha d
  let st₂ := { st₁ with currentLocation := loc }
  obtain ⟨Γ, u, last, id, st₃, hfd, _, hdist, hnodup, hb, hl, hflags, hs, hw⟩ :=
    h.convert stamp loc env st₂ d ha₁
  have hg : C2C.convertGlobdecls C2C.process_pragma env [] pgm st₀ d =
      .ok ((acc.reverse ++ [(id, .Gfun (.Internal (localEntry Γ u)))], st₃), d) := by
    unfold pgm
    rw [he]
    change (C2C.convertFundef loc env (localMain stamp ids s) >>= fun g =>
      C2C.convertGlobdecls C2C.process_pragma env (g :: acc) []) st₂ d = _
    rw [bind_ok hfd]
    simp only [C2C.convertGlobdecls, List.reverse_cons]
    rfl
  have hf' : FunctionsOnly acc.reverse := by
    intro i v; simpa only [List.mem_reverse] using hf i v
  obtain ⟨defs, p, st', hp', hfun, hdefs⟩ := assemble id (.Gfun (.Internal (localEntry Γ u)))
    st₃ d hd _ hf' hl (by rw [hflags]; exact hr₁.name)
    (hs.trans hr₁.strings) (hw.trans hr₁.wstrings)
  refine ⟨p, st', ?_, ?_⟩
  · unfold Direct.afterCleanup
    erw [bind_ok hc]
    change (C2C.convertGlobdecls C2C.process_pragma env [] pgm >>= finish) st₀ d = _
    rw [bind_ok hg]
    exact hp'
  · obtain ⟨m, hm⟩ := function_initial (f := localEntry Γ u) rfl hfun hdefs
    exact ⟨Γ, u, last, m, hm, hdist, hnodup, hb⟩

theorem ConvertsBody.convertProgram (h : ConvertsBody ids s Q)
    (stamp : Nat) (loc : C.location)
    (init : Env.Initial) (hi : (Env.initial_declarations init).all prototype)
    (events : List Unblock.DebugEvent) (st : C2C.State) (ha : Regular st.atoms)
    (hname : st.flags.main_function_name = "main") (d : Diagnostics.DiagState) :
    ∃ tp st', C2C.convertProgramWithDebugEvents init C2C.process_pragma
      events (localUnit stamp loc ids s) st d = .ok ((tp, st'), d.reset) ∧
      Installed Q tp := by
  obtain ⟨st₀, he, hf, ha₀⟩ := replay_state events st d
  let st₁ := { st₀ with
                reserved_registers := [], stringNum := 0, decl_atom := C2C.emptyAtoms,
                stringTable := {}, wstringTable := {} }
  obtain ⟨ys, st₂, hc, hy, hr, ha₂⟩ := cleanup_function (localMain stamp ids s) loc _ hi st₁
    ⟨by dsimp only [st₁]; rw [hf, hname], rfl, rfl⟩ d.reset
  have hreg : Regular st₂.atoms := by rw [ha₂]; exact ha₀.symm ▸ ha
  obtain ⟨tp, st', hafter, hv'⟩ := h.afterCleanup stamp loc ys hy st₂ hr hreg d.reset rfl
  refine ⟨tp, st', ?_, hv'⟩
  unfold C2C.convertProgramWithDebugEvents
  rw [bind_ok he]
  change (C2C.cleanupGlobals (Env.initial_declarations init ++ localUnit stamp loc ids s)
    >>= Direct.afterCleanup C2C.process_pragma) st₁ d.reset = _
  erw [bind_ok hc]
  exact hafter

theorem LocalBody.afterCleanup (h : LocalBody ids s)
    (hv : CSemantics.evalProgram (localUnit stamp loc ids s) = some r)
    (xs : C.program) (hp : xs.all prototype)
    (st : C2C.State) (hr : Ready st) (ha : Regular st.atoms)
    (d : Diagnostics.DiagState) (hd : d.num_errors = 0) :
    ∃ tp st', Direct.afterCleanup C2C.process_pragma (xs ++ localUnit stamp loc ids s) st d =
        .ok ((tp, st'), d) ∧ evalTarget tp = some r := by
  obtain ⟨tp, st', hc, he⟩ := h.converts.afterCleanup stamp loc xs hp st hr ha d hd
  exact ⟨tp, st', hc, he.eval hv⟩

theorem LocalBody.convertProgram (h : LocalBody ids s)
    (hv : CSemantics.evalProgram (localUnit stamp loc ids s) = some r)
    (init : Env.Initial) (hi : (Env.initial_declarations init).all prototype)
    (events : List Unblock.DebugEvent) (st : C2C.State) (ha : Regular st.atoms)
    (hname : st.flags.main_function_name = "main") (d : Diagnostics.DiagState) :
    ∃ tp st', C2C.convertProgramWithDebugEvents init C2C.process_pragma
      events (localUnit stamp loc ids s) st d = .ok ((tp, st'), d.reset) ∧
      evalTarget tp = some r := by
  obtain ⟨tp, st', hc, he⟩ := h.converts.convertProgram stamp loc init hi events st ha hname d
  exact ⟨tp, st', hc, he.eval hv⟩

theorem LocalProgram.convert {p : C.program} (h : LocalProgram p)
    (hv : CSemantics.evalProgram p = some r)
    (init : Env.Initial) (hi : (Env.initial_declarations init).all prototype)
    (events : List Unblock.DebugEvent) (st : C2C.State) (ha : Regular st.atoms)
    (hname : st.flags.main_function_name = "main") (d : Diagnostics.DiagState) :
    ∃ tp st', C2C.convertProgramWithDebugEvents init C2C.process_pragma
      events p st d = .ok ((tp, st'), d.reset) ∧ evalTarget tp = some r := by
  induction h generalizing init with
  | unit _ _ hb => exact hb.convertProgram hv init hi events st ha hname d
  | @extern g xs hg _ ih =>
    rw [convert_cons]
    exact ih (skip_prototype hg hv) (extend init g) (by
      simp [extend, Env.initial_declarations, hg,
        show init.decls.reverse.all prototype = true from hi])

/-- Source grammar and successful source evaluation suffice to show
    actual translation success and unique Csem behavior. The driver's
    empty initial atom table satisfies Regular.empty. -/
theorem convertLocalProgram_correct [ExternalCalls] {p : C.program}
    (h : LocalProgram p) (hv : CSemantics.evalProgram p = some r)
    (events : List Unblock.DebugEvent) (st : C2C.State) (ha : Regular st.atoms)
    (hname : st.flags.main_function_name = "main") (d : Diagnostics.DiagState) :
    ∃ tp st', C2C.convertProgramWithDebugEvents initialEnvironment.1 C2C.process_pragma
        events p st d = .ok ((tp, st'), d.reset) ∧
      ∀ beh, ProgramBehaves (Csem.semantics tp) beh ↔ beh = .Terminates E0 r := by
  obtain ⟨tp, st', hc, he⟩ := h.convert hv _ driver_prototypes events st ha hname d
  exact ⟨tp, st', hc, evalTarget_sound he⟩

theorem validate_local {p : C.program} {tp : Csyntax.program}
    {events : List Unblock.DebugEvent} {st st' : C2C.State} {d d' : Diagnostics.DiagState}
    (h : LocalProgram p) (hv : CSemantics.evalProgram p = some r)
    (ha : Regular st.atoms) (hname : st.flags.main_function_name = "main")
    (hc : C2C.convertProgramWithDebugEvents initialEnvironment.1 C2C.process_pragma
      events p st d = .ok ((tp, st'), d')) : validate p tp = some r := by
  obtain ⟨q, t, he, heval⟩ := h.convert hv _ driver_prototypes events st ha hname d
  cases he.symm.trans hc
  exact validate_iff.mpr ⟨hv, heval⟩

end LCC.Cfrontend.C2CProof.Direct
