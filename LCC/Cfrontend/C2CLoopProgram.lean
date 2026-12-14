/-
  Source recognition and whole-program execution of finite structured
  loops. The real translator must install the proved body in main.
-/
import LCC.Cfrontend.C2CLoopFor
import LCC.Cfrontend.C2CLocalCheck

namespace LCC.Cfrontend.C2CProof.Direct.Loops
open Cparser CSemantics.Loops Ctypes Csyntax

def loopStmt (ids : List C.ident) : C.stmt → Bool
  | .mk .Sskip _ | .mk .Sbreak _ | .mk .Scontinue _ => true
  | .mk (.Sdo a) _ => localEffect ids a
  | .mk (.Sreturn (some a)) _ => localInt ids a
  | .mk (.Sswitch a body) _ => localInt ids a && localSwitch ids body
  | .mk (.Sseq s t) _ => loopStmt ids s && loopStmt ids t
  | .mk (.Sif a s t) _ => localInt ids a && loopStmt ids s && loopStmt ids t
  | .mk (.Swhile a s) _ | .mk (.Sdowhile s a) _ => localInt ids a && loopStmt ids s
  | .mk (.Sfor i a j s) _ =>
      localStmt ids i && localInt ids a && localStmt ids j && loopStmt ids s
  | _ => false

variable {ids : List C.ident} {Γ : Scope} {s : C.stmt} {stamp : Nat} {loc : C.location}
  {r : Int32} {n : Nat}

theorem loopStmt_sound (he : Γ.map Prod.fst = ids) (h : loopStmt ids s) :
    ∃ u last, Compiled Γ s u last := by
  fun_induction loopStmt ids s
  · exact ⟨_, _, .ofLocal (.skip _) (fun _ _ => rfl)⟩
  · exact ⟨_, _, .stop _⟩
  · exact ⟨_, _, .cont _⟩
  · rename_i a loc
    obtain ⟨_, _, hu⟩ := (localEffect_sound he h loc).correct
    exact ⟨_, _, .ofLocal hu (fun _ _ => rfl)⟩
  · obtain ⟨_, hx⟩ := (localInt_sound he h).correct
    exact ⟨_, _, .ofLocal (.ret _ hx) (fun _ _ => rfl)⟩
  · simp only [Bool.and_eq_true] at h
    obtain ⟨_, hx⟩ := (localInt_sound he h.1).correct
    obtain ⟨_, _, _, hb⟩ := (localSwitch_sound he h.2).correct
    exact ⟨_, _, .ofLocal (.switch _ (localInt_sound he h.1) hx hb) (fun _ _ => rfl)⟩
  · rename_i ih₁ ih₂
    simp only [Bool.and_eq_true] at h
    obtain ⟨_, _, hs⟩ := ih₁ h.1
    obtain ⟨_, _, ht⟩ := ih₂ h.2
    exact ⟨_, _, .seq _ hs ht⟩
  · rename_i ih₁ ih₂
    simp only [Bool.and_eq_true] at h
    obtain ⟨_, hx⟩ := (localInt_sound he h.1.1).correct
    obtain ⟨_, _, hs⟩ := ih₁ h.1.2
    obtain ⟨_, _, ht⟩ := ih₂ h.2
    exact ⟨_, _, .branch _ hx hs ht⟩
  · rename_i ih
    simp only [Bool.and_eq_true] at h
    obtain ⟨_, hx⟩ := (localInt_sound he h.1).correct
    obtain ⟨_, _, hs⟩ := ih h.2
    exact ⟨_, _, .whileLoop _ hx hs⟩
  · rename_i ih
    simp only [Bool.and_eq_true] at h
    obtain ⟨_, hx⟩ := (localInt_sound he h.1).correct
    obtain ⟨_, _, hs⟩ := ih h.2
    exact ⟨_, _, .doLoop _ hx hs⟩
  · rename_i ih
    simp only [Bool.and_eq_true] at h
    obtain ⟨_, _, hi⟩ := (localStmt_sound he h.1.1.1).correct
    obtain ⟨_, hx⟩ := (localInt_sound he h.1.1.2).correct
    obtain ⟨_, _, hj⟩ := (localStmt_sound he h.1.2).correct
    obtain ⟨_, _, hs⟩ := ih h.2
    exact ⟨_, _, .forLoop _ hi hx hj hs⟩
  · contradiction

def loopBody (ds : List C.decl) (s : C.stmt) : Bool :=
  match localIdentifiers ds with
  | none => false
  | some ids => decide (ids.map C.ident.name).Nodup && decide (ids.map C.ident.stamp).Nodup &&
      loopStmt ids s

theorem loopBody_sound {ds : List C.decl} (h : loopBody ds s) :
    ∃ ids, ds = ids.map localDecl ∧ ConvertsBody ids s (fun Γ => Compiled Γ s) := by
  unfold loopBody at h
  split at h
  · contradiction
  next ids he =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨ids, localIdentifiers_sound he, h.1.1, h.1.2, ?_⟩
    intro Γ hΓ
    obtain ⟨_, _, hu⟩ := loopStmt_sound hΓ h.2
    exact ⟨_, _, hu, hu.convert⟩

theorem unit_run (h : runProgram n (localUnit stamp loc ids s) = some r) :
    ∃ ρ, (∀ i, CSemantics.read ρ i = none) ∧ run n ρ s = some (.returned r) := by
  change (do
    let ρ ← (ids.map localDecl).foldlM CSemantics.enterLocal []
    let .returned v ← run n ρ s | none
    return v) = some r at h
  simp only [bind, Option.bind_eq_some_iff] at h
  obtain ⟨ρ, hρ, out, he, h⟩ := h
  refine ⟨ρ, uninitialized hρ (fun _ => rfl), ?_⟩
  cases out <;> try contradiction
  cases h
  exact he

theorem installed_exits [ExternalCalls] {tp : Csyntax.program}
    (h : Installed (fun Γ => Compiled Γ s) tp)
    (hv : runProgram n (localUnit stamp loc ids s) = some r) :
    ∀ beh, ProgramBehaves (Csem.semantics tp) beh ↔ beh = .Terminates E0 r := by
  obtain ⟨Γ, u, last, m, hm, hd, hn, hu⟩ := h
  obtain ⟨ρ, hr, hs⟩ := unit_run hv
  have hl := initial_live (Csem.globalenv tp) m hd hr
  have hvars : var_names (localEntry Γ u).fn_vars = Γ.map Prod.snd := by
    simp [localEntry, var_names, variables, Function.comp_def]
  refine Exits.program hm (Exits.internal rfl (by rw [hvars]; exact hn) ?_)
  exact hu.exits hl hs (localEntry Γ u) rfl .Kstop r (fun m => .done m)

/-- The syntax check does not inspect either evaluation result. -/
def loopProgram : C.program → Bool
  | [⟨.Gfundef ⟨.Storage_default, false, ⟨"main", _⟩, [], .TInt .IInt [], [], false, ds, s⟩, _⟩] =>
      loopBody ds s
  | g :: xs => prototype g && loopProgram xs
  | [] => false

theorem loopStmt_of_local (h : localStmt ids s) : loopStmt ids s := by
  fun_induction localStmt ids s
  all_goals first | exact h | contradiction | skip
  · rename_i ih₁ ih₂
    simp only [Bool.and_eq_true] at h
    exact Bool.and_eq_true _ _ |>.mpr ⟨ih₁ h.1, ih₂ h.2⟩
  · rename_i ih₁ ih₂
    simp only [Bool.and_eq_true] at h
    simp only [loopStmt, Bool.and_eq_true]
    exact ⟨⟨h.1.1, ih₁ h.1.2⟩, ih₂ h.2⟩

theorem loopProgram_of_local {p : C.program} (h : localProgram p) : loopProgram p := by
  fun_induction localProgram p
  · rename_i stamp ds body loc
    change localBody ds body = true at h
    change loopBody ds body = true
    unfold localBody at h
    unfold loopBody
    split at h
    · contradiction
    next ids he =>
      rw [he]
      simp only [Bool.and_eq_true] at h ⊢
      exact ⟨h.1, loopStmt_of_local h.2⟩
  · rename_i g xs hne ih
    rw [loopProgram] <;> try exact hne
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ih h.2⟩
  · contradiction

theorem skip_extern {g : C.globdecl} {xs : C.program} (hg : prototype g)
    (hv : runProgram n (g :: xs) = some r) : runProgram n xs = some r := by
  rcases prototype_cases hg with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl, _⟩
  · contradiction
  · unfold runProgram at hv
    rw [CSemantics.findMain] at hv
    split at hv
    · contradiction
    · exact hv

/-- The recognized main is installed with a converted body and a valid
    Csem initial state. This property is independent of termination. -/
inductive InstalledProgram : C.program → Csyntax.program → Prop where
  | unit {stamp loc ids s tp} : Installed (fun Γ => Compiled Γ s) tp →
      InstalledProgram (localUnit stamp loc ids s) tp
  | extern {g p tp} : prototype g → InstalledProgram p tp → InstalledProgram (g :: p) tp

theorem InstalledProgram.initial {p : C.program} {tp : Csyntax.program}
    (h : InstalledProgram p tp) : ∃ st, Csem.initial_state tp st := by
  induction h with
  | unit hi =>
    obtain ⟨_, _, _, _, hm, _⟩ := hi
    exact ⟨_, hm⟩
  | extern _ _ ih => exact ih

theorem InstalledProgram.exits [ExternalCalls] {p : C.program} {tp : Csyntax.program}
    (h : InstalledProgram p tp) (hv : runProgram n p = some r) :
    ∀ beh, ProgramBehaves (Csem.semantics tp) beh ↔ beh = .Terminates E0 r := by
  induction h with
  | unit hi => exact installed_exits hi hv
  | extern hg _ ih => exact ih (skip_extern hg hv)

/-- Syntax alone suffices for the real debug-aware converter to succeed.
    No source execution budget or external-call model is needed. -/
theorem loopProgram_converts {p : C.program} (hp : loopProgram p)
    (init : Env.Initial) (hi : (Env.initial_declarations init).all prototype)
    (events : List Unblock.DebugEvent) (st : C2C.State) (ha : Regular st.atoms)
    (hname : st.flags.main_function_name = "main") (d : Diagnostics.DiagState) :
    ∃ tp st', C2C.convertProgramWithDebugEvents init C2C.process_pragma
        events p st d = .ok ((tp, st'), d.reset) ∧ InstalledProgram p tp := by
  fun_induction loopProgram p generalizing init
  · rename_i stamp ds body loc
    obtain ⟨ids, rfl, hb⟩ := loopBody_sound hp
    obtain ⟨tp, st', hc, he⟩ := hb.convertProgram stamp loc init hi events st ha hname d
    exact ⟨tp, st', hc, .unit he⟩
  · rename_i g xs _ ih
    simp only [Bool.and_eq_true] at hp
    rw [convert_cons]
    obtain ⟨tp, st', hc, he⟩ := ih hp.2 (extend init g) (by simp [extend, Env.initial_declarations,
      hp.1, show init.decls.reverse.all prototype = true from hi])
    exact ⟨tp, st', hc, .extern hp.1 he⟩
  · contradiction

theorem loopProgram_sound [ExternalCalls] {p : C.program} (hp : loopProgram p)
    (hv : runProgram n p = some r)
    (init : Env.Initial) (hi : (Env.initial_declarations init).all prototype)
    (events : List Unblock.DebugEvent) (st : C2C.State) (ha : Regular st.atoms)
    (hname : st.flags.main_function_name = "main") (d : Diagnostics.DiagState) :
    ∃ tp st', C2C.convertProgramWithDebugEvents init C2C.process_pragma
        events p st d = .ok ((tp, st'), d.reset) ∧
      ∀ beh, ProgramBehaves (Csem.semantics tp) beh ↔ beh = .Terminates E0 r := by
  obtain ⟨tp, st', hc, he⟩ := loopProgram_converts hp init hi events st ha hname d
  exact ⟨tp, st', hc, he.exits hv⟩

/-- A finite run of a recognized source yields actual successful conversion
    and the sole observable behavior of the converted program. -/
theorem convertLoop_correct [ExternalCalls] {p : C.program} (hp : loopProgram p)
    (hv : runProgram n p = some r)
    (events : List Unblock.DebugEvent) (st : C2C.State) (ha : st.atoms = {})
    (hname : st.flags.main_function_name = "main") (d : Diagnostics.DiagState) :
    ∃ tp st', C2C.convertProgramWithDebugEvents Driver.FrontendHook.initialEnvironment.1
        C2C.process_pragma events p st d = .ok ((tp, st'), d.reset) ∧
      ∀ beh, ProgramBehaves (Csem.semantics tp) beh ↔ beh = .Terminates E0 r :=
  loopProgram_sound hp hv _ driver_prototypes events st (by rw [ha]; exact Regular.empty) hname d

end LCC.Cfrontend.C2CProof.Direct.Loops
