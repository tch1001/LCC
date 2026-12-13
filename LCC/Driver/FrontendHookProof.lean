/-
  Successful front-end runs factor through the actual compiler adapters.
  No statement about the meaning of an accepted C text is presumed here.
-/
import LCC.Driver.FrontendHook

namespace LCC.Driver.FrontendHook

open Cparser Diagnostics

/-- Elaboration starts after installing the builtins. The debug switch
    controls both the collector contents and the callback flag. -/
def elabInput (flags : Clflags) (name : String) : Elab.ElabState :=
  { initial := initialEnvironment.1
    gensym := initialEnvironment.2
    debugEnabled := flags.option_g
    debugState := if flags.option_g then
      LCC.Debug.DebugInformation.init name
        (LCC.Debug.DebugInformation.initial_state
          { builtin_typedefs := Cfrontend.C2C.builtins.builtin_typedefs })
    else LCC.Debug.DebugInformation.initial_state }

/-- C2C starts with the debug state after replaying Elab's cleanup events.
    Pragma information is then collected during conversion. -/
def conversionInput (flags : Clflags) (elabState : Elab.ElabState) :
    Cfrontend.C2C.State :=
  { flags, debugState := elabState.debugState,
    attributeRegistry := elabState.attributeRegistry }

private theorem bind_ok {α β : Type} {m : Diag α} {f : α → Diag β}
    {s s' : DiagState} {b : β}
    (h : Diag.run (m >>= f) s = .ok (b, s')) :
    ∃ a t, Diag.run m s = .ok (a, t) ∧ Diag.run (f a) t = .ok (b, s') := by
  change ((Diag.run m s) >>= fun (a, t) => Diag.run (f a) t) = _ at h
  cases hrun : Diag.run m s with
  | error e => rw [hrun] at h; contradiction
  | ok v =>
    rw [hrun] at h
    exact ⟨v.1, v.2, rfl, h⟩

private theorem checkpoint_ok {s t : DiagState} {u : Unit}
    (h : Diag.run check_errors s = .ok (u, t)) :
    s.num_errors = 0 ∧ t = s := by
  unfold check_errors at h
  obtain ⟨_, _, hget, h⟩ := bind_ok h
  cases hget
  split at h
  · contradiction
  next hno =>
    cases h
    exact ⟨Nat.eq_zero_of_not_pos hno, rfl⟩

/-- Every success has a common derivation through all six stages. In
    particular the string that the parser accepts is the original input,
    all cleanup events are replayed, both diagnostic checks pass, and C2C
    receives the transformed program with its own Unblock events. -/
theorem run_decompose {opts : Options} {name text : String}
    {tr : Translation} {ds : DiagState}
    (h : run opts name text = .ok (tr, ds)) :
    Parse.check_preprocessed name text = .ok text ∧
    ∃ ast p st d e,
      Parse.parse_string name text = .ok ast ∧
      Diag.run ((Elab.elab_file ast).run (elabInput opts.flags name))
        (DiagState.reset { opts.diagnostics with messages := #[] }) = .ok ((p, st), d) ∧
      tr.elabState = { st with debugState :=
        Cleanup.replayRemovalEvents st.cleanupRemovalEvents st.debugState } ∧
      d.num_errors = 0 ∧
      Diag.run (transformWithDebug opts.flags initialEnvironment.1 tr.elabState p) d =
        .ok (⟨tr.cAst, tr.unblockEvents⟩, e) ∧
      e.num_errors = 0 ∧
      Diag.run ((Cfrontend.C2C.convertProgramWithDebugEvents initialEnvironment.1
        Cfrontend.C2C.process_pragma tr.unblockEvents tr.cAst).run
          (conversionInput opts.flags tr.elabState)) e = .ok ((tr.csyntax, tr.c2cState), ds) := by
  unfold run translate at h
  obtain ⟨_, _, hreset, h⟩ := bind_ok h
  cases hreset
  cases hc : Parse.check_preprocessed name text with
  | error m =>
    simp only [hc] at h
    contradiction
  | ok checked' =>
    simp only [hc, pure_bind] at h
    have eq : checked' = text := by
      unfold Parse.check_preprocessed at hc
      split at hc
      · contradiction
      split at hc
      · contradiction
      exact (Except.ok.inj hc).symm
    subst checked'
    refine ⟨rfl, ?_⟩
    cases hp : Parse.parse_string name text with
    | error m =>
      simp only [hp] at h
      contradiction
    | ok parsed =>
      simp only [hp] at h
      obtain ⟨⟨p, st⟩, d, helab, h⟩ := bind_ok h
      obtain ⟨_, t, hcheckpoint, h₁⟩ := bind_ok h
      obtain ⟨hd, ht⟩ := checkpoint_ok hcheckpoint
      subst t
      obtain ⟨⟨transformed, events⟩, e, htrans, h₂⟩ := bind_ok h₁
      obtain ⟨_, u, hcheckpoint', h₃⟩ := bind_ok h₂
      obtain ⟨he, hu⟩ := checkpoint_ok hcheckpoint'
      subst u
      obtain ⟨⟨program, state⟩, _, hconvert, h₄⟩ := bind_ok h₃
      cases h₄
      exact ⟨parsed, p, st, d, e, rfl, helab, rfl, hd, htrans, he, hconvert⟩

end LCC.Driver.FrontendHook
