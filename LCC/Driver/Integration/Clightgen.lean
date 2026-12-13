/-
  Clightgen shares response files, configuration and target admission with
  the compiler. Its actual export operation is an IO action, with no claim
  here about the interpretation of the generated Coq file.
-/
import ClightgenMain
import LCC.Driver.CompileFileProof

namespace LCC.Integration

open Driver (io_bind_ok io_catch_ok)

private theorem clightgenError_status {msg : String} {w t r}
    (h : clightgenError msg w = .ok r t) : r = 2 := by
  unfold clightgenError at h
  obtain ⟨_, _, _, hr⟩ := io_bind_ok h
  cases hr
  rfl

def reportedExport (s : ExportDriver.State) : ExportDriver.State :=
  {s with common := {s.common with diagnostics := {s.common.diagnostics with messages := #[]}}}

/-- A zero exit of the actual exporter requires the built target and
    agreement with the requested target after response expansion. Apart
    from help and version requests the export action returned normally. -/
theorem clightgen_checked (argv : List String) {w t}
    (h : main argv w = .ok 0 t) :
    ∃ arguments cfg initial parsed u v z,
      Responsefile.expandArgs argv w = .ok (.ok arguments) u ∧
      loadClightgenConfiguration arguments u = .ok cfg v ∧
      cfg.target? = some Target.built ∧
      (∀ spelling ∈ Configuration.search_argv "-target" (clightgenCommandLine arguments).toArray,
        spelling ∈ Target.built.names) ∧
      initializeClightgenDiagnosticsColor (Clightgen.initialState cfg) v = .ok initial z ∧
      parseClightgenCommandLine arguments cfg initial = .ok parsed ∧
      (parsed.helpRequested = true ∨ parsed.common.versionRequest.isSome = true ∨
        (parsed.helpRequested = false ∧ parsed.common.versionRequest = none ∧
          parsed.common.diagnostics.num_errors = 0 ∧
          ∃ start, Clightgen.run (reportedExport parsed) cfg start = .ok () t)) := by
  unfold main runClightgen at h
  obtain ⟨result, u, hcatch, hfinal⟩ := io_bind_ok h
  have hu : u = t ∧ (result = .ok 0 ∨ result = .error 0) := by
    cases result <;> cases hfinal <;> simp
  obtain ⟨rfl, hz⟩ := hu
  rcases io_catch_ok hcatch with hbody | ⟨err, _, _, herr⟩
  · obtain ⟨expanded, _, hexpand, h₁⟩ := io_bind_ok hbody
    cases expanded with
    | error e =>
      obtain ⟨_, _, hthrow, _⟩ := io_bind_ok h₁
      contradiction
    | ok args =>
      obtain ⟨_, _, heq, h₂⟩ := io_bind_ok h₁
      cases heq
      obtain ⟨cfg, _, hcfg, h₃⟩ := io_bind_ok h₂
      cases hc : Configuration.validateRequest cfg
          (Configuration.search_argv "-target" (clightgenCommandLine args).toArray) with
      | error e =>
        simp only [hc] at h₃
        obtain ⟨_, _, hthrow, _⟩ := io_bind_ok h₃
        contradiction
      | ok valid =>
        cases valid
        obtain ⟨target, matchName⟩ := (Configuration.validateRequest_iff ..).mp hc
        simp only [hc] at h₃
        obtain ⟨ini, _, hinit, h₄⟩ := io_bind_ok h₃
        cases hp : parseClightgenCommandLine args cfg ini with
        | error e =>
          simp only [hp] at h₄
          obtain ⟨r, _, her, hret⟩ := io_bind_ok h₄
          have := clightgenError_status her
          subst r
          cases hret
          simp at hz
        | ok parsed =>
          refine ⟨args, cfg, ini, parsed, _, _, _, hexpand, hcfg, target, matchName,
            hinit, hp, ?_⟩
          cases hh : parsed.helpRequested with
          | true => exact .inl rfl
          | false =>
            cases hv : parsed.common.versionRequest with
            | some _ => exact .inr (.inl rfl)
            | none =>
              simp only [hp, hh, Bool.false_eq_true, if_false, hv] at h₄
              obtain ⟨_, start, _, h₅⟩ := io_bind_ok h₄
              by_cases he : parsed.common.diagnostics.num_errors > 0
              · rw [if_pos he] at h₅
                cases h₅
                simp at hz
              · rw [if_neg he] at h₅
                obtain ⟨_, _, run, done⟩ := io_bind_ok h₅
                cases done
                refine .inr (.inr ⟨rfl, rfl, Nat.eq_zero_of_not_pos he, start, ?_⟩)
                simpa only [reportedExport, hh, hv] using run
  · split at herr
    · cases herr
      simp at hz
    · obtain ⟨r, _, her, hret⟩ := io_bind_ok herr
      have := clightgenError_status her
      subst r
      cases hret
      simp at hz

end LCC.Integration
