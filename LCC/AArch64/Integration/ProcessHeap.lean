/-
  Programs that use `putchar`, `exit`, `malloc` and `free`, as processes.

  In the semantics of the source `malloc` always succeeds. The process takes
  the blocks from an arena of one gigabyte. So it writes the bytes that the
  program writes and ends with its status, or it writes the first ones of them
  and then comes to a call of `malloc` for which the arena has no room, where
  it faults (`process_heap`).
-/
import LCC.AArch64.ExecutableHeap
import LCC.AArch64.Integration.ProcessOverflow

namespace LCC.AArch64.Integration
open Smallstep Machine Executable

/-! ## The external functions -/

/-- `isService`, or one of the two functions for the heap. -/
def isHeapService : ExternalFunction → Bool
  | .EF_malloc | .EF_free => true
  | ef => isService ef

/-- `onlyServices` for programs that may call `malloc` and `free`. -/
def onlyHeapServices (p : Asm.Program) : Bool :=
  (functions (LCC.Genv.globalenv p)).all (fun (_, f) => f.fn_code.all fun
    | .Pbuiltin ef _ _ => quiet ef
    | _ => true) &&
  (externals (LCC.Genv.globalenv p)).all fun (_, ef) => isHeapService ef

variable [abi : ABI]

theorem heap_service_call {ef : ExternalFunction} (h : isHeapService ef) {ge : Senv.T} {vs : List Val} {m m' : Mem}
    {t : Trace} {v : Val} (call : @external_call device.calls ef ge vs m t v m') :
    @external_call SystemCalls.externalCalls ef ge vs m (t.map asCall) v m' := by
  unfold isHeapService at h
  split at h
  · exact quiet_call rfl call
  · exact quiet_call rfl call
  · exact service_call h call

section
variable {a : Archi.AbiKind} {rel : Asm.Relocation} {N : Int} {p : Asm.Program} {s s' : Asm.State} {t : Trace}

theorem heap_service_step (only : onlyHeapServices p)
    (h : @Expanded.Step device.calls a rel (LCC.Genv.globalenv p) s t s') :
    @Expanded.Step SystemCalls.externalCalls a rel (LCC.Genv.globalenv p) s (t.map asCall) s' := by
  simp only [onlyHeapServices, Bool.and_eq_true, List.all_eq_true] at only
  letI := SystemCalls.externalCalls
  cases h with
  | internal b ofs f i rs m rs' m' h₁ h₂ h₃ h₄ h₅ => exact .internal b ofs f i rs m rs' m' h₁ h₂ h₃ h₄ h₅
  | builtin b ofs f ef args res rs m vargs t v rs' m' lbl body h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h =>
    have := only.1 _ (mem_functions h₂) (.Pbuiltin ef args res) (by
      obtain ⟨pre, suf, code, _⟩ := find_split h₃
      rw [code]
      simp)
    exact .builtin b ofs f ef args res rs m vargs _ v rs' m' lbl body h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ (quiet_call this h₉) h
  | external b ef args v rs m m₁ t rs' m' h₁ h₂ h₃ h₄ h₅ h₆ h =>
    exact .external b ef args v rs m m₁ _ rs' m' h₁ h₂ h₃ h₄ h₅ (heap_service_call (only.2 _ (mem_externals h₂)) h₆) h

theorem heap_service_star (only : onlyHeapServices p) (h : Star (@Expanded.Step device.calls a rel) (LCC.Genv.globalenv p) s t s') :
    Star (@Expanded.Step SystemCalls.externalCalls a rel) (LCC.Genv.globalenv p) s (t.map asCall) s' := by
  induction h with
  | refl => exact .refl _
  | step h _ e ih =>
    subst e
    exact .step (heap_service_step only h) ih List.map_append

/-- The program terminates with system calls as its events. -/
theorem heap_service_terminates [Caller] (only : onlyHeapServices p) {r : Int32}
    (h : ProgramBehaves (@Expanded.semantics _ device.calls a rel N p) (.Terminates t r)) :
    ProgramBehaves (@Expanded.semantics _ SystemCalls.externalCalls a rel N p) (.Terminates (t.map asCall) r) := by
  cases h with
  | program_runs s _ init run =>
    cases run with
    | state_terminates _ _ _ run final =>
      exact .program_runs _ _ init (.state_terminates _ _ _ (heap_service_star only run) final)
end

/-! ## The arena -/

attribute [local instance] SystemCalls.externalCalls Elf.caller

variable {a : Archi.AbiKind} {N : Nat} {p : Asm.Program} {r : Loading} {f : ByteArray} {s : MState} {align : Ident → Nat}

omit abi in
/-- Each behavior of the process is one of the expanded program, up to
    undefined behavior, or the beginning of one until the arena is full. -/
theorem expanded_heap (loads : load p align Elf.codeStart N heapStub = some r) (only : onlyHeap p = true)
    (written : Elf.write r true = some f) (started : Elf.Started f N s) (symbols : Senv.T) {b : ProgramBehavior}
    (hb : ProgramBehaves (running (Elf.zones f N s.sp) symbols s) b) :
    ∃ b', ProgramBehaves (ending (counted a r.image.relocation N p fun _ => True)) b' ∧
      UntilFull (Elf.zones f N s.sp) symbols s b b' :=
  let ⟨b', h, cut⟩ := heap_counted written started (Nat.le_refl N) loads only hb
  ⟨b', h, cut.imp fun _ bad => bad.resolve_left fun over => over.2 over.1⟩

omit abi in
/-- A process behaves like a program, or like its beginning up to a state
    `Bad`. If the program writes `bytes` and ends with `status`, the process
    does so too, or it writes the first bytes only and comes to such a state. -/
theorem cut_outcome {L : Semantics} (D : Determinate (ending L)) {zones : Zones} {symbols : Senv.T} {s : MState} {Bad : MState → Prop}
    {bytes : List Int32} {status : Int32} {b b' : ProgramBehavior} (source : ProgramBehaves (ending L) (.Terminates (writes bytes) status))
    (hb' : ProgramBehaves (ending L) b') (cut : Follow.Cut zones symbols s Bad b b') (possible : possible_behavior writing b) :
    b = .Terminates (writes bytes) status ∨ ∃ first rest u, bytes = first ++ rest ∧ b = .GoesWrong (writes first) ∧
      (running zones symbols s).Star s (writes first) u ∧ Bad u := by
  obtain ⟨w, writes⟩ := writes_possible bytes writing rfl
  rcases cut with improves | ⟨t', u, rfl, begins, run, bad⟩
  · cases terminates_only D source writes hb' (possible_improves improves possible)
    rcases improves with rfl | ⟨_, no, _⟩
    · exact .inl rfl
    · cases no
  · obtain ⟨w', possible⟩ := possible
    obtain ⟨rest, e⟩ : ∃ rest, Integration.writes bytes = t' ++ rest := by
      cases source with
      | program_runs s₁ _ init run =>
        cases run with
        | state_terminates _ s₂ _ run final =>
          cases hb' with
          | program_goes_initially_wrong no => exact absurd init (no _)
          | program_runs s₁' _ init' h =>
            cases D.sd_initial_determ _ _ init init'
            exact LCC.Star.begins D run final writes h begins possible
    obtain ⟨first, rest, rfl, rfl, -⟩ := List.map_eq_append_iff.mp e
    exact .inr ⟨first, rest, u, rfl, rfl, run, bad⟩

/-- **A process with `malloc` and `free`.** The program writes `bytes` and ends
    with `status`. With a kernel that writes every byte, the process does the
    same, or it writes the first bytes only and ends where `malloc` finds no
    room in the arena. -/
theorem process_heap {t : Trace} {n status : Int32} {bytes : List Int32}
    (exact_ : ∀ rel, ProgramBehaves (@Expanded.semantics _ device.calls a rel N p) (.Terminates t n))
    (out : outcome n t = some (bytes, status)) (services : onlyHeapServices p)
    (loads : load p align Elf.codeStart N heapStub = some r) (only : onlyHeap p = true)
    (written : Elf.write r true = some f) (started : Elf.Started f N s) (symbols : Senv.T) {b : ProgramBehavior}
    (hb : ProgramBehaves (running (Elf.zones f N s.sp) symbols s) b) (possible : possible_behavior writing b) :
    b = .Terminates (writes bytes) status ∨ ∃ first rest u, bytes = first ++ rest ∧ b = .GoesWrong (writes first) ∧
      (running (Elf.zones f N s.sp) symbols s).Star s (writes first) u ∧ HeapFull (Elf.zones f N s.sp) u := by
  have D := ending_determinate (counted_determinate (abi := a) (rel := r.image.relocation) (size := N) (p := p) (room := fun _ => True))
  have source := forward_simulation_same_safe_behavior (expanded_counted (abi := a) (rel := r.image.relocation) (size := N))
    (heap_service_terminates services (exact_ _)) trivial
  have source := ending_outcome counted_determinate.sd_traces source out
  obtain ⟨b', hb', cut⟩ := expanded_heap (a := a) loads only written started symbols hb
  exact cut_outcome D source hb' cut possible

end LCC.AArch64.Integration
