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
      UntilFull (Elf.zones f N s.sp) symbols s b b' := by
  obtain ⟨s', first, sp, ne, ne', launch⟩ := Elf.started_launch written started
  obtain ⟨-, zero, null, mid, limit, data, stack, own⟩ := Elf.written_heap written started
  have loaded := load_launch (lib := closed r) loads rfl launch
  have hr := load_stub loads
  have clear := written_clear written started
  have memory := Elf.started_memory written started first
  rw [sp] at loaded
  rw [← memory] at zero
  have le : (r.zones N s.sp).withArena.Le (Elf.zones f N s.sp) := by
    have given := Elf.written_zones (size := N) written s.sp
    exact ⟨fun x h => h.elim (given.readable x) fun h => (own x h.1 h.2).1, fun x h => h.elim (given.writable x) fun h => (own x h.1 h.2).2,
      given.executable⟩
  have forward := compose_forward_simulations
    (heap_forward (abi := a) clear hr only loaded zero le) (process_before first (launch.link ▸ ne) (launch.link ▸ ne') _)
  have target := forward_to_backward_simulation _ _ forward counted_receptive (process_determinate _ _ _ _)
  rw [launch.link] at target
  have target := running_backward target fun _ _ => Elf.returned written started
  obtain ⟨b₂, short, improves⟩ := backward_simulation_behavior_improves target (running_symbols hb)
  rcases counted_behaves short with enough | ⟨w₀, t, w, t', st', rfl, init, run, step, over⟩
  · exact ⟨b₂, enough, .inl improves⟩
  · -- the arena is full
    have begins := heap_initial loaded zero init.1
    rw [← init.2] at begins
    obtain ⟨s₁, run₁, matched⟩ := heap_star (abi := a) clear hr only (star_ending run) begins
    have low : ¬ (r.zones N s.sp).writable 0 := fun h => null ((Elf.written_zones written s.sp).writable _ h)
    obtain ⟨-, u, run₂, full⟩ := heap_full clear hr low matched step (Nat.not_lt.mp over)
    have quiet := Follow.ending_quiet run
    have go : (running (Elf.zones f N s.sp) symbols s).Star s t u := by
      refine running_star (.step first (star_trans _ (run₁.imp fun _ _ _ h => h.mono le) (plus_star _ (run₂.mono le).plus) rfl) ?_) quiet
      rw [E0_right]
      rfl
    have fault : HeapFull (Elf.zones f N s.sp) u := ⟨fun allowed => null (by
      have := allowed.safe _ full.next ⟨true, u.x 4 + 0, 8⟩ List.mem_cons_self 0 (show 0 < 8 by decide)
      rw [full.null] at this
      exact this), full.next, full.null⟩
    have faults : Faults (Elf.zones f N s.sp) u := .access fault.fault
    have behaves : StateBehaves (running (Elf.zones f N s.sp) symbols s) s b := by
      cases hb with
      | program_goes_initially_wrong no => exact absurd rfl (no s)
      | program_runs _ _ init hb => cases init; exact hb
    obtain rfl : b = .GoesWrong t := stuck_only (running_determinate _ _ _) go (fun _ _ step => faults.stuck step.1)
      (fun _ => faults.unfinished) behaves (beginning_kept improves ⟨.GoesWrong E0, by simp [behavior_app]⟩)
    obtain ⟨b₄, h₄⟩ := state_behaves_exists (L := ending (counted a r.image.relocation N p fun _ => True)) w
    have long := state_behaves_app (ending (counted a r.image.relocation N p fun _ => True))
      (run.imp fun _ _ _ h => ⟨⟨h.1.1, h.1.2.1, trivial⟩, h.2⟩) h₄
    exact ⟨_, .program_runs (L := ending (counted a r.image.relocation N p fun _ => True)) w₀ _ init long,
      .inr ⟨t, u, rfl, ⟨b₄, rfl⟩, go, fault⟩⟩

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
  obtain ⟨w, writes⟩ := writes_possible bytes writing rfl
  obtain ⟨b', hb', improves | ⟨t', u, rfl, begins, run, full⟩⟩ := expanded_heap (a := a) loads only written started symbols hb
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
    exact .inr ⟨first, rest, u, rfl, rfl, run, full⟩

end LCC.AArch64.Integration
