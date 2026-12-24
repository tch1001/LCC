/-
  Processes of programs that call `malloc` and `free`.

  The process has `N` bytes of stack and an arena, the program `size` bytes of
  stack and as many blocks as it wants. The process does what the program
  does, or it needs memory below its `N` bytes (`Overflows`), or `malloc` has
  no memory left (`HeapFull`): see `heap_counted`. For `N = size` there is
  only the second reason.
-/
import LCC.AArch64.Overflow
import LCC.AArch64.Machine.HeapSemantics

namespace LCC.AArch64.Executable
open Smallstep Machine Expand Follow

attribute [local instance] SystemCalls.externalCalls Elf.caller undefinedOrigin

/-! ## Steps with fewer rights -/

section Follow
variable [Caller] {a : Archi.AbiKind} {xp : Asm.Program} {r : Loading} {size : Int} {z less : Zones} {K : Place}

/-- The process follows the program as long as the arena has room. -/
theorem heap_follows (clear : Clear z) (hr : r.image.stub = heapStub) (only : onlyHeap xp = true) (part : Part less z.withArena) (K : Place) :
    Follows less z.withArena (roomy a r.image.relocation size xp)
      (fun (_ : Unit) w v => HeapMatches z r (LCC.Genv.globalenv xp) K w.1 v w.2) fun _ w => distance w.1 := by
  constructor
  · rintro ⟨st, n⟩ ⟨st', n'⟩ t e v ⟨step, count, fits⟩ h
    cases (show n' = _ from count)
    rcases heap_simulation clear hr only step h fits with ⟨v', goes, h'⟩ | ⟨fewer, e, h'⟩
    · exact (goes.less part).imp_left fun goes => ⟨(), v', h', .inl goes⟩
    · exact .inl ⟨(), v, h', .inr ⟨e, rfl, fewer⟩⟩
  · rintro ⟨st, n⟩ k e v final ⟨⟨A, -, h, -⟩, -⟩
    cases h with
    | intro st world pc stack _ =>
      cases (show Expanded.FinalState _ k from final) with
      | intro _ _ _ hpc hresult => exact ⟨pc.outside _ hpc, (show Rep _ (.Vint k) _ from hresult ▸ st.regs.x .X0)⟩

omit [Caller] in
/-- The same for any first places of the blocks. -/
theorem Follows.any [Caller] {less zones : Zones} {L : Semantics} {E : Type} {J : E → L.State → MState → Prop} {measure : L.State → Nat}
    (F : ∀ e, Follows less zones L (fun (_ : Unit) => J e) fun _ => measure) : Follows less zones L J fun _ => measure :=
  ⟨fun {_ _ _ e _} step j => ((F e).step (e := ()) step j).imp_left fun ⟨_, v', h⟩ => ⟨e, v', h⟩, fun {_ _ e _} final j => (F e).final (e := ()) final j⟩

/-- An execution of the program fits in the arena, or comes to a request that
    does not. -/
theorem roomy_star {rel : Asm.Relocation} {st st' : Asm.State} {t : Trace} (run : Star (Expanded.Step a rel) (LCC.Genv.globalenv xp) st t st')
    (n : Nat) :
    (∃ n', (roomy a rel size xp).Star (st, n) t (st', n')) ∨ ∃ t₁ t₂ w t' st₁, t = t₁ ** t₂ ∧ (roomy a rel size xp).Star (st, n) t₁ w ∧
      Expanded.Step a rel (LCC.Genv.globalenv xp) w.1 t' st₁ ∧ 2 ^ 30 ≤ w.2 + request (LCC.Genv.globalenv xp) w.1 := by
  induction run generalizing n with
  | refl => exact .inl ⟨n, .refl _⟩
  | @step st st₁ _ t₁ t₂ _ step _ e ih =>
    subst e
    by_cases fits : n + request (LCC.Genv.globalenv xp) st < 2 ^ 30
    · have first : (roomy a rel size xp).Step (st, n) t₁ (st₁, n + request (LCC.Genv.globalenv xp) st) := ⟨step, rfl, fits⟩
      rcases ih (n + request (LCC.Genv.globalenv xp) st) with ⟨n', rest⟩ | ⟨t₃, t₄, w, t', st₂, rfl, rest, over⟩
      · exact .inl ⟨n', .step first rest rfl⟩
      · exact .inr ⟨t₁ ** t₃, t₄, w, t', st₂, (Eapp_assoc _ _ _).symm, .step first rest rfl, over⟩
    · exact .inr ⟨E0, _, (st, n), t₁, st₁, rfl, .refl _, step, Nat.not_lt.mp fits⟩

end Follow

/-! ## Rights -/

variable {f : ByteArray} {r : Loading} {size N : Nat} {s : MState} {symbols : Senv.T}

/-- The program has no rights in the arena. -/
theorem written_clear (written : Elf.write r true = some f) (started : Elf.Started f N s) : Clear (r.zones N s.sp) := by
  obtain ⟨-, -, -, mid, limit, -, stack, -⟩ := Elf.written_heap written started
  refine ⟨?_, ?_, ?_⟩
  · rintro x (⟨-, h⟩ | ⟨-, h⟩ | ⟨h, -⟩) ⟨h₁, h₂⟩ <;> omega
  · rintro x (⟨-, h⟩ | ⟨h, -⟩) ⟨h₁, h₂⟩ <;> omega
  · rintro x ⟨-, h⟩ ⟨h₁, h₂⟩
    omega

theorem heap_meet (written : Elf.write r true = some f) (started : Elf.Started f size s) (le : N ≤ size) :
    Meet (r.zones N s.sp).withArena (r.zones size s.sp).withArena (Elf.zones f N s.sp) := by
  have own := (Elf.written_heap written (started_less started le)).2.2.2.2.2.2.2
  have given := Elf.written_zones (size := N) written s.sp
  obtain ⟨⟨e, he, -, segments⟩, -⟩ := started
  have outside : ∀ {bit : Nat} {x : Address}, (∃ e, Elf.parse f = some e ∧ ∃ g ∈ e.segments, g.permits bit x) → x.toNat + size < s.sp.toNat := by
    rintro bit x ⟨e', he', g, hg, -, h₁, h₂⟩
    cases he.symm.trans he'
    have := (segments g hg).1
    omega
  refine ⟨⟨⟨?_, ?_, fun x h => h⟩, fun x h => h, ?_⟩,
    ⟨fun x h => h.elim (given.readable x) fun h => (own x h.1 h.2).1, fun x h => h.elim (given.writable x) fun h => (own x h.1 h.2).2,
      given.executable⟩, ?_, ?_⟩
  · rintro x ((h | h | ⟨h₁, h₂⟩) | h)
    · exact .inl (.inl h)
    · exact .inl (.inr (.inl h))
    · exact .inl (.inr (.inr ⟨by omega, h₂⟩))
    · exact .inr h
  · rintro x ((h | ⟨h₁, h₂⟩) | h)
    · exact .inl (.inl h)
    · exact .inl (.inr ⟨by omega, h₂⟩)
    · exact .inr h
  · rintro x ((h | h) | h)
    · exact .inl (.inr (.inl h))
    · exact .inl (.inr (.inr h))
    · exact .inr h
  · rintro x ((h | h | ⟨h₁, h₂⟩) | h) own
    · exact .inl (.inl h)
    · exact .inl (.inr (.inl h))
    · rcases own with own | own
      · have := outside own; omega
      · exact .inl (.inr (.inr own))
    · exact .inr h
  · rintro x ((h | ⟨h₁, h₂⟩) | h) own
    · exact .inl (.inl h)
    · rcases own with own | own
      · have := outside own; omega
      · exact .inl (.inr own)
    · exact .inr h

/-! ## The process -/

/-- What ends a process that does not do all of its program. -/
def Exhausted (f : ByteArray) (N size : Nat) (sp : Address) (u : MState) : Prop :=
  Overflows f N size sp u ∨ HeapFull (Elf.zones f N sp) u

theorem Exhausted.faults {sp : Address} {u : MState} (h : Exhausted f N size sp u) : Faults (Elf.zones f N sp) u :=
  h.elim (fun h => .access h.2) fun h => .access h.fault

section Run
variable {a : Archi.AbiKind} {xp : Asm.Program}

/-- What the process does while the program runs in the semantics that counts
    the bytes of its blocks. -/
theorem heap_run (written : Elf.write r true = some f) (started : Elf.Started f size s) (le : N ≤ size)
    (hr : r.image.stub = heapStub) (only : onlyHeap xp = true) {K : Place} {w w' : Asm.State × Nat} {t : Trace} {v : MState}
    (h : HeapMatches (r.zones size s.sp) r (LCC.Genv.globalenv xp) K w.1 v w.2) (run : (roomy a r.image.relocation size xp).Star w t w') :
    (∃ v', Star (fun _ : Unit => ProcessStep (Elf.zones f N s.sp)) () v t v' ∧
        HeapMatches (r.zones size s.sp) r (LCC.Genv.globalenv xp) K w'.1 v' w'.2) ∨
      ∃ t₁ t₂ u, t = t₁ ** t₂ ∧ Star (fun _ : Unit => ProcessStep (Elf.zones f N s.sp)) () v t₁ u ∧ Overflows f N size s.sp u := by
  have meet := heap_meet written started le
  have wide := heap_meet written started (Nat.le_refl size)
  rcases follow_star (heap_follows (written_clear written started) hr only meet.part K) (st := ()) run h with ⟨_, v', h', goes⟩ | stops
  · exact .inl ⟨v', goes.imp fun _ _ _ h => h.mono meet.le, h'⟩
  · obtain ⟨t₁, t₂, u, e, goes, own, bad⟩ := meet.stops stops
    exact .inr ⟨t₁, t₂, u, e, goes, own.mono wide.le, bad⟩

/-- A request for which there is no room ends the process. -/
theorem heap_ends (written : Elf.write r true = some f) (started : Elf.Started f size s) (le : N ≤ size)
    (hr : r.image.stub = heapStub) {K : Place} {st st' : Asm.State} {n : Nat} {t : Trace} {v : MState}
    (h : HeapMatches (r.zones size s.sp) r (LCC.Genv.globalenv xp) K st v n)
    (step : Expanded.Step a r.image.relocation (LCC.Genv.globalenv xp) st t st') (over : 2 ^ 30 ≤ n + request (LCC.Genv.globalenv xp) st) :
    ∃ u, Star (fun _ : Unit => ProcessStep (Elf.zones f N s.sp)) () v E0 u ∧ Exhausted f N size s.sp u := by
  have meet := heap_meet written started le
  have wide := heap_meet written started (Nat.le_refl size)
  have null := (Elf.written_heap written (started_less started le)).2.2.1
  have low : ¬ (r.zones size s.sp).writable 0 := fun h =>
    (Elf.written_heap written started).2.2.1 ((Elf.written_zones written s.sp).writable _ h)
  obtain ⟨-, u, run, full⟩ := heap_full (written_clear written started) hr low h step over
  rcases (Crosses.silent run.plus).less meet.part with goes | stops
  · refine ⟨u, (plus_star _ goes).imp fun _ _ _ h => h.mono meet.le, .inr ⟨fun allowed => null ?_, full.next, full.null⟩⟩
    have := allowed.safe _ full.next ⟨true, u.x 4 + 0, 8⟩ List.mem_cons_self 0 (show 0 < 8 by decide)
    rw [full.null] at this
    exact this
  · obtain ⟨t₁, t₂, u, e, goes, own, bad⟩ := meet.stops stops
    obtain ⟨rfl, rfl⟩ := Eapp_E0_inv e.symm
    exact ⟨u, goes, .inl ⟨own.mono wide.le, bad⟩⟩

/-- The first step, and the state of the program after it. -/
theorem heap_start (written : Elf.write r true = some f) (started : Elf.Started f size s) (le : N ≤ size) {align : Ident → Nat}
    (loads : load xp align Elf.codeStart size heapStub = some r) :
    ∃ s', ProcessStep (Elf.zones f N s.sp) s E0 s' ∧ ∀ st, Expanded.InitialState size xp st →
      ∃ K rs m stk, st = .State rs m ∧ rs .SP = .Vptr stk (POfs.repr size) ∧ K stk = some (s.sp - POfs.repr size) ∧
        HeapMatches (r.zones size s.sp) r (LCC.Genv.globalenv xp) K st s' 0 := by
  obtain ⟨s', first, sp, -, -, launch⟩ := Elf.started_launch written started
  obtain ⟨s'', begin, -⟩ := Elf.started_launch written (started_less started le)
  cases ((begin.mono (zones_wide le)).determ (symbols := LCC.Genv.to_senv (LCC.Genv.globalenv xp)) first).2 rfl
  have loaded := load_launch (lib := closed r) loads rfl launch
  have zero := (Elf.written_heap written started).2.1
  rw [← Elf.started_memory written started first] at zero
  rw [← sp]
  exact ⟨s', sp ▸ begin, fun st init => heap_initial loaded zero init⟩

/-- An execution of the program leads the process to the same state, or to its
    end. -/
theorem heap_reaches (written : Elf.write r true = some f) (started : Elf.Started f size s) (le : N ≤ size)
    (hr : r.image.stub = heapStub) (only : onlyHeap xp = true) {K : Place} {st st' : Asm.State} {t : Trace} {v : MState}
    (h : HeapMatches (r.zones size s.sp) r (LCC.Genv.globalenv xp) K st v 0) (first : ProcessStep (Elf.zones f N s.sp) s E0 v)
    (run : Star (Expanded.Step a r.image.relocation) (LCC.Genv.globalenv xp) st t st') (no : ∀ e ∈ t, isExit e = false) :
    (∃ v' n, (running (Elf.zones f N s.sp) symbols s).Star s t v' ∧ HeapMatches (r.zones size s.sp) r (LCC.Genv.globalenv xp) K st' v' n) ∨
      ∃ t₁ t₂ u, t = t₁ ** t₂ ∧ (running (Elf.zones f N s.sp) symbols s).Star s t₁ u ∧ Exhausted f N size s.sp u := by
  have go : ∀ {t₁ t₂ u}, Star (fun _ : Unit => ProcessStep (Elf.zones f N s.sp)) () v t₁ u → t = t₁ ** t₂ →
      (running (Elf.zones f N s.sp) symbols s).Star s t₁ u := fun h e =>
    running_star (.step first h rfl) fun e' he => no e' (e ▸ List.mem_append_left _ he)
  rcases roomy_star (size := size) run 0 with ⟨n, run⟩ | ⟨t₁, t₂, w, t', st₁, rfl, run, step, over⟩
  · rcases heap_run written started le hr only h run with ⟨v', goes, h'⟩ | ⟨t₁, t₂, u, rfl, goes, bad⟩
    · exact .inl ⟨v', n, go goes (E0_right _).symm, h'⟩
    · exact .inr ⟨t₁, t₂, u, rfl, go goes rfl, .inl bad⟩
  · rcases heap_run written started le hr only h run with ⟨v', goes, h'⟩ | ⟨t₃, t₄, u, rfl, goes, bad⟩
    · obtain ⟨u, rest, bad⟩ := heap_ends written started le hr h' step over
      exact .inr ⟨t₁, t₂, u, rfl, go (star_trans _ goes rest (E0_right _).symm) rfl, bad⟩
    · exact .inr ⟨t₃, t₄ ** t₂, u, Eapp_assoc _ _ _, go goes (Eapp_assoc _ _ _), .inl bad⟩

/-- **The process and the expanded program.** -/
theorem heap_counted (written : Elf.write r true = some f) (started : Elf.Started f size s) (le : N ≤ size) {align : Ident → Nat}
    (loads : load xp align Elf.codeStart size heapStub = some r) (only : onlyHeap xp = true) {b : ProgramBehavior}
    (hb : ProgramBehaves (running (Elf.zones f N s.sp) symbols s) b) :
    ∃ b', ProgramBehaves (ending (counted a r.image.relocation size xp fun _ => True)) b' ∧
      Cut (Elf.zones f N s.sp) symbols s (Exhausted f N size s.sp) b b' := by
  have less := started_less started le
  obtain ⟨s', first, sp, ne, ne', launch⟩ := Elf.started_launch written started
  obtain ⟨s'', begin, matched⟩ := heap_start written started le loads
  cases ((begin.mono (zones_wide le)).determ (symbols := LCC.Genv.to_senv (LCC.Genv.globalenv xp)) first).2 rfl
  have zero := (Elf.written_heap written started).2.1
  have loaded := load_launch (lib := closed r) loads rfl launch
  have hr := load_stub loads
  have clear := written_clear written started
  rw [sp] at loaded
  rw [← Elf.started_memory written started first] at zero
  have meet := heap_meet written started le
  have wide := heap_meet written started (Nat.le_refl size)
  have target := forward_to_backward_simulation _ _ (compose_forward_simulations
    (heap_forward (abi := a) clear hr only loaded zero wide.le) (process_before first (launch.link ▸ ne) (launch.link ▸ ne') _))
    counted_receptive (process_determinate _ _ _ _)
  rw [launch.link] at target
  have target := running_backward target fun _ _ => Elf.returned written started
  obtain ⟨b₂, short, cut⟩ := follow_process (Follows.any (heap_follows clear hr only meet.part)) meet (zones_wide le) wide.le target
    (fun w init => by
      obtain ⟨st, n⟩ := w
      obtain ⟨init, e⟩ := init
      cases (show n = 0 from e)
      obtain ⟨K, -, -, -, -, -, -, h⟩ := matched st init
      exact ⟨K, s', h, begin⟩)
    (fun _ _ => Elf.returned written less) hb
  have cut : Cut (Elf.zones f N s.sp) symbols s (Exhausted f N size s.sp) b b₂ := cut.imp fun _ h => .inl h
  rcases counted_behaves short with enough | ⟨⟨w₀, n₀⟩, t, w, t', st', rfl, init, run, step, over⟩
  · exact ⟨b₂, enough, cut⟩
  · obtain ⟨init, e⟩ := init
    cases (show n₀ = 0 from e)
    obtain ⟨K, -, -, -, -, -, -, m⟩ := matched w₀ init
    have quiet := ending_quiet run
    have go : ∀ {t₁ t₂ u}, Star (fun _ : Unit => ProcessStep (Elf.zones f N s.sp)) () s' t₁ u → t = t₁ ** t₂ →
        (running (Elf.zones f N s.sp) symbols s).Star s t₁ u := fun h e =>
      running_star (.step begin h rfl) fun e' he => quiet e' (e ▸ List.mem_append_left _ he)
    obtain ⟨t₁, t₂, u, e, goes, bad⟩ : ∃ t₁ t₂ u, t = t₁ ** t₂ ∧ (running (Elf.zones f N s.sp) symbols s).Star s t₁ u ∧
        Exhausted f N size s.sp u := by
      rcases heap_run written started le hr only m (star_ending run) with ⟨v, goes, m⟩ | ⟨t₁, t₂, u, e, goes, bad⟩
      · obtain ⟨u, rest, bad⟩ := heap_ends written started le hr m step (Nat.not_lt.mp over)
        exact ⟨t, E0, u, (E0_right _).symm, go (star_trans _ goes rest (E0_right _).symm) (E0_right _).symm, bad⟩
      · exact ⟨t₁, t₂, u, e, go goes e, .inl bad⟩
    subst e
    have wrong := cut.stop (fun _ h => h.faults) (running_behaves hb) goes bad.faults ⟨.GoesWrong t₂, rfl⟩
    obtain ⟨b₄, h₄⟩ := state_behaves_exists (L := ending (counted a r.image.relocation size xp fun _ => True)) w
    have long := state_behaves_app (ending (counted a r.image.relocation size xp fun _ => True))
      (run.imp fun _ _ _ h => ⟨⟨h.1.1, h.1.2.1, trivial⟩, h.2⟩) h₄
    exact ⟨_, .program_runs (L := ending (counted a r.image.relocation size xp fun _ => True)) (w₀, 0) _ ⟨init, rfl⟩ long,
      .inr ⟨t₁, u, wrong, ⟨_, behavior_app_assoc _ _ _⟩, goes, bad⟩⟩

end Run
end LCC.AArch64.Executable
