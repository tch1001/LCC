/-
  Correctness of the expansion, from Mach to the expanded assembly.

  `limited` is Mach on a stack of fixed size: a step that needs more is not
  possible. The expanded code simulates it without further premises. Full
  Mach follows for programs whose executions fit.
-/
import LCC.X86.AsmexpandProof.Static.Simulation
import LCC.X86.AsmexpandProof.OpenCheck

namespace LCC.AsmexpandProof.Static
open Asm Asmgen Asmgenproof Smallstep Ireg

attribute [local instance] origin

variable [Mode]

/-- The end of the expanded program. -/
def Mode.exit (p : Asm.program) : Asm.State → Option Int32 :=
  if Mode.heap then Heap.exitAt (Genv.globalenv p).genv_next else exitResult

/-- The semantics of the expanded program: `Heap.semantics` or `Raw.semantics`. -/
def Mode.semantics (F : Open.Meaning) (H : Raw.Marks) (p : Asm.program) : Semantics :=
  Semantics.ofGenv (Mode.Step F H) (fun s => start p = some s) (fun s r => Mode.exit p s = some r) (Genv.globalenv p)

theorem Mode.semantics_heap (h : Mode.heap = true) (F : Open.Meaning) (H : Raw.Marks) (p : Asm.program) :
    Mode.semantics F H p = Heap.semantics F H p := by
  unfold Mode.semantics Heap.semantics Mode.Step Mode.exit
  simp only [h, if_true]

theorem Mode.semantics_raw (h : Mode.heap = false) (F : Open.Meaning) (H : Raw.Marks) (p : Asm.program) :
    Mode.semantics F H p = Raw.semantics F H p := by
  unfold Mode.semantics Raw.semantics Mode.Step Mode.exit
  simp only [h, Bool.false_eq_true, if_false]

section
variable [ExternalCalls] (p : Mach.program)

/-- Mach whose return addresses are those of the expanded code. -/
@[reducible] def mach : Semantics := Mach.semantics returns p

/-- Mach with `stackLimit` bytes for frames, and proper calls only. -/
def limited : Semantics :=
  Semantics.ofGenv (fun ge s t s' => Mach.Step returns ge s t s' ∧ usage p s' ≤ stackLimit ∧ Proper p s')
    (Mach.InitialState p) Mach.FinalState (Genv.globalenv p)

/-- Every step of an execution of `p` leaves room for one more return
    address on the stack. -/
def Fits : Prop :=
  ∀ s₀ t s t' s', (mach p).initial_state s₀ → (mach p).Star s₀ t s → (mach p).step (mach p).globalenv s t' s' →
    usage p s' ≤ stackLimit

/-- Every call in an execution of `p` is proper. -/
def ProperCalls : Prop :=
  ∀ s₀ t s t' s', (mach p).initial_state s₀ → (mach p).Star s₀ t s → (mach p).step (mach p).globalenv s t' s' →
    Proper p s'
end

/-- The program has a `main` with code. -/
def InternalMain (p : Mach.program) : Prop :=
  ∀ b ef, Genv.find_symbol (Genv.globalenv p) p.prog_main = some b →
    Genv.find_funct_ptr (Genv.globalenv p) b ≠ some (.External ef)

variable {p : Mach.program} {H : Raw.Marks} {xp : Asm.program}

theorem limited_forward [ExternalCalls] (fits : Fits p) (proper : ProperCalls p) : ForwardSimulation (mach p) (limited p) := by
  refine forward_simulation_step (fun _ => rfl)
    (fun s s' => s = s' ∧ ∃ s₀ t, (mach p).initial_state s₀ ∧ (mach p).Star s₀ t s)
    (fun s h => ⟨s, h, rfl, s, E0, h, .refl _⟩) (fun _ _ _ m h => m.1 ▸ h) ?_
  rintro s t s' h _ ⟨rfl, s₀, t₀, init, run⟩
  exact ⟨s', ⟨h, fits _ _ _ _ _ init run h, proper _ _ _ _ _ init run h⟩, rfl, s₀, _, init, star_right _ run h rfl⟩

theorem matches_initial (link : Linked p H xp) (main : InternalMain p) {s : Mach.State} (init : Mach.InitialState p s) :
    ∃ t, start xp = some t ∧ Matches p H xp s t := by
  cases init with
  | initial_state_intro fb m hm hs =>
    cases ha : Mem.alloc m 0 stackSize with
    | mk tm stk =>
    obtain ⟨sh, free⟩ := Shared.initial ha (by decide) (link.narrow m hm) (Genv.initmem_inject p hm)
    have next := Genv.init_mem_genv_next p hm
    obtain ⟨tm', store, sh, _, spare, holds⟩ := sh.push (v := Vnullptr) free (by decide) (by decide)
    have world : World p H xp stk [] stackSize (Mem.flat_inj m.nextblock) m tm' :=
      ⟨next ▸ sh, .nil, fun x h₁ h₂ => spare x (free x h₁ h₂)⟩
    have sp : entryRegs xp (.Vptr stk (POfs.repr (stackSize - 8))) .Vundef (.IR .RSP) =
      .Vptr stk (POfs.repr (stackSize - 8)) := by
      unfold entryRegs
      exact Pregmap.gss ..
    have held : Holds tm' stk (stackSize - 8) (Mach.parent_ra []) := holds
    have pass : Passed (Mem.flat_inj m.nextblock) (Mach.Regmap.init .Vundef)
      (entryRegs xp (.Vptr stk (POfs.repr (stackSize - 8))) .Vundef) := fun r _ => .val_inject_undef _
    have room : 8 ≤ stackSize := by decide
    refine ⟨_, ?_, .entry world room pass sp ?_ held fun ef h => absurd h (main fb ef hs)⟩
    · unfold start
      rw [link.initial m hm]
      have store : Mem.storev Mptr tm (.Vptr stk (POfs.repr (stackSize - 8))) Vnullptr = some tm' := by
        rw [storev_at _ _ _ _ (by decide) (by decide)]
        exact store
      simp only [Option.bind_eq_bind, Option.bind_some, ha, store, Option.pure_def]
    · change Val.inject _ _ (Genv.symbol_address (Genv.globalenv xp) xp.prog_main POfs.zero)
      rw [link.main, Genv.symbol_address, link.symbols, hs]
      have hb : Pos.lt fb m.nextblock := next ▸ (Genv.globalenv p).genv_symb_range hs
      exact .inject_ptr _ _ _ _ _ (sh.globals _ hb) (I64.add_zero _).symm

theorem matches_final (link : Linked p H xp) {s : Mach.State} {t : Asm.State} {r : Int32}
    (h : Matches p H xp s t) (final : Mach.FinalState s r) : Mode.exit xp t = some r := by
  cases final with
  | final_state_intro ms m d r loc res =>
    cases h with
    | @done stk s q j m tm _ rs world regs sp pc =>
      cases loc
      have ax : rs (.IR .RAX) = .Vint r := by
        have h : Val.inject j (ms .AX) (rs (.IR .RAX)) := regs .AX
        rw [res] at h
        generalize rs (.IR .RAX) = w at h ⊢
        cases h
        rfl
      cases world.stack
      cases mode : Mode.heap with
      | true =>
        simp only [Mode.exit, mode, if_true, Heap.exitAt, sp, result]
        rw [if_pos ⟨world.shared.stack.trans link.next.symm, trivial⟩, if_pos (show rs .PC = Vnullptr from pc), ax]
      | false =>
        simp only [Mode.exit, mode, Bool.false_eq_true, if_false, exitResult, sp, result]
        rw [if_pos ⟨world.shared.last mode, trivial⟩, if_pos (show rs .PC = Vnullptr from pc), ax]

theorem expand_limited [ExternalCalls] {F : Open.Meaning} (allowed : Allowed F) (link : Linked p H xp)
    (main : InternalMain p) : ForwardSimulation (limited p) (Mode.semantics F H xp) :=
  forward_simulation_star (fun id => link.senv.2.1 id) (Matches p H xp)
    (fun _ h => matches_initial link main h) (fun _ _ _ m h => matches_final link m h) waits
    fun _ _ _ h _ m => step_mode allowed link h.1 m h.2.1 h.2.2

/-- **The expansion is correct** for programs whose executions fit in the stack. -/
theorem expand_forward [ExternalCalls] {F : Open.Meaning} (allowed : Allowed F) (link : Linked p H xp)
    (main : InternalMain p) (fits : Fits p) (proper : ProperCalls p) : ForwardSimulation (mach p) (Mode.semantics F H xp) :=
  compose_forward_simulations (limited_forward fits proper) (expand_limited allowed link main)

end LCC.AsmexpandProof.Static
