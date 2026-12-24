/-
  Expansion correctness, from Mach to expanded assembly.

  `limited` is Mach with `N` bytes of stack: a step that needs more is not
  possible. Its programs are simulated by expanded code without further
  premises. Full Mach follows for programs whose executions fit.
-/
import LCC.AArch64.ExpandSimulation

namespace LCC.AArch64.Expand
open Asm Asmgen Smallstep

attribute [local instance] undefinedOrigin

variable [Caller]

section
variable [ExternalCalls] (abi : Archi.AbiKind) (syms : Symbols) (N : Int) (p : Mach.program)

/-- Mach whose return addresses are those of expanded code. -/
@[reducible] def mach : Semantics := Mach.semantics abi (return_address syms abi) p

/-- Mach with at most `N` bytes of stack. -/
def limited : Semantics :=
  Semantics.ofGenv (fun ge s t s' => Mach.Step abi (return_address syms abi) ge s t s' ∧ usage abi p s' ≤ N)
    (Mach.InitialState p) Mach.FinalState (LCC.Genv.globalenv p)

/-- Every reachable state of `p` uses at most `N` bytes of stack. -/
def Fits : Prop :=
  ∀ s₀ t s, (mach abi syms p).initial_state s₀ → (mach abi syms p).Star s₀ t s → usage abi p s ≤ N
end

variable [ExternalCalls] {abi : Archi.AbiKind} {syms : Symbols} {N : Int} {p : Mach.program}
    {tp xp : Asm.Program}

theorem limited_forward (fits : Fits abi syms N p) :
    ForwardSimulation (mach abi syms p) (limited abi syms N p) := by
  refine forward_simulation_step (fun _ => rfl)
    (fun s s' => s = s' ∧ ∃ s₀ t, (mach abi syms p).initial_state s₀ ∧ (mach abi syms p).Star s₀ t s)
    (fun s h => ⟨s, h, rfl, s, E0, h, .refl _⟩) (fun _ _ _ m h => m.1 ▸ h) ?_
  rintro s t s' h _ ⟨rfl, s₀, t₀, init, run⟩
  have run' : (mach abi syms p).Star s₀ (t₀ ** t) s' := star_right _ run h rfl
  exact ⟨s', ⟨h, fits _ _ _ init run'⟩, rfl, s₀, _, init, run'⟩

omit [ExternalCalls] in
theorem matches_initial (link : Linked syms abi p xp) {s : Mach.State} (init : Mach.InitialState p s) :
    ∃ t, Expanded.InitialState N xp t ∧ Matches syms abi p xp N s t := by
  cases init with
  | initial_state_intro fb m hm hs =>
    cases ha : Mem.alloc m 0 N with
    | mk tm stk =>
    obtain ⟨sh, free⟩ := Shared.initial ha (LCC.Genv.initmem_inject p hm)
    have next := LCC.Genv.init_mem_genv_next p hm
    refine ⟨_, .intro m tm stk (link.initial m hm) ha, .entry (stk := stk) (q := N)
      ⟨next ▸ sh, .nil, free⟩ (fun r => ?_) (fun c => .inl ?_) rfl
      ⟨.Vptr fb POfs.zero, ?_, ?_⟩ rfl⟩
    · exact .val_inject_undef _
    · simp [Asm.set]
    · have hb : Pos.lt fb m.nextblock := next ▸ (LCC.Genv.globalenv p).genv_symb_range hs
      exact .inject_ptr _ _ _ _ _ (sh.globals _ hb) (I64.add_zero _).symm
    · change LCC.Genv.symbol_address (LCC.Genv.globalenv xp) xp.prog_main POfs.zero = _
      rw [link.main, LCC.Genv.symbol_address, link.symbols, hs, Expanded.enter_function]

omit [ExternalCalls] in
theorem matches_final {s : Mach.State} {t : State} {r : Int32}
    (h : Matches syms abi p xp N s t) (final : Mach.FinalState s r) : Expanded.FinalState t r := by
  cases final with
  | final_state_intro ms m d r loc res =>
    cases h with
    | done world regs fl sp pc =>
      cases loc
      have h : ∀ (j : Meminj) v, Val.inject j (ms .R0) v → v = .Vint r := by
        rw [res]
        intro _ v h
        cases h
        rfl
      exact .intro _ _ _ pc (h _ _ (regs .R0))

theorem expand_limited (rel : Relocation) (link : Linked syms abi p xp)
    (cover : ∀ fb f tf, LCC.Genv.find_funct_ptr (LCC.Genv.globalenv p) fb = some (.Internal f) →
      transf_function syms f = .ok tf → ∀ i ∈ tf.fn_code, covered i = true)
    (al : N % 16 = 0) (pos : 0 ≤ N) (small : N ≤ POfs.max_unsigned) :
    ForwardSimulation (limited abi syms (N - Expanded.libraryStack) p) (Expanded.semantics abi rel N xp) :=
  forward_simulation_star (fun id => link.senv.2.1 id) (Matches syms abi p xp N)
    (fun _ h => matches_initial link h) (fun _ _ _ m h => matches_final m h) waits
    fun _ _ _ h _ m => step_run rel link cover al pos small h.1 m h.2

end LCC.AArch64.Expand
