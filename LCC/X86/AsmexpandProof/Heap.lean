/-
  `malloc` and `free`.

  The external functions of `Open.semantics` see the memory and do not
  change it. The two functions of this module do. They have the effect that
  CompCert gives them: a new block with its size in a header, and a block
  that is given back. As any function, they may use the free part of the
  stack.

  A program with allocations has more than one block above the global
  variables, and the stack is the first of them. Everywhere else a step is
  one of `Raw.semantics`.

  `Raw.semantics` has the two functions as the C library implements them:
  there, `free` accepts only addresses that are the start of a block. Its
  steps are steps here (`of_raw`), and the converse holds in every state
  that is not `Misused`.
-/
import LCC.X86.AsmexpandProof.Raw
import LCC.Target.ExternalMemory

namespace LCC.AsmexpandProof.Heap
open Asm

def allocator : ExternalFunction → Bool
  | .EF_malloc | .EF_free => true
  | _ => false

/-- The result and the memory after the call. -/
def act : ExternalFunction → List Val → Mem → Option (Val × Mem)
  | .EF_malloc, [v], m => Target.ExternalMemory.malloc Target.built m v
  | .EF_free, [v], m => (Target.ExternalMemory.release Target.built m v).map (.Vundef, ·)
  | _, _, _ => none

/-- **This is the effect that CompCert gives them.** -/
theorem act_iff [ExternalCalls] {ef : ExternalFunction} (h : allocator ef = true) {ge : Senv.T} {vs : List Val}
    {m m' : Mem} {v : Val} : act ef vs m = some (v, m') ↔ external_call ef ge vs m E0 v m' := by
  cases ef <;> try contradiction
  · match vs with
    | [w] => exact Target.ExternalMemory.malloc_built ge m w v m'
    | [] => exact ⟨nofun, fun h => by cases h⟩
    | _ :: _ :: _ => exact ⟨nofun, fun h => by cases h⟩
  · match vs with
    | [w] =>
      constructor
      · intro h
        obtain ⟨u, hu, e⟩ := Option.map_eq_some_iff.mp h
        cases e
        exact (Target.ExternalMemory.release_built ge m w m').mp hu
      · intro h
        have : v = .Vundef := by cases h <;> rfl
        subst this
        exact Option.map_eq_some_iff.mpr ⟨m', (Target.ExternalMemory.release_built ge m w m').mpr h, rfl⟩
    | [] => exact ⟨nofun, fun h => by cases h⟩
    | _ :: _ :: _ => exact ⟨nofun, fun h => by cases h⟩

theorem silent [ExternalCalls] {ef : ExternalFunction} (h : allocator ef = true) {ge : Senv.T} {vs : List Val}
    {m m' : Mem} {v : Val} {t : Trace} (call : external_call ef ge vs m t v m') : t = E0 := by
  cases ef <;> try contradiction
  all_goals cases call <;> rfl

/-- A call, from the entry of the function to the return address. -/
def serve (ef : ExternalFunction) (rs : regset) (m : Mem) : Option Asm.State :=
  match rs (.IR .RSP) with
  | .Vptr b sp =>
    match (Open.places (ef_sig ef)).bind fun ps => ps.mapM (Open.Place.read rs m b sp) with
    | some vs =>
      if Open.Ready (ef_sig ef) rs sp then
        match act ef vs m, Mem.loadv Mptr m (.Vptr b sp) with
        | some (v, m'), some ra => some (Open.resumed (Open.outcome (ef_sig ef)) v ra b sp rs m')
        | _, _ => none
      else none
    | none => none
  | _ => none

/-- The function at the program counter, if it is one of the two. -/
def served (ge : genv) (rs : regset) : Option ExternalFunction := (Open.arrived ge rs).filter allocator

def tick (F : Open.Meaning) (H : Raw.Marks) (ge : genv) : Asm.State → Option (Asm.State × Trace)
  | .State rs m =>
    match served ge rs with
    | some ef => (serve ef rs m).map (·, E0)
    | none => Raw.tick F H ge (.State rs m)

def Step (F : Open.Meaning) (H : Raw.Marks) (ge : genv) (s : Asm.State) (t : Trace) (s' : Asm.State) : Prop :=
  tick F H ge s = some (s', t)

def semantics (F : Open.Meaning) (H : Raw.Marks) (p : Asm.program) : Smallstep.Semantics :=
  Smallstep.Semantics.ofGenv (Step F H) (fun s => start p = some s)
    (fun s r => exitAt (Genv.globalenv p).genv_next s = some r) (Genv.globalenv p)

variable {F : Open.Meaning} {H : Raw.Marks} {ge : genv} {rs : regset} {m : Mem} {s' : Asm.State} {t : Trace}

theorem served_iff {ef : ExternalFunction} : served ge rs = some ef ↔ allocator ef = true ∧
    ∃ b, rs .PC = .Vptr b POfs.zero ∧ Genv.find_funct_ptr ge b = some (.External ef) := by
  unfold served
  rw [Option.filter_eq_some_iff, Open.arrived_iff, and_comm]

theorem tick_raw (h : served ge rs = none) : tick F H ge (.State rs m) = Raw.tick F H ge (.State rs m) := by
  simp only [tick, h]

theorem tick_inv (h : tick F H ge (.State rs m) = some (s', t)) :
    (served ge rs = none ∧ Raw.tick F H ge (.State rs m) = some (s', t)) ∨
    ∃ ef, served ge rs = some ef ∧ serve ef rs m = some s' ∧ t = E0 := by
  unfold tick at h
  dsimp only at h
  split at h
  · next ef he =>
    obtain ⟨u, hu, e⟩ := Option.map_eq_some_iff.mp h
    cases e
    exact .inr ⟨ef, he, hu, rfl⟩
  · exact .inl ⟨by assumption, h⟩

private theorem read_one (m : Mem) (b : Block) (sp : Ptrofs) {ef : ExternalFunction} (h : allocator ef = true) :
    (Open.places (ef_sig ef)).bind (fun ps => ps.mapM (Open.Place.read rs m b sp)) = some [rs (.IR .RDI)] := by
  cases ef <;> try contradiction
  all_goals rfl

private theorem kinds {ef : ExternalFunction} (h : allocator ef = true) : ef = .EF_malloc ∨ ef = .EF_free := by
  cases ef <;> first | contradiction | exact .inl rfl | exact .inr rfl

private theorem fixed {ef : ExternalFunction} (h : allocator ef = true) :
    (ef_sig ef).sig_cc.cc_vararg.isSome = true → ∃ n : Fin 9, rs (.IR .RAX) = .Vint (I32.repr n) := by
  cases ef <;> first | contradiction | exact fun h => nomatch h

private theorem release_undef {vs : List Val} {v : Val} {m' : Mem} (ge : genv)
    (h : Open.release vs m = some (v, m')) : v = .Vundef := by
  have sem := Open.release_sem (ge := Genv.to_senv ge) h
  cases sem <;> rfl

/-- A call in `Raw.semantics` is one here. -/
theorem serve_manage (ge : genv) {ef : ExternalFunction} {sg : Signature} {f : List Val → Mem → Option (Val × Mem)}
    (is : Open.manager ef = some (sg, f)) (h : Open.manage sg f rs m = some (s', t)) :
    allocator ef = true ∧ serve ef rs m = some s' ∧ t = E0 := by
  obtain ⟨b, sp, v, m', ra, stack, align, run, load, rfl, rfl⟩ := Open.manage_inv h
  have key : allocator ef = true ∧ sg = ef_sig ef ∧ act ef [rs (.IR .RDI)] m = some (v, m') := by
    rcases Open.manager_cases is with ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> cases e
    · exact ⟨rfl, rfl, (Target.ExternalMemory.malloc_built (Genv.to_senv ge) m _ v m').mpr (Open.allocate_sem run)⟩
    · have sem := Open.release_sem (ge := Genv.to_senv ge) run
      cases release_undef ge run
      exact ⟨rfl, rfl, Option.map_eq_some_iff.mpr ⟨m', (Target.ExternalMemory.release_built _ m _ m').mpr sem, rfl⟩⟩
  obtain ⟨alloc, rfl, run⟩ := key
  refine ⟨alloc, ?_, rfl⟩
  have ready : Open.Ready (ef_sig ef) rs sp := ⟨align, fixed alloc⟩
  unfold serve
  rw [stack]
  dsimp only
  rw [read_one m b sp alloc]
  dsimp only
  rw [if_pos ready, run, load]

/-- A step of `Raw.semantics` is one here. -/
theorem of_raw {s : Asm.State} (h : Raw.Step F H ge s t s') : Step F H ge s t s' := by
  cases s with
  | State rs m =>
  cases e : served ge rs with
  | none => exact (tick_raw e).trans h
  | some ef =>
    obtain ⟨alloc, b, hp, hf⟩ := served_iff.mp e
    rcases Raw.tick_inv h with h | ⟨_, _, _, _, h, _⟩
    · have at_ : Open.arrived ge rs = some ef := Open.arrived_iff.mpr ⟨b, hp, hf⟩
      have no : Open.foreign ef = none ∧ Open.helper ef = none := by cases ef <;> first | contradiction | exact ⟨rfl, rfl⟩
      rcases Open.tick_inv h with ⟨h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, run⟩
      · obtain ⟨b', _, f, _, _, _, hp', hf', _⟩ := tick_internal h
        rw [hp] at hp'
        cases hp'
        rw [hf] at hf'
        cases hf'
      · simp only [Open.entered, at_, Option.bind_some, no.1] at h
        contradiction
      · simp only [Open.assisted, at_, Option.bind_some, no.2] at h
        contradiction
      · simp only [Open.managed, at_, Option.bind_some] at h
        obtain ⟨_, served, rfl⟩ := serve_manage ge h run
        change tick F H ge (.State rs m) = _
        unfold tick
        dsimp only
        rw [e]
        exact Option.map_eq_some_iff.mpr ⟨_, served, rfl⟩
    · obtain ⟨b', _, f, _, _, hp', _, hf', _⟩ := Raw.copyAt_some h
      rw [hp] at hp'
      cases hp'
      rw [hf] at hf'
      cases hf'

theorem star_of_raw {s u : Asm.State} (h : Smallstep.Star (Raw.Step F H) ge s t u) : Smallstep.Star (Step F H) ge s t u := by
  induction h with
  | refl => exact .refl _
  | step h _ e ih => exact .step (of_raw h) ih e

theorem plus_of_raw {s u : Asm.State} (h : Smallstep.Plus (Raw.Step F H) ge s t u) : Smallstep.Plus (Step F H) ge s t u := by
  cases h with
  | left h r e => exact .left (of_raw h) (star_of_raw r) e

/-- The program is at the entry of `free` with an argument that is no null
    pointer and not the start of a block from `malloc`. -/
def Misused (ge : genv) : Asm.State → Prop
  | .State rs m => served ge rs = some .EF_free ∧ Open.release [rs (.IR .RDI)] m = none

/-- **In every other state a step is one of `Raw.semantics`.** -/
theorem raw_or_misused {s : Asm.State} (h : Step F H ge s t s') : Raw.Step F H ge s t s' ∨ Misused ge s := by
  cases s with
  | State rs m =>
  rcases tick_inv h with ⟨_, h⟩ | ⟨ef, here, run, rfl⟩
  · exact .inl h
  obtain ⟨alloc, fb, pc, fn⟩ := served_iff.mp here
  have at_ : Open.arrived ge rs = some ef := Open.arrived_iff.mpr ⟨fb, pc, fn⟩
  have no : Open.foreign ef = none ∧ Open.helper ef = none := by cases ef <;> first | contradiction | exact ⟨rfl, rfl⟩
  cases stack : rs (.IR .RSP) with
  | Vptr b sp =>
    unfold serve at run
    rw [stack] at run
    dsimp only at run
    rw [read_one m b sp alloc] at run
    dsimp only at run
    split at run
    case isFalse => cases run
    next ready =>
    split at run
    case h_2 => cases run
    next v m' ra done load =>
    cases run
    have go : ∀ f, Open.manager ef = some (ef_sig ef, f) → f [rs (.IR .RDI)] m = some (v, m') →
        Raw.Step F H ge (.State rs m) E0 (Open.resumed (Open.outcome (ef_sig ef)) v ra b sp rs m') := by
      intro f is run
      refine Raw.step_external pc fn ?_
      have run : Open.manage (ef_sig ef) f rs m =
          some (Open.resumed (Open.outcome (ef_sig ef)) v ra b sp rs m', E0) := by
        unfold Open.manage
        rw [stack]
        dsimp only
        rw [if_pos ready.1, run, load]
      change Open.tick F _ _ = _
      simp only [Open.tick, Open.entered, Open.assisted, Open.managed, at_, Option.bind_some, no.1, no.2, is]
      exact run
    rcases kinds alloc with rfl | rfl
    · exact .inl (go Open.allocate rfl (Open.allocate_iff.mp
        ((Target.ExternalMemory.malloc_built (Genv.to_senv ge) m _ v m').mp done)).1)
    · cases is : Open.release [rs (.IR .RDI)] m with
      | none => exact .inr ⟨here, is⟩
      | some r =>
        obtain ⟨u, hu, e⟩ := Option.map_eq_some_iff.mp done
        cases e
        obtain ⟨w, m''⟩ := r
        cases release_undef ge is
        cases hu.symm.trans ((Target.ExternalMemory.release_built (Genv.to_senv ge) m _ m'').mpr (Open.release_sem is))
        exact .inl (go Open.release rfl is)
  | _ => unfold serve at run; rw [stack] at run; contradiction

theorem star_raw {s u : Asm.State} (h : Smallstep.Star (Step F H) ge s t u) :
    Smallstep.Star (Raw.Step F H) ge s t u ∨ ∃ t' v, Smallstep.Star (Raw.Step F H) ge s t' v ∧ Misused ge v := by
  induction h with
  | refl => exact .inl (.refl _)
  | step h _ e ih =>
    rcases raw_or_misused h with h | bad
    · rcases ih with ih | ⟨_, v, ih, bad⟩
      · exact .inl (.step h ih e)
      · exact .inr ⟨_, v, .step h ih rfl, bad⟩
    · exact .inr ⟨E0, _, .refl _, bad⟩

theorem served_none (h : rs .PC = Vnullptr) : served ge rs = none := by
  cases e : served ge rs with
  | none => rfl
  | some ef =>
    obtain ⟨_, b, hp, _⟩ := served_iff.mp e
    rw [h] at hp
    cases hp

theorem exitAt_pc {b : Block} {r : Int32} (h : exitAt b (.State rs m) = some r) : rs .PC = Vnullptr := (exitAt_iff.mp h).1

theorem deterministic (F : Open.Meaning) (H : Raw.Marks) (p : Asm.program) : SemDeterministic (semantics F H p) := by
  constructor
  · intro _ _ _ _ _ h h'
    have := Option.some.inj ((show tick F H _ _ = some _ from h).symm.trans h')
    cases this
    exact ⟨rfl, rfl⟩
  · intro _ _ h h'
    exact Option.some.inj ((show start p = some _ from h).symm.trans h')
  · intro s _ _ h h'
    exact Option.some.inj ((show exitAt _ s = some _ from h).symm.trans h')
  · intro s r h t s' hn
    cases s with
    | State rs m =>
    have pc := exitAt_pc (show exitAt _ (.State rs m) = some r from h)
    have hn : tick F H (Genv.globalenv p) (.State rs m) = some (s', t) := hn
    rw [tick_raw (served_none pc), Raw.tick_open (Raw.copyAt_none fun b o e => by rw [pc] at e; cases e)] at hn
    have no : Open.arrived (Genv.globalenv p) rs = none := by
      unfold Open.arrived
      rw [pc]
      rfl
    have stop : AsmexpandProof.tick exec (Genv.globalenv p) (.State rs m) = none := by
      simp only [AsmexpandProof.tick, pc]
      rfl
    simp only [Open.tick, Open.entered, Open.assisted, Open.managed, no, Option.bind_none, stop, Option.map_none] at hn
    contradiction

/-- A program that ends in `Raw.semantics` ends here in the same way. -/
theorem terminates_of_raw {p : Asm.program} {r : Int32} (h : ProgramBehaves (Raw.semantics F H p) (.Terminates t r)) :
    ProgramBehaves (semantics F H p) (.Terminates t r) := by
  cases h with
  | program_runs s _ init run =>
    cases run with
    | state_terminates _ _ _ star final =>
      exact .program_runs (L := semantics F H p) s _ init (.state_terminates _ _ _ (star_of_raw (F := F) star) final)

/-- A program that ends here ends in `Raw.semantics` in the same way, unless
    it gives `free` an address that is not the start of a block. -/
theorem terminates_raw {p : Asm.program} {r : Int32} (h : ProgramBehaves (semantics F H p) (.Terminates t r)) :
    ProgramBehaves (Raw.semantics F H p) (.Terminates t r) ∨
    ∃ s t' u, start p = some s ∧ Smallstep.Star (Raw.Step F H) (Genv.globalenv p) s t' u ∧ Misused (Genv.globalenv p) u := by
  cases h with
  | program_runs s _ init run =>
    cases run with
    | state_terminates _ _ _ star final =>
      rcases star_raw star with star | ⟨t', u, star, bad⟩
      · exact .inl (.program_runs (L := Raw.semantics F H p) s _ init (.state_terminates _ _ _ star final))
      · exact .inr ⟨s, t', u, init, star, bad⟩

end LCC.AsmexpandProof.Heap
