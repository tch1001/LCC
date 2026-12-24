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

/-- The end of the program: the return to the outer sentinel, with the top
    of the stack in the block `b`. -/
def exitAt (b : Block) : Asm.State → Option Int32
  | s@(.State rs _) =>
    match rs (.IR .RSP) with
    | .Vptr b' ofs => if b' = b ∧ ofs = POfs.repr stackSize then result s else none
    | _ => none

/-- The stack is the first block after the global variables. -/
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

/-- A step of `Raw.semantics` is one here, since it does not know the two functions. -/
theorem of_raw {s : Asm.State} (h : Raw.Step F H ge s t s') : Step F H ge s t s' := by
  cases s with
  | State rs m =>
  refine (tick_raw ?_).trans h
  cases e : served ge rs with
  | none => rfl
  | some ef =>
    obtain ⟨alloc, b, hp, hf⟩ := served_iff.mp e
    rcases Raw.tick_inv h with h | ⟨_, _, _, _, h, _⟩
    · have at_ : Open.arrived ge rs = some ef := Open.arrived_iff.mpr ⟨b, hp, hf⟩
      have no : Open.foreign ef = none ∧ Open.helper ef = none := by cases ef <;> first | contradiction | exact ⟨rfl, rfl⟩
      rcases Open.tick_inv h with ⟨h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩
      · obtain ⟨b', _, f, _, _, _, hp', hf', _⟩ := tick_internal h
        rw [hp] at hp'
        cases hp'
        rw [hf] at hf'
        cases hf'
      · simp only [Open.entered, at_, Option.bind_some, no.1] at h
        contradiction
      · simp only [Open.assisted, at_, Option.bind_some, no.2] at h
        contradiction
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

theorem served_none (h : rs .PC = Vnullptr) : served ge rs = none := by
  cases e : served ge rs with
  | none => rfl
  | some ef =>
    obtain ⟨_, b, hp, _⟩ := served_iff.mp e
    rw [h] at hp
    cases hp

theorem exitAt_pc {b : Block} {r : Int32} (h : exitAt b (.State rs m) = some r) : rs .PC = Vnullptr := by
  simp only [exitAt] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  simp only [result] at h
  split at h
  · assumption
  · contradiction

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
    simp only [Open.tick, Open.entered, Open.assisted, no, Option.bind_none, stop, Option.map_none] at hn
    contradiction

end LCC.AsmexpandProof.Heap
