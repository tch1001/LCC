/-
  External functions that write memory, such as `memcpy` and `strcpy`.

  In `Open.semantics` an external function has a result and events, but no
  effect on the memory. Here it also has a list of bytes that it writes. It
  runs on the memory in which the bytes of the stack that belong to no active
  function have no permission: the free part, its own return address and that
  of `main`. So it neither reads nor writes them. Everything else is as in
  `Heap.semantics`.
-/
import LCC.X86.AsmexpandProof.Heap

namespace LCC.AsmexpandProof
open Asm

/-- The bytes at offsets of one block which satisfy a test have no permission. -/
def conceal (b : Block) (lost : Int → Bool) (m : Mem) : Mem where
  mem_contents := m.mem_contents
  mem_access := PMap.set b (fun o k => if lost o then none else PMap.get b m.mem_access o k) m.mem_access
  nextblock := m.nextblock
  access_max b' o := by
    rw [PMap.gsspec]
    split
    · dsimp only
      split
      · trivial
      · exact m.access_max b o
    · exact m.access_max b' o
  nextblock_noaccess b' o k h := by
    rw [PMap.gsspec]
    split
    · next e =>
      dsimp only
      rw [m.nextblock_noaccess b o k (e ▸ h), ite_self]
    · exact m.nextblock_noaccess b' o k h
  contents_default := m.contents_default

theorem conceal_perm {b b' : Block} {lost : Int → Bool} {m : Mem} {o : Int} {k : PermKind} {p : Permission} :
    Mem.perm (conceal b lost m) b' o k p ↔ ¬(b' = b ∧ lost o = true) ∧ Mem.perm m b' o k p := by
  unfold Mem.perm
  change Mem.perm_order' (PMap.get b' (PMap.set b _ m.mem_access) o k) p ↔ _
  rw [PMap.gsspec]
  split
  · next e =>
    subst e
    dsimp only
    split
    · next l => exact ⟨fun h => (nomatch h), fun h => absurd ⟨rfl, l⟩ h.1⟩
    · next l => exact ⟨fun h => ⟨fun c => l c.2, h⟩, fun h => h.2⟩
  · next e => exact ⟨fun h => ⟨fun c => e c.1, h⟩, fun h => h.2⟩

/-- What is read in the smaller memory is there in the larger one. -/
theorem conceal_loadbytes {b b' : Block} {lost : Int → Bool} {m : Mem} {o n : Int} {l : List Memval}
    (h : Mem.loadbytes (conceal b lost m) b' o n = some l) : Mem.loadbytes m b' o n = some l := by
  have range := Mem.loadbytes_range_perm _ _ _ _ _ h
  unfold Mem.loadbytes at h ⊢
  rw [if_pos range] at h
  rw [if_pos (show Mem.range_perm m b' o (o + n) .Cur .Readable from fun i hi => (conceal_perm.mp (range i hi)).2)]
  exact h

/-- Bytes for an address. -/
abbrev Patch := Block × Int × List Memval

/-- The writes, from the first to the last. -/
def patch : List Patch → Mem → Option Mem
  | [], m => some m
  | (b, o, ys) :: ws, m => (Mem.storebytes m b o ys).bind (patch ws)

theorem patch_cons {b : Block} {o : Int} {ys : List Memval} {ws : List Patch} {m m' : Mem} :
    patch ((b, o, ys) :: ws) m = some m' ↔ ∃ m₁, Mem.storebytes m b o ys = some m₁ ∧ patch ws m₁ = some m' :=
  Option.bind_eq_some_iff

/-- Result, writes and events of external functions, by name and signature. -/
abbrev Open.Change := String → Signature → List Val → Mem → Option (Val × List Patch × Trace)

/-- Without functions that change nothing. -/
def Open.silent : Open.Meaning := fun _ _ _ _ => none

namespace Write

/-- What the function sees of the memory. -/
def seen (b : Block) (sp : Ptrofs) (m : Mem) : Mem := conceal b (Open.hidden (POfs.unsigned sp)) m

/-- A call, from the entry of the function to the return address. The writes
    must be possible in the memory that the function sees. -/
def serve (G : Open.Change) (name : String) (sg : Signature) (rs : regset) (m : Mem) : Option (Asm.State × Trace) :=
  match rs (.IR .RSP) with
  | .Vptr b sp =>
    match (Open.places sg).bind fun ps => ps.mapM (Open.Place.read rs m b sp) with
    | some vs =>
      if Open.Ready sg rs sp ∧ Open.typed vs (proj_sig_args sg) = true then
        match G name sg vs (seen b sp m) with
        | some (v, ws, t) =>
          match patch ws (seen b sp m), patch ws m, Mem.loadv Mptr m (.Vptr b sp) with
          | some _, some m', some ra => some (Open.resumed (Open.outcome sg) v ra b sp rs m', t)
          | _, _, _ => none
        | none => none
      else none
    | none => none
  | _ => none

theorem serve_iff {G : Open.Change} {name : String} {sg : Signature} {rs : regset} {m : Mem} {s' : Asm.State} {t : Trace} :
    serve G name sg rs m = some (s', t) ↔ ∃ b sp ps vs v ws m₀ m' ra, rs (.IR .RSP) = .Vptr b sp ∧
      Open.places sg = some ps ∧ ps.mapM (Open.Place.read rs m b sp) = some vs ∧ Open.Ready sg rs sp ∧
      Val.has_type_list vs (proj_sig_args sg) ∧ G name sg vs (seen b sp m) = some (v, ws, t) ∧
      patch ws (seen b sp m) = some m₀ ∧ patch ws m = some m' ∧ Mem.loadv Mptr m (.Vptr b sp) = some ra ∧
      s' = Open.resumed (Open.outcome sg) v ra b sp rs m' := by
  constructor
  · intro h
    unfold serve at h
    split at h
    · next b sp hs =>
      split at h
      · next vs hv =>
        obtain ⟨ps, hp, hv⟩ := Option.bind_eq_some_iff.mp hv
        split at h
        · next ready =>
          split at h
          · next v ws t' run =>
            split at h
            · next m₀ m' ra h₁ h₂ h₃ =>
              cases h
              exact ⟨b, sp, ps, vs, v, ws, m₀, m', ra, hs, hp, hv, ready.1, Open.typed_iff.mp ready.2, run, h₁, h₂, h₃, rfl⟩
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  · rintro ⟨b, sp, ps, vs, v, ws, m₀, m', ra, hs, hp, hv, ready, typed, run, h₁, h₂, h₃, rfl⟩
    unfold serve
    rw [hs]
    dsimp only
    rw [hp]
    dsimp only [Option.bind_some]
    rw [hv]
    dsimp only
    rw [if_pos ⟨ready, Open.typed_iff.mpr typed⟩, run]
    dsimp only
    rw [h₁, h₂, h₃]

def tick (G : Open.Change) (H : Raw.Marks) (ge : genv) : Asm.State → Option (Asm.State × Trace)
  | .State rs m =>
    match Open.entered ge rs with
    | some (name, sg) => serve G name sg rs m
    | none => Heap.tick Open.silent H ge (.State rs m)

def Step (G : Open.Change) (H : Raw.Marks) (ge : genv) (s : Asm.State) (t : Trace) (s' : Asm.State) : Prop :=
  tick G H ge s = some (s', t)

/-- Startup and termination are those of `Heap.semantics`. -/
def semantics (G : Open.Change) (H : Raw.Marks) (p : Asm.program) : Smallstep.Semantics :=
  Smallstep.Semantics.ofGenv (Step G H) (fun s => start p = some s)
    (fun s r => exitAt (Genv.globalenv p).genv_next s = some r) (Genv.globalenv p)

variable {G : Open.Change} {H : Raw.Marks} {ge : genv} {rs : regset} {m : Mem} {s' : Asm.State} {t : Trace}

theorem tick_heap (h : Open.entered ge rs = none) :
    tick G H ge (.State rs m) = Heap.tick Open.silent H ge (.State rs m) := by
  simp only [tick, h]

theorem tick_inv (h : tick G H ge (.State rs m) = some (s', t)) :
    (Open.entered ge rs = none ∧ Heap.tick Open.silent H ge (.State rs m) = some (s', t)) ∨
    ∃ name sg, Open.entered ge rs = some (name, sg) ∧ serve G name sg rs m = some (s', t) := by
  unfold tick at h
  dsimp only at h
  split at h
  · next name sg he => exact .inr ⟨name, sg, he, h⟩
  · exact .inl ⟨by assumption, h⟩

/-- A step of `Heap.semantics` that is not a call of a foreign function is one here. -/
theorem of_heap {s : Asm.State} (h : Heap.Step Open.silent H ge s t s') : Step G H ge s t s' := by
  cases s with
  | State rs m =>
  cases e : Open.entered ge rs with
  | none => exact (tick_heap e).trans h
  | some x =>
    exfalso
    obtain ⟨name, sg⟩ := x
    obtain ⟨b, ef, pc, fn, known⟩ := Open.entered_iff.mp e
    rcases Heap.tick_inv h with ⟨_, h⟩ | ⟨ef', here, _⟩
    · rcases Raw.tick_inv h with h | ⟨_, _, _, _, h, _⟩
      · simp only [Open.tick, e] at h
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, call, _⟩ := Open.answer_inv h
        cases call
      · obtain ⟨b', _, f, _, _, pc', _, fn', _⟩ := Raw.copyAt_some h
        rw [pc] at pc'
        cases pc'
        rw [fn] at fn'
        cases fn'
    · obtain ⟨alloc, b', pc', fn'⟩ := Heap.served_iff.mp here
      rw [pc] at pc'
      cases pc'
      rw [fn] at fn'
      cases fn'
      cases ef <;> first | contradiction | cases known

theorem star_of_heap {s u : Asm.State} (h : Smallstep.Star (Heap.Step Open.silent H) ge s t u) :
    Smallstep.Star (Step G H) ge s t u := by
  induction h with
  | refl => exact .refl _
  | step h _ e ih => exact .step (of_heap h) ih e

theorem plus_of_heap {s u : Asm.State} (h : Smallstep.Plus (Heap.Step Open.silent H) ge s t u) :
    Smallstep.Plus (Step G H) ge s t u := by
  cases h with
  | left h r e => exact .left (of_heap h) (star_of_heap r) e

theorem deterministic (G : Open.Change) (H : Raw.Marks) (p : Asm.program) : SemDeterministic (semantics G H p) := by
  constructor
  · intro _ _ _ _ _ h h'
    have := Option.some.inj ((show tick G H _ _ = some _ from h).symm.trans h')
    cases this
    exact ⟨rfl, rfl⟩
  · intro _ _ h h'
    exact Option.some.inj ((show start p = some _ from h).symm.trans h')
  · intro s _ _ h h'
    exact Option.some.inj ((show exitAt _ s = some _ from h).symm.trans h')
  · intro s r h t s' hn
    cases s with
    | State rs m =>
    have pc := Heap.exitAt_pc (show exitAt _ (.State rs m) = some r from h)
    have hn : tick G H (Genv.globalenv p) (.State rs m) = some (s', t) := hn
    have no : Open.entered (Genv.globalenv p) rs = none := by
      unfold Open.entered Open.arrived
      rw [pc]
      rfl
    rw [tick_heap no] at hn
    exact (Heap.deterministic Open.silent H p).det_final_nostep _ r h t s' hn

end Write
end LCC.AsmexpandProof
