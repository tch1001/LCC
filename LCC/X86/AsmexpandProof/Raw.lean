/-
  Copies of bytes that are not a value.

  The compiler copies a small structure with loads into RCX and stores from
  it. The machine moves every byte, whatever it holds: the padding of the
  structure, half of a pointer, or memory that was never written. Registers
  of the Asm model hold values, and such bytes have none, so that a load
  followed by a store loses them.

  The semantics of this module runs the load and the store of such a copy
  in one step, which moves the bytes and leaves the register undefined. The
  positions of the copies are a parameter. Everywhere else a step is one of
  `Open.semantics`, and without marked positions the two semantics are the
  same.
-/
import LCC.X86.AsmexpandProof.OpenCheck

namespace LCC.AsmexpandProof.Raw
open Asm

/-- Positions in the code of a block where a copy starts. -/
abbrev Marks := Block → Int → Bool

/-- A load and a store of the same number of bytes through one register:
    the register, the two addresses and the size. -/
def pair : Instruction → Instruction → Option (ireg × addrmode × addrmode × Nat)
  | .Pmovq_rm r a, .Pmovq_mr b r' => if r = r' then some (r, a, b, 8) else none
  | .Pmovl_rm r a, .Pmovl_mr b r' => if r = r' then some (r, a, b, 4) else none
  | .Pmovw_rm r a, .Pmovw_mr b r' => if r = r' then some (r, a, b, 2) else none
  | .Pmovb_rm r a, .Pmovb_mr b r' => if r = r' then some (r, a, b, 1) else none
  | _, _ => none

/-- Both instructions at once. The address of the store is that after the
    load, so that it cannot use the register. -/
def copy (ge : genv) (r : ireg) (a b : addrmode) (w : Nat) (rs : regset) (m : Mem) : Option Asm.State :=
  let rs' := Pregmap.set (.IR r) .Vundef rs
  match eval_addrmode ge a rs, eval_addrmode ge b rs' with
  | .Vptr sb so, .Vptr db d => do
    let bytes ← Mem.loadbytes m sb (POfs.unsigned so) w
    let m' ← Mem.storebytes m db (POfs.unsigned d) bytes
    some (.State (nextinstr (nextinstr rs')) m')
  | _, _ => none

/-- The copy that starts at the program counter. -/
def copyAt (H : Marks) (ge : genv) (rs : regset) : Option (ireg × addrmode × addrmode × Nat) :=
  match rs .PC with
  | .Vptr b o =>
    if H b (POfs.unsigned o) then
      match Genv.find_funct_ptr ge b with
      | some (.Internal f) =>
        match find_instr (POfs.unsigned o) f.fn_code, find_instr (POfs.unsigned o + 1) f.fn_code with
        | some i, some i' => pair i i'
        | _, _ => none
      | _ => none
    else none
  | _ => none

def tick (F : Open.Meaning) (H : Marks) (ge : genv) : Asm.State → Option (Asm.State × Trace)
  | .State rs m =>
    match copyAt H ge rs with
    | some (r, a, b, w) => (copy ge r a b w rs m).map (·, E0)
    | none => Open.tick F ge (.State rs m)

def Step (F : Open.Meaning) (H : Marks) (ge : genv) (s : Asm.State) (t : Trace) (s' : Asm.State) : Prop :=
  tick F H ge s = some (s', t)

/-- Startup and termination are those of the closed semantics. -/
def semantics (F : Open.Meaning) (H : Marks) (p : Asm.program) : Smallstep.Semantics :=
  Smallstep.Semantics.ofGenv (Step F H) (fun s => start p = some s)
    (fun s r => exitResult s = some r) (Genv.globalenv p)

variable {F : Open.Meaning} {H : Marks} {ge : genv} {rs : regset} {m : Mem}

/-- Without a mark, a step is one of `Open.semantics`. -/
theorem copyAt_none (h : ∀ b o, rs .PC = .Vptr b o → H b (POfs.unsigned o) = false) : copyAt H ge rs = none := by
  unfold copyAt
  split
  · next b o e => rw [h b o e]; rfl
  · rfl

theorem tick_open (h : copyAt H ge rs = none) : tick F H ge (.State rs m) = Open.tick F ge (.State rs m) := by
  simp only [tick, h]

/-- Calls of external functions are those of `Open.semantics`. -/
theorem step_external {b : Block} {ef : ExternalFunction} {s' : Asm.State} {t : Trace} (hp : rs .PC = .Vptr b POfs.zero)
    (hf : Genv.find_funct_ptr ge b = some (.External ef)) (h : Open.Step F ge (.State rs m) t s') :
    Step F H ge (.State rs m) t s' := by
  refine (tick_open ?_).trans h
  unfold copyAt
  rw [hp]
  dsimp only
  rw [hf]
  split <;> rfl

/-- A copy is in the code of an internal function. -/
theorem copyAt_some {x : ireg × addrmode × addrmode × Nat} (h : copyAt H ge rs = some x) :
    ∃ b o f i i', rs .PC = .Vptr b o ∧ H b (POfs.unsigned o) = true ∧
      Genv.find_funct_ptr ge b = some (.Internal f) ∧ find_instr (POfs.unsigned o) f.fn_code = some i ∧
      find_instr (POfs.unsigned o + 1) f.fn_code = some i' ∧ pair i i' = some x := by
  unfold copyAt at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  exact ⟨_, _, _, _, _, by assumption, by assumption, by assumption, by assumption, by assumption, h⟩

theorem tick_inv {s' : Asm.State} {t : Trace} (h : tick F H ge (.State rs m) = some (s', t)) :
    (Open.tick F ge (.State rs m) = some (s', t)) ∨
    ∃ r a b w, copyAt H ge rs = some (r, a, b, w) ∧ copy ge r a b w rs m = some s' ∧ t = E0 := by
  unfold tick at h
  dsimp only at h
  split at h
  · next r a b w he =>
    obtain ⟨u, hu, e⟩ := Option.map_eq_some_iff.mp h
    cases e
    exact .inr ⟨r, a, b, w, he, hu, rfl⟩
  · exact .inl h

theorem copy_inv {r : ireg} {a b : addrmode} {w : Nat} {s' : Asm.State} (h : copy ge r a b w rs m = some s') :
    ∃ sb so db d bytes m', eval_addrmode ge a rs = .Vptr sb so ∧
      eval_addrmode ge b (Pregmap.set (.IR r) .Vundef rs) = .Vptr db d ∧
      Mem.loadbytes m sb (POfs.unsigned so) w = some bytes ∧
      Mem.storebytes m db (POfs.unsigned d) bytes = some m' ∧
      s' = .State (nextinstr (nextinstr (Pregmap.set (.IR r) .Vundef rs))) m' := by
  unfold copy at h
  dsimp only at h
  split at h <;> try contradiction
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨bytes, hl, m', hs, e⟩ := h
  cases e
  exact ⟨_, _, _, _, bytes, m', by assumption, by assumption, hl, hs, rfl⟩

/-- No positions are marked. -/
def nowhere : Marks := fun _ _ => false

theorem tick_nowhere (s : Asm.State) : tick F nowhere ge s = Open.tick F ge s := by
  cases s
  exact tick_open (copyAt_none fun _ _ _ => rfl)

/-- **Without marks this is `Open.semantics`.** -/
theorem semantics_nowhere (F : Open.Meaning) (p : Asm.program) : semantics F nowhere p = Open.semantics F p := by
  have : Step F nowhere = Open.Step F := by
    funext ge s t s'
    exact congrArg (· = some (s', t)) (tick_nowhere s)
  unfold semantics Open.semantics
  rw [this]

theorem deterministic (F : Open.Meaning) (H : Marks) (p : Asm.program) :
    SemDeterministic (semantics F H p) := by
  constructor
  · intro _ _ _ _ _ h h'
    have := Option.some.inj ((show tick F H _ _ = some _ from h).symm.trans h')
    cases this
    exact ⟨rfl, rfl⟩
  · intro _ _ h h'
    exact Option.some.inj ((show start p = some _ from h).symm.trans h')
  · intro s _ _ h h'
    exact Option.some.inj ((show exitResult s = some _ from h).symm.trans h')
  · intro s r h t s' hn
    have hn : tick F H (Genv.globalenv p) s = some (s', t) := hn
    cases s with
    | State rs m =>
    have pc : rs .PC = Vnullptr := by
      have h : exitResult (.State rs m) = some r := h
      simp only [exitResult] at h
      split at h <;> try contradiction
      split at h <;> try contradiction
      simp only [result] at h
      split at h
      · assumption
      · contradiction
    rw [tick_open (copyAt_none fun b o e => by rw [pc] at e; cases e)] at hn
    exact nomatch (Open.exit_stops h).symm.trans hn

end LCC.AsmexpandProof.Raw
