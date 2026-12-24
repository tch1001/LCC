/-
  Whole programs on the machine.

  The machine runs the words in its memory, as long as its accesses are
  within the rights of the process. Two things lie outside: the
  start-up code, which leaves a state with the program in memory and an
  address in X30 to which `main` returns, and the library, which runs when control reaches
  one of its entry points. `Faithful` says what the proof needs of the
  library and `Loaded` what it needs of the first state.
-/
import LCC.AArch64.Machine.Steps

namespace LCC.AArch64.Machine
open Asm Smallstep

/-- Code that is not part of the program. -/
structure Library where
  entry : Address → Option ExternalFunction
  run : ExternalFunction → MState → Trace → MState → Prop

inductive Step (zones : Zones) (lib : Library) : MState → Trace → MState → Prop where
  | instruction {s s' : MState} (own : lib.entry s.pc = none) (allowed : Allowed zones s)
      (h : advance s = some s') : Step zones lib s E0 s'
  | library {s s' : MState} {t : Trace} {ef : ExternalFunction} (entry : lib.entry s.pc = some ef)
      (h : lib.run ef s t s') : Step zones lib s t s'

/-- The program has returned to the start-up code, at address `ret`. -/
inductive Exit (ret : Address) : MState → Int32 → Prop where
  | intro (s : MState) (h : s.pc = ret) : Exit ret s ((s.x 0).setWidth 32)

theorem Exit.value {ret : Address} {s : MState} {r : Int32} (h : Exit ret s r) : r = (s.x 0).setWidth 32 := by cases h; rfl

theorem Exit.pc {ret : Address} {s : MState} {r : Int32} (h : Exit ret s r) : s.pc = ret := by cases h; assumption

/-- An execution that would leave the rights `zones` goes wrong. It ends when
    control comes to the address `ret`. -/
def semantics (zones : Zones) (lib : Library) (symbols : Senv.T) (start : MState) (ret : Address := start.x 30) : Semantics where
  State := MState
  Genv := Library
  step := fun lib s t s' => Step zones lib s t s' ∧ s.pc ≠ ret
  initial_state := (· = start)
  final_state := Exit ret
  globalenv := lib
  symbolenv := symbols

/-- A step with these rights is not at an address outside of them. -/
theorem Step.ahead {zones : Zones} {lib : Library} {s s' : MState} {t : Trace} {ret : Address} (h : Step zones lib s t s')
    (outside : ¬ zones.executable ret ∧ lib.entry ret = none) : s.pc ≠ ret := by
  rintro rfl
  cases h with
  | instruction _ allowed _ => exact outside.1 (by simpa using allowed.1 0 (by decide))
  | library entry _ => rw [outside.2] at entry; contradiction

theorem _root_.LCC.Smallstep.Star.imp {G S : Type} {step step' : G → S → Trace → S → Prop} {g : G} {s s' : S} {t : Trace}
    (h : Star step g s t s') (sub : ∀ s t s', step g s t s' → step' g s t s') : Star step' g s t s' := by
  induction h with
  | refl => exact .refl _
  | step h _ e ih => exact .step (sub _ _ _ h) ih e

theorem _root_.LCC.Smallstep.Plus.imp {G S : Type} {step step' : G → S → Trace → S → Prop} {g : G} {s s' : S} {t : Trace}
    (h : Plus step g s t s') (sub : ∀ s t s', step g s t s' → step' g s t s') : Plus step' g s t s' := by
  cases h with
  | left h rest e => exact .left (sub _ _ _ h) (rest.imp sub) e

/-! ## What is assumed of the surroundings -/

/-- States of the expanded program in some execution. -/
def Reachable [Caller] [ExternalCalls] (abi : Archi.AbiKind) (rel : Relocation) (size : Int) (p : Asm.Program) (st : State) : Prop :=
  ∃ st₀ t, Expanded.InitialState size p st₀ ∧ Star (Expanded.Step abi rel) (LCC.Genv.globalenv p) st₀ t st

/-- The semantics of external functions gives the builtins in the code of `p`
    that CompCert treats as unknown the meaning of `ExtraBuiltin.sem`. -/
def KnowsExtra [calls : ExternalCalls] (p : Asm.Program) : Prop :=
  ∀ {b : Block} {f : Function} {name : String} {sg : Signature} {args : List (BuiltinArg Preg)} {res : BuiltinRes Preg} {x : ExtraBuiltin},
    LCC.Genv.find_funct_ptr (LCC.Genv.globalenv p) b = some (.Internal f) → .Pbuiltin (.EF_builtin name sg) args res ∈ f.fn_code →
    ExtraBuiltin.lookup name sg = some x → ∀ {ge : Senv.T} {vs : List Val} {m m' : Mem} {t : Trace} {v : Val},
      calls.external_functions_sem name sg ge vs m t v m' → x.Sem ge vs m t v m'

/-- When the program calls it, a library function does what the semantics of
    its external function says, with the arguments and the result in the places
    of the calling convention.
    It returns to X30, keeps the registers and the memory that the convention
    protects, and may choose addresses for new blocks. The stack below SP is
    free for its use: `m₁` is the memory `m` without defined contents there.
    `extra` is about builtins whose code is part of the program. -/
structure Faithful [Caller] [ExternalCalls] (abi : Archi.AbiKind) (zones : Zones) (img : Image) (lib : Library)
    (size : Int) (p : Asm.Program) : Prop where
  simulates : ∀ {A : Place} {rs : Regset} {m m₁ m' : Mem} {s : MState} {b : Block} {ef : ExternalFunction} {args : List Val}
    {res : Val} {t : Trace}, Reachable abi img.relocation size p (.State rs m) → Start A zones rs m s →
    World A zones img lib.entry (LCC.Genv.globalenv p) s.mem → s.sp.toNat % 16 = 0 →
    rs .PC = .Vptr b POfs.zero → LCC.Genv.find_funct_ptr (LCC.Genv.globalenv p) b = some (.External ef) → A b = some s.pc →
    extcall_arguments abi rs m (ef_sig ef) args → Expanded.yield (rs .SP) m = some m₁ →
    external_call ef (LCC.Genv.to_senv (LCC.Genv.globalenv p)) args m₁ t res m' →
    ∃ A' s', (∀ b a, A b = some a → A' b = some a) ∧ lib.run ef s t s' ∧ s'.pc = s.x 30 ∧
      (∀ x, zones.fixed x → s'.mem x = s.mem x) ∧
      Start A' zones (set_pair (loc_external_result (ef_sig ef)) res (undef_caller_save_regs rs)) m' s'
  determ : ∀ {ef : ExternalFunction} {s s₁ s₂ : MState} {t₁ t₂ : Trace}, lib.run ef s t₁ s₁ → lib.run ef s t₂ s₂ →
    MatchTraces (LCC.Genv.to_senv (LCC.Genv.globalenv p)) t₁ t₂ ∧ (t₁ = t₂ → s₁ = s₂)
  events : ∀ {ef : ExternalFunction} {s s' : MState} {t : Trace}, lib.run ef s t s' → t.length ≤ 1
  extra : KnowsExtra p

/-- The start-up code has loaded the program with `size` bytes of stack and
    calls `main`. The code to which `main` returns is not part of the program. -/
structure Loaded [Caller] (zones : Zones) (img : Image) (lib : Library) (size : Int) (p : Asm.Program) (s : MState) : Prop where
  main : img.address p.prog_main = some s.pc
  link : s.x 30 = Caller.address
  outside : ¬ zones.executable (s.x 30) ∧ lib.entry (s.x 30) = none
  aligned : s.sp.toNat % 16 = 0 ∧ size % 16 = 0
  memory : ∀ m₀ m stk, LCC.Genv.init_mem p = some m₀ → Mem.alloc m₀ 0 size = (m, stk) → ∃ A : Place,
    A stk = some (s.sp - POfs.repr size) ∧ World A zones img lib.entry (LCC.Genv.globalenv p) s.mem ∧
    MemRel A m s.mem ∧ Layout A zones m ∧ ∀ b a, A b = some a → Mem.valid_block m b

variable {A : Place} {K : Place → Prop} {zones : Zones} {img : Image} {lib : Library} {ge : Genv} {abi : Archi.AbiKind}
  {rs rs' : Regset} {m m' : Mem} {s s' : MState} {f : Function} {b : Block} {o : Ptrofs} {base : Address} {i : Instruction}
  {l : List Inst}

theorem semantics_determinate [Caller] [ExternalCalls] {size : Int} {p : Asm.Program} (h : Faithful abi zones img lib size p)
    (start : MState) : Determinate (semantics zones lib (LCC.Genv.to_senv (LCC.Genv.globalenv p)) start) := by
  constructor
  · rintro s t₁ s₁ t₂ s₂ ⟨h₁, -⟩ ⟨h₂, -⟩
    cases h₁ with
    | instruction own _ ex =>
      cases h₂ with
      | instruction _ _ ex' => exact ⟨.match_traces_E0, fun _ => Option.some.inj (ex.symm.trans ex')⟩
      | library entry _ => rw [own] at entry; contradiction
    | library entry ex =>
      cases h₂ with
      | instruction own _ _ => rw [own] at entry; contradiction
      | library entry' ex' =>
        cases entry.symm.trans entry'
        exact h.determ ex ex'
  · rintro s t s' ⟨h', -⟩
    cases h' with
    | instruction => exact Nat.zero_le _
    | library _ ex => exact h.events ex
  · intro s₁ s₂ h₁ h₂; exact h₁.trans h₂.symm
  · exact fun s r final t s' h' => h'.2 final.pc
  · exact fun s r r' h₁ h₂ => h₁.value.trans h₂.value.symm

/-! ## Instructions of the program -/

theorem byteSize_mod (i : Instruction) : Expand.byteSize i % 4 = 0 := by
  cases i <;> try rfl
  all_goals simp only [Expand.byteSize] <;> first | (split <;> rfl) | omega

theorem bytes_mod (c : Code) : Expand.bytes c % 4 = 0 := by
  induction c with
  | nil => rfl
  | cons i c ih => simp only [Expand.bytes]; have := byteSize_mod i; omega

/-- The bytes of the instruction at the program counter belong to the function. -/
theorem Here.own (h : Here A zones img lib.entry ge f b o base i rs s) {k : Nat} (lt : k < Expand.byteSize i) :
    lib.entry (s.pc + BitVec.ofNat 64 k) = none ∧ zones.fixed (s.pc + BitVec.ofNat 64 k) ∧
      zones.executable (s.pc + BitVec.ofNat 64 k) := by
  obtain ⟨pre, suf, e, hn, h₁, -⟩ := find_split h.instr
  rw [unsigned_toNat] at h₁
  have lt' : Expand.bytes pre + k < Expand.bytes f.fn_code := by
    rw [e, Expanded.bytes_append, Expand.bytes]; omega
  have e' : s.pc + BitVec.ofNat 64 k = base + BitVec.ofNat 64 (Expand.bytes pre + k) := by
    rw [h.next, h₁, BitVec.ofNat_add, BitVec.add_assoc]
  rw [e']
  exact ⟨h.placed.inside _ lt', h.placed.fixed _ lt', h.placed.runs _ lt'⟩

theorem Here.pc_mod (h : Here A zones img lib.entry ge f b o base i rs s) (k : Nat) :
    (s.pc + BitVec.ofNat 64 (4 * k)).toNat % 4 = 0 := by
  rw [h.next]
  have := h.placed.aligned
  have := bytes_mod (f.fn_code.take o.toNat)
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem Here.advance (h : Here A zones img lib.entry ge f b o base i rs s) (hl : Holds s.mem s.pc l)
    (size : 4 * l.length = Expand.byteSize i) {s₁ s₂ : MState} {k : Nat} {x : Inst} (hm : ∀ a, zones.fixed a → s₁.mem a = s.mem a)
    (hpc : s₁.pc = s.pc + BitVec.ofNat 64 (4 * k)) (hi : l[k]? = some x) (he : exec x s₁ = some s₂)
    (safe : Safe zones x s₁) : Step zones lib s₁ E0 s₂ := by
  have lt := (List.getElem?_eq_some_iff.mp hi).1
  have h₂ := (h.own (k := 4 * k) (by omega)).1
  have hl' : Holds s₁.mem s.pc l := by
    intro j y hj
    have lt := (List.getElem?_eq_some_iff.mp hj).1
    rw [readBytes_congr, hl j y hj]
    intro n hn
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hm _ (h.own (by omega)).2.1
  have word : fetch s₁ = x.encode := by rw [fetch, hpc]; exact hl' k x hi
  refine .instruction (by rw [hpc]; exact h₂) ⟨fun j hj => ?_, fun y hy => ?_⟩ ?_
  · rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (h.own (by omega)).2.2
  · rw [word, decode_encode] at hy
    cases hy
    exact safe
  · rw [hl'.fetch rfl hpc hi (by rw [hpc]; exact h.pc_mod k), he]

theorem Here.star (h : Here A zones img lib.entry ge f b o base i rs s) (hl : Holds s.mem s.pc l)
    (size : 4 * l.length = Expand.byteSize i) {s₁ s₂ : MState} (hm : ∀ a, zones.fixed a → s₁.mem a = s.mem a)
    (run : Run zones l s.pc s₁ s₂) : Star (Step zones) lib s₁ E0 s₂ := by
  generalize hb : s.pc = base' at run
  induction run with
  | done => exact .refl _
  | step k hpc hi he safe tail ih =>
    subst hb
    exact .step (h.advance hl size hm hpc hi he safe) (ih fun a ha => (safe.fixed he a ha).trans (hm a ha)) rfl

theorem Here.plus (h : Here A zones img lib.entry ge f b o base i rs s) (hl : Holds s.mem s.pc l)
    (size : 4 * l.length = Expand.byteSize i) (ran : Ran zones l s s') : Plus (Step zones) lib s E0 s' := by
  obtain ⟨x, s₁, hx, he, safe, run⟩ := ran
  exact .left (h.advance hl size (k := 0) (fun _ _ => rfl) (by simp) hx he safe) (h.star hl size (safe.fixed he) run) rfl

/-! ## Corresponding states -/

/-- `A` has the addresses that `K` has, of blocks that existed at some earlier
    time. -/
abbrev Extends (K A : Place) : Prop := ∀ b a, K b = some a → A b = some a

/-- `K` says what is known of the places of the blocks. -/
inductive Matches (K : Place → Prop) (zones : Zones) (img : Image) (lib : Library) (ge : Genv) : State → MState → Prop where
  | intro {A : Place} {rs : Regset} {m : Mem} {s : MState} (start : Start A zones rs m s)
      (world : World A zones img lib.entry ge s.mem) (pc : PcRel A ge rs s)
      (stack : ∀ b o a, rs .SP = .Vptr b o → A b = some a → a.toNat % 16 = 0)
      (kept : K A) : Matches K zones img lib ge (.State rs m) s

theorem Matches.imp {K' : Place → Prop} {st : State} (h : Matches K zones img lib ge st s) (sub : ∀ A, K A → K' A) :
    Matches K' zones img lib ge st s := by
  cases h with
  | intro st world pc stack kept => exact .intro st world pc stack (sub _ kept)

theorem stack_aligned (st : Start A zones rs m s) (stack : ∀ b o a, rs .SP = .Vptr b o → A b = some a → a.toNat % 16 = 0)
    (al : Expanded.Aligned (rs .SP)) : s.sp.toNat % 16 = 0 := by
  have sp := st.regs.sp
  cases h : rs .SP <;> rw [h] at al sp <;> try contradiction
  obtain ⟨a, ha, e⟩ := sp
  have := stack _ _ a h ha
  simp only [Expanded.Aligned, POfs.unsigned, I64.unsigned] at al
  rw [e, BitVec.toNat_add]
  omega

/-- Instructions without machine code make no step, but move on. -/
def distance : State → Nat
  | .State rs _ => match rs .PC with
    | .Vptr _ o => 2 ^ 64 - o.toNat
    | _ => 0

theorem Here.closer (h : Here A zones img lib.entry ge f b o base i rs s) (hpc : rs' .PC = Val.offset_ptr (rs .PC) POfs.one) :
    distance (.State rs' m') < distance (.State rs m) := by
  obtain ⟨len, -⟩ := checkCode_some h.placed.check
  have lt := h.lt
  have e := succ_toNat len lt
  simp only [distance, hpc, h.pc, Val.offset_ptr]
  omega

theorem Regs.undef (h : Regs A rs s) (l : List Ireg) : Regs A (undef_regs (l.map .IR) rs) s := by
  induction l generalizing rs with
  | nil => exact h
  | cons r l ih => exact ih (h.forget r)

theorem external_stack (sg : Signature) (v : Val) (rs : Regset) :
    set_pair (loc_external_result sg) v (undef_caller_save_regs rs) .SP = rs .SP := by
  have ne : ∀ r, Preg.SP ≠ preg_of r := fun r h => by cases r <;> contradiction
  unfold loc_external_result
  cases loc_result sg <;> simp only [map_rpair, set_pair, Asm.set, ne, if_false] <;> rfl

theorem internal_step (h : Matches K zones img lib ge (.State rs m) s) (hpc : rs .PC = .Vptr b o)
    (hfun : LCC.Genv.find_funct_ptr ge b = some (.Internal f)) (hinstr : find_instr (POfs.unsigned o) f.fn_code = some i) :
    ∃ A base, Start A zones rs m s ∧ Here A zones img lib.entry ge f b o base i rs s ∧
      (∀ b o a, rs .SP = .Vptr b o → A b = some a → a.toNat % 16 = 0) ∧ K A := by
  cases h with
  | @intro A _ _ _ st world pc stack kept =>
    obtain ⟨base, hb, next, carry⟩ := pc.internal b o f hpc hfun
    obtain ⟨base', hb', placed⟩ := world.internal b f hfun
    cases hb.symm.trans hb'
    exact ⟨A, base, st, ⟨world, hpc, hfun, hinstr, hb, placed, next, carry⟩, stack, kept⟩

theorem internal_simulation (h : Matches K zones img lib ge (.State rs m) s) (hpc : rs .PC = .Vptr b o)
    (hfun : LCC.Genv.find_funct_ptr ge b = some (.Internal f)) (hinstr : find_instr (POfs.unsigned o) f.fn_code = some i)
    (haligned : Expanded.usesSP i = true → Expanded.Aligned (rs .SP))
    (hexec : Expanded.exec img.relocation ge f i rs m = .Next rs' m') :
    (∃ s', Plus (Step zones) lib s E0 s' ∧ Matches K zones img lib ge (.State rs' m') s') ∨
      (distance (.State rs' m') < distance (.State rs m) ∧ Matches K zones img lib ge (.State rs' m') s) := by
  obtain ⟨A, base, st, here, stack, kept⟩ := internal_step h hpc hfun hinstr
  obtain ⟨l, holds, size, moves⟩ := instruction_step st here fun hu => stack_aligned st stack (haligned hu)
  obtain ⟨s', ran, st', same, pc', stack'⟩ := moves rs' m' hexec
  obtain ⟨pre, suf, e, -⟩ := find_split hinstr
  have keeps := (checkCode_some here.placed.check).2.2.2 i (by rw [e]; simp)
  have matched : Matches K zones img lib ge (.State rs' m') s' := by
    refine .intro st' (here.world.congr same) pc' (fun b o a h ha => ?_) kept
    obtain ⟨o', h'⟩ := stack' keeps b o h
    exact stack b o' a h' ha
  rcases ran with ran | ⟨-, rfl, next⟩
  · exact .inl ⟨s', here.plus holds size ran, matched⟩
  · exact .inr ⟨here.closer next, matched⟩

end LCC.AArch64.Machine
