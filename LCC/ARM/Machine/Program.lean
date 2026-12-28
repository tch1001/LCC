/- Whole programs on the machine.

   The machine runs the words in its memory. Two things lie outside: the
   start-up code, which leaves a state with the program in memory and to
   which `main` returns, and the library, which runs when control
   reaches one of its entry points. `Faithful` says what the proof needs of
   the library, and `Loaded` what it needs of the first state. -/
import LCC.ARM.Machine.Jumps
import LCC.ARM.Machine.Volatile
import LCC.ARM.ExpandedReplay
import LCC.ARM.ExpandedRun

namespace LCC.ARM.A32
open Asm Preg LCC.Smallstep
open Expanded (Regs)
open Asmexpand (fixup_result fixup_arguments)

attribute [local instance] byteOffsets

/-- Code that is not part of the program. -/
structure Library where
  entry : Address → Option ExternalFunction
  run : ExternalFunction → MState → ARM.Trace → MState → Prop

/-- The instruction at the program counter, which leads from `s` to `s'`,
    respects the rights. -/
def Zones.allows (Z : Zones) (s s' : MState) : Prop := ∀ c i, decode (fetch s) = some (c, i) → Quiet Z i s s'

theorem Zones.allows.keep {Z : Zones} {t : Target} {s s' : MState} (h : Z.allows s s') (step : advance t s = some s') :
    ∀ x, Z.fixed x → s'.mem x = s.mem x := by
  unfold advance at step
  split at step
  · obtain ⟨⟨c, i⟩, hd, -⟩ := Option.bind_eq_some_iff.mp step
    exact (h c i hd).keep
  · contradiction

inductive Step (t : Target) (lib : Library) (Z : Zones) : MState → ARM.Trace → MState → Prop where
  | instruction {s s' : MState} (own : lib.entry s.pc = none) (code : ∀ k < 4, Z.code (s.pc + BitVec.ofNat 32 k)) (h : advance t s = some s')
      (quiet : Z.allows s s') : Step t lib Z s [] s'
  | library {s s' : MState} {tr : ARM.Trace} {ef : ExternalFunction} (entry : lib.entry s.pc = some ef) (h : lib.run ef s tr s')
      (keep : ∀ x, Z.fixed x → s'.mem x = s.mem x) : Step t lib Z s tr s'

def common_step (t : Target) (lib : Library) (Z : Zones) (s : MState) (tr : LCC.Trace) (s' : MState) : Prop :=
  ∃ e, Step t lib Z s e s' ∧ Adapter.trace e = tr

/-- It ends when `main` returns to the start-up code. -/
def semantics [Caller] (t : Target) (lib : Library) (Z : Zones) (symbols : Senv.T) (start : MState) : Semantics where
  State := MState
  Genv := Library
  step := fun lib s tr s' => common_step t lib Z s tr s' ∧ s.pc ≠ Caller.address
  initial_state := (· = start)
  final_state := fun s n => s.pc = Caller.address ∧ n = s.x 0
  globalenv := lib
  symbolenv := symbols

variable {A : Place} {Z : Zones} {rs rs' : Regset} {r r' : Regs} {m m' : Mem} {s s' s₁ s₂ : MState} {l : List Item}
  {ge : Genv Asm.Fundef} {cfg : Config} {f : Function} {i : Instruction} {b : Block} {o : Int32} {base : Address}
  {address : Ident → Option Address} {lib : Library} {t : Target} {ext : ExternalCall} {size : Int} {p : Asm.Program}

/-! ## What is assumed of the surroundings -/

/-- States of the expanded program in some execution. -/
def Reachable [Caller] (cfg : Config) (ext : ExternalCall) (size : Int) (p : Asm.Program) (st : Expanded.State) : Prop :=
  ∃ st₀ t, (Expanded.semantics cfg ext size p).initial_state st₀ ∧ (Expanded.semantics cfg ext size p).Star st₀ t st

/-- The registers that the caller of an external function finds, but for the
    program counter. -/
def returned (cfg : Config) (sg : Signature) (v : Val) (r : Regs) : Regs :=
  Expanded.moves (fixup_result cfg .outgoing sg) (.of (set_pair (loc_external_result cfg sg) v (undef_caller_save_regs r.rs)))

/-- When the program calls it, a library function does what the semantics of
    its external function says, with the arguments and the result in the
    places of the calling convention. It returns to the address in R14, keeps
    the registers and the memory that the convention protects, and may choose
    addresses for new blocks. -/
structure Faithful [Caller] (cfg : Config) (ext : ExternalCall) (size : Int) (p : Asm.Program) (Z : Zones)
    (address : Ident → Option Address) (lib : Library) : Prop where
  simulates : ∀ {A : Place} {r r' : Regs} {m m' : Mem} {s : MState} {b : Block} {ef : ExternalFunction} {args : List Val} {v : Val} {tr : ARM.Trace},
    Reachable cfg ext size p ⟨r,m⟩ → Start A Z r m s → World A Z.text address lib.entry (Genv.globalenv p) s.mem →
    r.rs PC = .Vptr b 0 → (Genv.globalenv p).find_funct_ptr b = some (.External ef) → A b = some s.pc →
    r' = Expanded.moves (fixup_arguments cfg .incoming (ef_sig ef)) r → extcall_arguments cfg r'.rs m (ef_sig ef) = some args →
    ext ef (Genv.globalenv p).toSenv args m tr v m' →
    ∃ A' s', (∀ b a, A b = some a → A' b = some a) ∧ lib.run ef s tr s' ∧ s'.pc = s.x 14 ∧ (∀ x, Z.fixed x → s'.mem x = s.mem x) ∧
      Start A' Z (returned cfg (ef_sig ef) v r') m' s'
  determ : ∀ {ef : ExternalFunction} {s s₁ s₂ : MState} {t₁ t₂ : ARM.Trace}, lib.run ef s t₁ s₁ → lib.run ef s t₂ s₂ →
    ARM.MatchTraces (Genv.globalenv p).toSenv t₁ t₂ ∧ (t₁ = t₂ → s₁ = s₂)
  events : ∀ {ef : ExternalFunction} {s s' : MState} {tr : ARM.Trace}, lib.run ef s tr s' → tr.length ≤ 1

/-- The start-up code has loaded the program with `size` bytes of stack and
    calls `main`. -/
structure Loaded [Caller] (cfg : Config) (size : Int) (p : Asm.Program) (Z : Zones) (address : Ident → Option Address) (lib : Library)
    (s : MState) : Prop where
  main : address p.prog_main = some s.pc
  link : s.x 14 = Caller.address
  memory : ∀ m₀ m stk, Genv.init_mem cfg p = some m₀ → Mem.alloc m₀ 0 size = (m, stk) → ∃ A : Place,
    A stk = some (s.x 13 - I32.repr size) ∧ World A Z.text address lib.entry (Genv.globalenv p) s.mem ∧
    MemRel A m s.mem ∧ Layout A Z m
  /-- A program with builtins in its code has no volatile variable, so that
      its volatile accesses are ordinary loads and stores. -/
  calm : ∀ b f i, (Genv.globalenv p).find_funct_ptr b = some (.Internal f) → i ∈ f.fn_code → isBuiltin i = true →
    Calm (Genv.globalenv p)

variable [Caller]

/-! ## The machine is determinate -/

theorem semantics_determinate (h : Faithful cfg ext size p Z address lib) (start : MState) :
    Backward.Determinate (Adapter.Match (Genv.globalenv p).toSenv) (semantics t lib Z (Adapter.symbols p) start) where
  sd_determ := by
    rintro s _ s₁ _ s₂ ⟨⟨t₁, h₁, rfl⟩, -⟩ ⟨⟨t₂, h₂, rfl⟩, -⟩
    have : ARM.MatchTraces (Genv.globalenv p).toSenv t₁ t₂ ∧ (t₁ = t₂ → s₁ = s₂) := by
      cases h₁ with
      | instruction own _ ex _ =>
        cases h₂ with
        | instruction _ _ ex' _ => exact ⟨.silent, fun _ => Option.some.inj (ex.symm.trans ex')⟩
        | library entry _ _ => cases own.symm.trans entry
      | library entry ex _ =>
        cases h₂ with
        | instruction own _ _ _ => cases own.symm.trans entry
        | library entry' ex' _ =>
          cases entry.symm.trans entry'
          exact h.determ ex ex'
    exact ⟨⟨t₁, t₂, rfl, rfl, this.1⟩, fun e => this.2 (Adapter.trace_injective e)⟩
  silent_right := Adapter.Match.silent_right
  silent_left := Adapter.Match.silent_left
  sd_initial_determ _ _ h₁ h₂ := h₁.trans h₂.symm
  sd_final_nostep := fun s _ h _ _ h' => h'.2 h.1
  sd_final_determ _ _ _ h₁ h₂ := h₁.2.trans h₂.2.symm

theorem semantics_single (h : Faithful cfg ext size p Z address lib) (symbols : Senv.T) (start : MState) :
    single_events (semantics t lib Z symbols start) := by
  rintro s _ s' ⟨⟨tr, h', rfl⟩, -⟩
  simp only [Adapter.trace, List.length_map]
  cases h' with
  | instruction => exact Nat.zero_le _
  | library _ ex _ => exact h.events ex

/-! ## Instructions of the program -/

/-- The bytes of the instruction at the program counter belong to the function. -/
theorem Here.own (h : Here A Z.text address lib.entry ge f b o base i rs s) {k : Nat} (lt : k < 4 * words i) :
    (lib.entry (s.pc + BitVec.ofNat 32 k) = none ∧ s.pc + BitVec.ofNat 32 k ≠ Caller.address) ∧ Z.text (s.pc + BitVec.ofNat 32 k) := by
  have lt' : byteOffset f.fn_code o.toNat + k < 4 * codeWords f.fn_code := by
    have := byteOffset_succ h.instr
    have := byteOffset_le f.fn_code (o.toNat + 1)
    omega
  have e : s.pc + BitVec.ofNat 32 k = base + BitVec.ofNat 32 (byteOffset f.fn_code o.toNat + k) := by
    rw [h.next, BitVec.ofNat_add, BitVec.add_assoc]
  rw [e]
  exact ⟨h.placed.outside _ lt', h.placed.fixed _ lt'⟩

theorem Here.advance (h : Here A Z.text address lib.entry ge f b o base i rs s) (hl : Holds s.mem s.pc l)
    (size : l.length = words i) {k : Nat} {c : BitVec 4} {x : Inst} (hm : ∀ a, Z.fixed a → s₁.mem a = s.mem a)
    (hpc : s₁.pc = s.pc + BitVec.ofNat 32 (4 * k)) (hi : l[k]? = some (.inst c x)) (hc : c ≠ 15) (he : perform t c x s₁ = some s₂)
    (quiet : Quiet Z x s₁ s₂) :
    common_step t lib Z s₁ E0 s₂ ∧ s₁.pc ≠ Caller.address := by
  have lt := (List.getElem?_eq_some_iff.mp hi).1
  have own := h.own (k := 4 * k) (by omega)
  have word : fetch s₁ = x.encode c := by
    rw [fetch, hpc, readBytes_congr]
    · exact hl k _ hi
    · intro n hn
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hm _ (h.own (by omega)).2.2.1
  have al : aligned s₁.pc 4 = true := by
    rw [hpc]; simpa only [aligned, beq_iff_eq] using h.pc_mod k
  refine ⟨⟨[], .instruction (by rw [hpc]; exact own.1.1) (fun n hn => ?_) ?_ (fun c' x' e => ?_), rfl⟩, by rw [hpc]; exact own.1.2⟩
  · rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (h.own (by omega)).2.1
  rotate_left
  · rw [word, decode_encode x hc] at e
    cases e
    exact quiet
  simp only [A32.advance, al, if_true, word, decode_encode x hc, Option.bind_some]
  exact he

theorem Here.star (h : Here A Z.text address lib.entry ge f b o base i rs s) (hl : Holds s.mem s.pc l)
    (size : l.length = words i) (hm : ∀ a, Z.fixed a → s₁.mem a = s.mem a) {symbols : Senv.T} {start : MState}
    (run : Run t Z l s.pc s₁ s₂) : (semantics t lib Z symbols start).Star s₁ E0 s₂ := by
  generalize hb : s.pc = base' at run
  induction run with
  | done => exact .refl _
  | step k hpc hi hc he quiet tail ih =>
    subst hb
    exact .step (h.advance hl size hm hpc hi hc he quiet) (ih fun a ha => (quiet.keep a ha).trans (hm a ha)) rfl

theorem Here.plus (h : Here A Z.text address lib.entry ge f b o base i rs s) (hl : Holds s.mem s.pc l)
    (size : l.length = words i) {symbols : Senv.T} {start : MState} (ran : Ran t Z l s.pc s s') :
    (semantics t lib Z symbols start).Plus s E0 s' := by
  obtain ⟨k, c, x, s₁, hpc, hi, hc, he, quiet, run⟩ := ran
  exact .left (h.advance hl size (fun _ _ => rfl) hpc hi hc he quiet) (h.star hl size quiet.keep run) rfl

/-! ## Corresponding states -/

inductive Matches (Z : Zones) (address : Ident → Option Address) (lib : Library) (ge : Genv Asm.Fundef) : Expanded.State → MState → Prop where
  | intro {A : Place} {r : Regs} {m : Mem} {s : MState} (start : Start A Z r m s)
      (world : World A Z.text address lib.entry ge s.mem) (pc : PcRel A ge r.rs s) : Matches Z address lib ge ⟨r,m⟩ s

/-- Marks have no machine code and make no step, but control moves on. -/
def remaining (st : Expanded.State) : Nat :=
  match st.regs.rs PC with
  | .Vptr _ o => 2 ^ 32 - o.toNat
  | _ => 0

theorem fetch_some (h : Asm.fetch ge rs = some (f, i)) :
    ∃ b o, rs PC = .Vptr b o ∧ ge.find_funct_ptr b = some (.Internal f) ∧ f.fn_code[o.toNat]? = some i := by
  unfold Asm.fetch at h
  split at h <;> try contradiction
  rename_i b o hpc
  split at h <;> try contradiction
  rename_i f' hf
  obtain ⟨i', hi, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact ⟨b, o, hpc, hf, hi⟩

theorem Run.kept {c : Address} (run : Run t Z l c s₁ s₂) : ∀ a, Z.fixed a → s₂.mem a = s₁.mem a := by
  induction run with
  | done => exact fun _ _ => rfl
  | step _ _ _ _ _ quiet _ ih => exact fun a ha => (ih a ha).trans (quiet.keep a ha)

theorem internal_simulation (plain : Plain cfg) {st st' : Expanded.State} {symbols : Senv.T} {start : MState}
    (h : Matches Z address lib ge st s) (step : Expanded.advance cfg ge st = some st') :
    (∃ s', (semantics cfg.target lib Z symbols start).Plus s E0 s' ∧ Matches Z address lib ge st' s') ∨
      (remaining st' < remaining st ∧ Matches Z address lib ge st' s) := by
  cases h with
  | @intro A r m _ st₀ world pc =>
    obtain ⟨⟨f, i⟩, hf, step⟩ := Option.bind_eq_some_iff.mp step
    obtain ⟨st₁, exec, rfl⟩ := Option.map_eq_some_iff.mp step
    obtain ⟨b, o, hpc, func, instr⟩ := fetch_some hf
    obtain ⟨base, hb, next⟩ := pc.internal b o f hpc func (List.getElem?_eq_some_iff.mp instr).1
    obtain ⟨base', hb', placed⟩ := world.internal b f func
    cases hb.symm.trans hb'
    have here : Here A Z.text address lib.entry ge f b o base i r.rs s := ⟨world, hpc, func, instr, hb, placed, next⟩
    obtain ⟨l, hl, size, holds⟩ := here.lower
    obtain ⟨s', ran, start', pc'⟩ := instruction_step st₀ plain here (fun _ h => h.2.2) hl size holds exec
    rcases ran with ran | ⟨rfl, -, mark⟩
    · refine .inl ⟨s', here.plus holds size ran, ?_⟩
      obtain ⟨_, _, _, _, -, -, -, -, quiet, run⟩ := ran
      exact .intro start' (world.congr fun a ha => (run.kept a ha.2.1).trans (quiet.keep a ha.2.1)) pc'
    · refine .inr ⟨?_, .intro start' world pc'⟩
      have := here.succ
      have : o.toNat < 2 ^ 32 := o.isLt
      have e := mark
      rw [show r.rs PC = _ from hpc] at e
      simp only [remaining, e, show r.rs PC = _ from hpc, Val.offset_ptr]
      rw [show (I32.add o 1).toNat = o.toNat + 1 from here.succ]
      omega

theorem set_pair_pc (q : Rpair Mreg) (v x : Val) (rs : Regset) :
    set_pair (map_rpair preg_of q) v rs PC = rs PC := by
  have ne : ∀ q, PC ≠ preg_of q := fun q h => by cases q <;> cases h
  cases q <;> simp [map_rpair, set_pair, Asm.set, ne]

theorem returned_at (cfg : Config) (sg : Signature) (v x : Val) (r : Regs) :
    Expanded.moves (fixup_result cfg .outgoing sg) (.of (set (set_pair (loc_external_result cfg sg) v (undef_caller_save_regs r.rs)) PC x)) =
      ⟨set (returned cfg sg v r).rs PC x, (returned cfg sg v r).odd⟩ :=
  (Expanded.moves_at (Expanded.emit_copies) (.of (set_pair (loc_external_result cfg sg) v (undef_caller_save_regs r.rs))) x).1

theorem simulation (plain : Plain cfg) (ord : Ordinary cfg ext) (lib_ok : Faithful cfg ext size p Z address lib)
    (calm : ∀ b f i, (Genv.globalenv p).find_funct_ptr b = some (.Internal f) → i ∈ f.fn_code → isBuiltin i = true →
      Calm (Genv.globalenv p))
    {st st' : Expanded.State} {tr : ARM.Trace} {symbols : Senv.T} {start : MState} (reach : Reachable cfg ext size p st)
    (h : Matches Z address lib (Genv.globalenv p) st s) (step : Expanded.Step cfg (Genv.globalenv p) ext st tr st') :
    (∃ s', (semantics cfg.target lib Z symbols start).Plus s (Adapter.trace tr) s' ∧ Matches Z address lib (Genv.globalenv p) st' s') ∨
      (remaining st' < remaining st ∧ tr = [] ∧ Matches Z address lib (Genv.globalenv p) st' s) := by
  cases step with
  | internal step =>
    rcases internal_simulation plain h step with r | ⟨d, r⟩
    · exact .inl r
    · exact .inr ⟨d, rfl, r⟩
  | @builtin r m f ef args res vs _ v m' hf _ ha he =>
    cases h with
    | @intro A _ _ _ st₀ world pc =>
      obtain ⟨b, o, hpc, func, instr⟩ := fetch_some hf
      obtain ⟨base, hb, next⟩ := pc.internal b o _ hpc func (List.getElem?_eq_some_iff.mp instr).1
      obtain ⟨base', hb', placed⟩ := world.internal b _ func
      cases hb.symm.trans hb'
      have here : Here A Z.text address lib.entry _ f b o base (.Pbuiltin ef args res) r.rs s := ⟨world, hpc, func, instr, hb, placed, next⟩
      obtain ⟨l, hl, size, holds⟩ := here.lower
      have hl : builtinWords ef args res = some l := hl
      obtain ⟨rfl, fits⟩ := volatile_step st₀ plain.little ord (calm b f _ func (List.mem_of_getElem? instr) rfl) hl ha he
      have at' : (Expanded.Regs.of (nextinstr_nf (set_res res v (undef_regs (IR .IR14 :: (destroyed_by_builtin ef).map preg_of) r.rs)))).rs PC =
          Val.offset_ptr (r.rs PC) 1 := by
        have data : ∀ c args res, builtinWords c args res = some l →
            ∀ x : Regset, set_res res v x PC = x PC := by
          intro c args res h x
          unfold builtinWords at h
          split at h
          · obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
            unfold volatileLoad at h
            split at h <;> first | rfl | cases h
          · rfl
          · cases h
        show nextinstr_nf _ PC = _
        rw [nextinstr_nf, nextinstr, set_same]
        show Val.offset_ptr (set_res res v _ PC) 1 = _
        rw [data ef args res hl, Asmgen.undef_preserve (by
          unfold builtinWords at hl
          split at hl <;> first | (simp [destroyed_by_builtin]; done) | cases hl)]
      obtain ⟨s', ran, start', pc'⟩ := fits.moves here at'
      rcases ran with ran | ⟨-, zero, -⟩
      · refine .inl ⟨s', here.plus holds size ran, ?_⟩
        obtain ⟨_, _, _, _, -, -, -, -, quiet, run⟩ := ran
        exact .intro start' (world.congr fun a ha => (run.kept a ha.2.1).trans (quiet.keep a ha.2.1)) pc'
      · exfalso
        first | exact builtin_words ef args res zero | exact builtin_words ef args res zero.symm
  | external hpc func hr ha he =>
    rename_i r r' m b ef args v m'
    cases h with
    | @intro A _ _ _ st₀ world pc =>
      have here := pc.external b ef hpc func
      obtain ⟨a, ha', entry, nonzero⟩ := world.external b ef func
      cases here.symm.trans ha'
      obtain ⟨A', s', sub, run, next, same, st'⟩ := lib_ok.simulates reach st₀ world hpc func ha' hr ha he
      have world' := (world.mono sub).congr fun x hx => same x hx.2.1
      refine .inl ⟨s', plus_one _ ⟨⟨_, .library entry run same, rfl⟩, nonzero⟩, ?_⟩
      rw [returned_at]
      refine .intro (st'.goto (r := returned cfg (ef_sig ef) v r') _ s'.pc) world' ?_
      exact world'.enter ((st₀.regs.core.x .IR14).mono sub) (by simp [Asm.set]) next

/-- The first states correspond. -/
theorem matches_initial {start : MState} {st : Expanded.State} (loaded : Loaded cfg size p Z address lib start)
    (init : Expanded.start cfg size p = some st) : Matches Z address lib (Genv.globalenv p) st start := by
  obtain ⟨m₀, hm₀, init⟩ := Option.bind_eq_some_iff.mp init
  generalize alloc : Mem.alloc m₀ 0 size = a at init
  obtain ⟨m, stk⟩ := a
  cases init
  obtain ⟨A, hstk, world, mem, layout⟩ := loaded.memory _ _ _ hm₀ alloc
  refine .intro (A := A) ⟨Core.of ⟨fun i => ?_, fun f => trivial, fun c => .undef _⟩, mem, layout⟩ world ?_
  · cases i <;> try exact trivial
    · refine ⟨_, hstk, ?_⟩
      exact (BitVec.sub_add_cancel ..).symm
    · exact loaded.link
  · exact world.enter (symbol_rep world.symbol loaded.main) (show symbol_address _ _ _ = _ from arrive_symbol.symm) rfl

/-- The machine runs the loaded program as the semantics of expanded assembly
    says. -/
theorem machine_forward (plain : Plain cfg) (ord : Ordinary cfg ext) (lib_ok : Faithful cfg ext size p Z address lib) {start : MState}
    (loaded : Loaded cfg size p Z address lib start) :
    ForwardSimulation (Expanded.semantics cfg ext size p) (semantics cfg.target lib Z (Adapter.symbols p) start) := by
  refine forward_simulation_star (fun _ => rfl)
    (fun st s => Reachable cfg ext size p st ∧ Matches Z address lib (Genv.globalenv p) st s) ?_ ?_ remaining ?_
  · intro st init
    exact ⟨start, rfl, ⟨_, E0, init, .refl _⟩, matches_initial loaded init⟩
  · rintro st s n ⟨-, h⟩ final
    cases h with
    | @intro A r m _ st₀ world pc =>
      obtain ⟨hpc, value⟩ := Expanded.result_some final
      refine ⟨pc.outside _ hpc, ?_⟩
      exact (show Rep A (.Vint n) (s.x 0) from value ▸ st₀.regs.core.x .IR0).symm
  · rintro st t st' ⟨tr, step, rfl⟩ s ⟨⟨st₀, t₀, init, run⟩, h⟩
    have reach : Reachable cfg ext size p st' := ⟨st₀, t₀ ** Adapter.trace tr, init, star_right _ run ⟨tr, step, rfl⟩ rfl⟩
    rcases simulation plain ord lib_ok loaded.calm ⟨st₀, t₀, init, run⟩ h step with ⟨s', plus, h'⟩ | ⟨less, rfl, h'⟩
    · exact .inl ⟨s', plus, reach, h'⟩
    · exact .inr ⟨less, rfl, reach, h'⟩

/-! ## Backward simulation -/

theorem expanded_receptive [Expanded.Offsets] (E : ExternalOk ext) (p : Asm.Program) :
    Backward.Receptive (Adapter.Match (Genv.globalenv p).toSenv) (Expanded.semantics cfg ext size p) := by
  constructor
  · rintro s _ s₁ t₂ ⟨tr, hs, rfl⟩ matched
    obtain ⟨tr₂, rfl, hm⟩ := matched.elim
    cases hs with
    | internal h =>
      cases hm
      exact ⟨_, _, .internal h, rfl⟩
    | builtin h hk ha he =>
      obtain ⟨v, m₂, he⟩ := E.receptive he hm
      exact ⟨_, _, .builtin h hk ha he, rfl⟩
    | external hpc hf hr ha he =>
      obtain ⟨v, m₂, he⟩ := E.receptive he hm
      exact ⟨_, _, .external hpc hf hr ha he, rfl⟩
  · rintro s _ s' ⟨tr, hs, rfl⟩
    simp only [Adapter.trace, List.length_map]
    cases hs with
    | internal => exact Nat.zero_le _
    | builtin _ _ _ he => exact E.single he
    | external _ _ _ _ he => exact E.single he

/-- Every behaviour of the machine is one of the expanded assembly, or
    continues a behaviour in which that goes wrong. -/
theorem machine_backward (plain : Plain cfg) (E : ExternalOk ext) (ord : Ordinary cfg ext) (lib_ok : Faithful cfg ext size p Z address lib)
    {start : MState} (loaded : Loaded cfg size p Z address lib start) :
    BackwardSimulation (Expanded.semantics cfg ext size p) (semantics cfg.target lib Z (Adapter.symbols p) start) :=
  Backward.forward_to_backward_simulation _ _ (machine_forward plain ord lib_ok loaded) (expanded_receptive E p) (semantics_determinate lib_ok start)

end LCC.ARM.A32
