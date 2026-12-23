/-
  Whole programs on the machine.

  The machine runs the words in its memory. Two things lie outside: the
  start-up code, which leaves a state with the program in memory and receives
  control back at address 0, and the library, which runs when control reaches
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

inductive Step (lib : Library) : MState → Trace → MState → Prop where
  | instruction {s s' : MState} (running : s.pc ≠ 0) (own : lib.entry s.pc = none) (h : advance s = some s') :
      Step lib s E0 s'
  | library {s s' : MState} {t : Trace} {ef : ExternalFunction} (running : s.pc ≠ 0) (entry : lib.entry s.pc = some ef)
      (h : lib.run ef s t s') : Step lib s t s'

/-- The program has returned to the start-up code. -/
inductive Exit : MState → Int32 → Prop where
  | intro (s : MState) (h : s.pc = 0) : Exit s ((s.x 0).setWidth 32)

def semantics (lib : Library) (symbols : Senv.T) (start : MState) : Semantics where
  State := MState
  Genv := Library
  step := Step
  initial_state := (· = start)
  final_state := Exit
  globalenv := lib
  symbolenv := symbols

/-! ## What is assumed of the surroundings -/

/-- A library function does what the semantics of its external function says,
    with the arguments and the result in the places of the calling convention.
    It returns to X30, keeps the registers and the memory that the convention
    protects, and may choose addresses for new blocks. -/
structure Faithful [ExternalCalls] (abi : Archi.AbiKind) (fixed : Address → Prop) (img : Image) (lib : Library) (ge : Genv) :
    Prop where
  simulates : ∀ {A : Place} {rs : Regset} {m m' : Mem} {s : MState} {b : Block} {ef : ExternalFunction} {args : List Val}
    {res : Val} {t : Trace}, Start A fixed rs m s → World A fixed img lib.entry ge s.mem → s.sp.toNat % 16 = 0 →
    rs .PC = .Vptr b POfs.zero → LCC.Genv.find_funct_ptr ge b = some (.External ef) → A b = some s.pc →
    extcall_arguments abi rs m (ef_sig ef) args → external_call ef (LCC.Genv.to_senv ge) args m t res m' →
    ∃ A' s', (∀ b a, A b = some a → A' b = some a) ∧ lib.run ef s t s' ∧ s'.pc = s.x 30 ∧
      (∀ x, fixed x → s'.mem x = s.mem x) ∧
      Start A' fixed (set_pair (loc_external_result (ef_sig ef)) res (undef_caller_save_regs rs)) m' s'
  determ : ∀ {ef : ExternalFunction} {s s₁ s₂ : MState} {t₁ t₂ : Trace}, lib.run ef s t₁ s₁ → lib.run ef s t₂ s₂ →
    MatchTraces (LCC.Genv.to_senv ge) t₁ t₂ ∧ (t₁ = t₂ → s₁ = s₂)
  events : ∀ {ef : ExternalFunction} {s s' : MState} {t : Trace}, lib.run ef s t s' → t.length ≤ 1

/-- The start-up code has loaded the program with `size` bytes of stack and
    calls `main`. -/
structure Loaded (fixed : Address → Prop) (img : Image) (lib : Library) (size : Int) (p : Asm.Program) (s : MState) : Prop where
  main : img.address p.prog_main = some s.pc
  link : s.x 30 = 0
  aligned : s.sp.toNat % 16 = 0 ∧ size % 16 = 0
  memory : ∀ m₀ m stk, LCC.Genv.init_mem p = some m₀ → Mem.alloc m₀ 0 size = (m, stk) → ∃ A : Place,
    A stk = some (s.sp - POfs.repr size) ∧ World A fixed img lib.entry (LCC.Genv.globalenv p) s.mem ∧
    MemRel A m s.mem ∧ Layout A fixed m

variable {A : Place} {fixed : Address → Prop} {img : Image} {lib : Library} {ge : Genv} {abi : Archi.AbiKind}
  {rs rs' : Regset} {m m' : Mem} {s s' : MState} {f : Function} {b : Block} {o : Ptrofs} {base : Address} {i : Instruction}
  {l : List Inst}

theorem semantics_determinate [ExternalCalls] (h : Faithful abi fixed img lib ge) (start : MState) :
    Determinate (semantics lib (LCC.Genv.to_senv ge) start) := by
  constructor
  · intro s t₁ s₁ t₂ s₂ h₁ h₂
    cases h₁ with
    | instruction _ own ex =>
      cases h₂ with
      | instruction _ _ ex' => exact ⟨.match_traces_E0, fun _ => Option.some.inj (ex.symm.trans ex')⟩
      | library _ entry _ => rw [own] at entry; contradiction
    | library _ entry ex =>
      cases h₂ with
      | instruction _ own _ => rw [own] at entry; contradiction
      | library _ entry' ex' =>
        cases entry.symm.trans entry'
        exact h.determ ex ex'
  · intro s t s' h'
    cases h' with
    | instruction => exact Nat.zero_le _
    | library _ _ ex => exact h.events ex
  · intro s₁ s₂ h₁ h₂; exact h₁.trans h₂.symm
  · intro s r final t s' h'
    cases final with
    | intro pc => cases h' <;> contradiction
  · intro s r r' h₁ h₂; cases h₁; cases h₂; rfl

/-! ## Instructions of the program -/

theorem byteSize_mod (i : Instruction) : Expand.byteSize i % 4 = 0 := by
  cases i <;> try rfl
  all_goals simp only [Expand.byteSize] <;> first | (split <;> rfl) | omega

theorem bytes_mod (c : Code) : Expand.bytes c % 4 = 0 := by
  induction c with
  | nil => rfl
  | cons i c ih => simp only [Expand.bytes]; have := byteSize_mod i; omega

/-- The bytes of the instruction at the program counter belong to the function. -/
theorem Here.own (h : Here A fixed img lib.entry ge f b o base i rs s) {k : Nat} (lt : k < Expand.byteSize i) :
    s.pc + BitVec.ofNat 64 k ≠ 0 ∧ lib.entry (s.pc + BitVec.ofNat 64 k) = none ∧ fixed (s.pc + BitVec.ofNat 64 k) := by
  obtain ⟨pre, suf, e, hn, h₁, -⟩ := find_split h.instr
  rw [unsigned_toNat] at h₁
  have lt' : Expand.bytes pre + k < Expand.bytes f.fn_code := by
    rw [e, Expanded.bytes_append, Expand.bytes]; omega
  have e' : s.pc + BitVec.ofNat 64 k = base + BitVec.ofNat 64 (Expand.bytes pre + k) := by
    rw [h.next, h₁, BitVec.ofNat_add, BitVec.add_assoc]
  rw [e']
  obtain ⟨h₂, h₃⟩ := h.placed.inside _ lt'
  exact ⟨h₂, h₃, h.placed.fixed _ lt'⟩

theorem Here.pc_mod (h : Here A fixed img lib.entry ge f b o base i rs s) (k : Nat) :
    (s.pc + BitVec.ofNat 64 (4 * k)).toNat % 4 = 0 := by
  rw [h.next]
  have := h.placed.aligned
  have := bytes_mod (f.fn_code.take o.toNat)
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem Here.advance (h : Here A fixed img lib.entry ge f b o base i rs s) (hl : Holds s.mem s.pc l)
    (size : 4 * l.length = Expand.byteSize i) {s₁ s₂ : MState} {k : Nat} {x : Inst} (hm : ∀ a, fixed a → s₁.mem a = s.mem a)
    (hpc : s₁.pc = s.pc + BitVec.ofNat 64 (4 * k)) (hi : l[k]? = some x) (he : exec x s₁ = some s₂) : Step lib s₁ E0 s₂ := by
  have lt := (List.getElem?_eq_some_iff.mp hi).1
  obtain ⟨h₁, h₂, -⟩ := h.own (k := 4 * k) (by omega)
  refine .instruction (by rw [hpc]; exact h₁) (by rw [hpc]; exact h₂) ?_
  have hl' : Holds s₁.mem s.pc l := by
    intro j y hj
    have lt := (List.getElem?_eq_some_iff.mp hj).1
    rw [readBytes_congr, hl j y hj]
    intro n hn
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hm _ (h.own (by omega)).2.2
  rw [hl'.fetch rfl hpc hi (by rw [hpc]; exact h.pc_mod k), he]

theorem Here.star (h : Here A fixed img lib.entry ge f b o base i rs s) (hl : Holds s.mem s.pc l)
    (size : 4 * l.length = Expand.byteSize i) {s₁ s₂ : MState} (hm : ∀ a, fixed a → s₁.mem a = s.mem a)
    (run : Run fixed l s.pc s₁ s₂) : Star Step lib s₁ E0 s₂ := by
  generalize hb : s.pc = base' at run
  induction run with
  | done => exact .refl _
  | step k hpc hi he hm' tail ih =>
    subst hb
    exact .step (h.advance hl size hm hpc hi he) (ih fun a ha => (hm' a ha).trans (hm a ha)) rfl

theorem Here.plus (h : Here A fixed img lib.entry ge f b o base i rs s) (hl : Holds s.mem s.pc l)
    (size : 4 * l.length = Expand.byteSize i) (ran : Ran fixed l s s') : Plus Step lib s E0 s' := by
  obtain ⟨x, s₁, hx, he, hm, run⟩ := ran
  exact .left (h.advance hl size (k := 0) (fun _ _ => rfl) (by simp) hx he) (h.star hl size hm run) rfl

/-! ## Corresponding states -/

inductive Matches (fixed : Address → Prop) (img : Image) (lib : Library) (ge : Genv) : State → MState → Prop where
  | intro {A : Place} {rs : Regset} {m : Mem} {s : MState} (start : Start A fixed rs m s)
      (world : World A fixed img lib.entry ge s.mem) (pc : PcRel A ge rs s)
      (stack : ∀ b o a, rs .SP = .Vptr b o → A b = some a → a.toNat % 16 = 0) : Matches fixed img lib ge (.State rs m) s

theorem stack_aligned (st : Start A fixed rs m s) (stack : ∀ b o a, rs .SP = .Vptr b o → A b = some a → a.toNat % 16 = 0)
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

theorem Here.closer (h : Here A fixed img lib.entry ge f b o base i rs s) (hpc : rs' .PC = Val.offset_ptr (rs .PC) POfs.one) :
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

theorem internal_step (h : Matches fixed img lib ge (.State rs m) s) (hpc : rs .PC = .Vptr b o)
    (hfun : LCC.Genv.find_funct_ptr ge b = some (.Internal f)) (hinstr : find_instr (POfs.unsigned o) f.fn_code = some i) :
    ∃ A base, Start A fixed rs m s ∧ Here A fixed img lib.entry ge f b o base i rs s ∧
      (∀ b o a, rs .SP = .Vptr b o → A b = some a → a.toNat % 16 = 0) := by
  cases h with
  | @intro A _ _ _ st world pc stack =>
    obtain ⟨base, hb, next, carry⟩ := pc.internal b o f hpc hfun
    obtain ⟨base', hb', placed⟩ := world.internal b f hfun
    cases hb.symm.trans hb'
    exact ⟨A, base, st, ⟨world, hpc, hfun, hinstr, hb, placed, next, carry⟩, stack⟩

variable [ExternalCalls]

theorem simulation (lib_ok : Faithful abi fixed img lib ge) {st st' : State} {t : Trace}
    (step : Expanded.Step abi img.relocation ge st t st') (h : Matches fixed img lib ge st s) :
    (∃ s', Plus Step lib s t s' ∧ Matches fixed img lib ge st' s') ∨
      (distance st' < distance st ∧ t = E0 ∧ Matches fixed img lib ge st' s) := by
  cases step with
  | internal b ofs f i rs m rs' m' hpc hfun hinstr haligned hexec =>
    obtain ⟨A, base, st, here, stack⟩ := internal_step h hpc hfun hinstr
    obtain ⟨l, holds, size, moves⟩ := instruction_step st here fun hu => stack_aligned st stack (haligned hu)
    obtain ⟨s', ran, st', same, pc', stack'⟩ := moves rs' m' hexec
    obtain ⟨pre, suf, e, -⟩ := find_split hinstr
    have keeps := (checkCode_some here.placed.check).2.2.2 i (by rw [e]; simp)
    have matched : Matches fixed img lib ge (.State rs' m') s' := by
      refine .intro st' (here.world.congr same) pc' fun b o a h ha => ?_
      obtain ⟨o', h'⟩ := stack' keeps b o h
      exact stack b o' a h' ha
    rcases ran with ran | ⟨-, rfl, next⟩
    · exact .inl ⟨s', here.plus holds size ran, matched⟩
    · exact .inr ⟨here.closer next, rfl, matched⟩
  | builtin b ofs f ef args res rs m vargs t vres rs' m' hpc hfun hinstr hkept hargs hext hrs =>
    obtain ⟨A, base, st, here, stack⟩ := internal_step h hpc hfun hinstr
    obtain ⟨l, hl, size, -⟩ := here.lower
    cases ef <;> try contradiction
    cases res <;> try contradiction
    have hext : ExtcallDebugSem _ vargs m t vres m' := hext
    cases hext
    subst hrs
    have regs : Regs A (undef_regs ([.X16, .X30].map .IR) rs) s := st.regs.undef _
    have next : nextinstr (undef_regs ([.X16, .X30].map .IR) rs) .PC = Val.offset_ptr (rs .PC) POfs.one := by
      simp [nextinstr, undef_regs, Asm.set]
    refine .inr ⟨here.closer next, rfl, .intro ⟨regs.nextinstr, st.mem, st.layout⟩ here.world (here.step next ?_ ?_) ?_⟩
    · simp [Expand.byteSize]
    · intro _ h
      exact (by simpa [setsFlags] using h : Bit (rs (.CR .CC)) s.flags.c)
    · intro b o a h ha
      exact stack b o a (show rs .SP = _ from h) ha
  | external b ef args result rs m t rs' m' hpc hfun haligned hargs hext hrs =>
    cases h with
    | @intro A _ _ _ st world pc stack =>
      have here := pc.external b ef hpc hfun
      obtain ⟨a, ha, nz, entry⟩ := world.external b ef hfun
      cases here.symm.trans ha
      obtain ⟨A', s', sub, run, next, same, st'⟩ :=
        lib_ok.simulates st world (stack_aligned st stack haligned) hpc hfun ha hargs hext
      have world' := (world.mono sub).congr same
      refine .inl ⟨s', plus_one Step (.library nz entry run), .intro ⟨?_, st'.mem, st'.layout⟩ world' ?_ ?_⟩
      · rw [hrs]; exact st'.regs.setPC _
      · exact world'.enter ((st.regs.x .X30).mono sub) (by rw [hrs]; simp [Asm.set]) next
      · intro b' o' a' h' ha'
        rw [hrs] at h'
        have h' : rs .SP = .Vptr b' o' := by
          rw [← h', ← external_stack (ef_sig ef) result rs]; simp [Asm.set]
        obtain ⟨a, ha, -⟩ := (show Rep A (.Vptr b' o') s.sp from h' ▸ st.regs.sp)
        cases (sub _ _ ha).symm.trans ha'
        exact stack b' o' _ h' ha

/-- The machine runs the loaded program as the semantics of expanded assembly
    says. -/
theorem machine_forward {p : Asm.Program} {size : Int} {start : MState}
    (lib_ok : Faithful abi fixed img lib (LCC.Genv.globalenv p)) (loaded : Loaded fixed img lib size p start) :
    ForwardSimulation (Expanded.semantics abi img.relocation size p)
      (semantics lib (LCC.Genv.to_senv (LCC.Genv.globalenv p)) start) := by
  refine forward_simulation_star (fun _ => rfl) (Matches fixed img lib (LCC.Genv.globalenv p)) ?_ ?_ distance
    fun st t st' step s h => simulation lib_ok step h
  · intro st init
    cases init with
    | intro m₀ m stk hmem hstack =>
      obtain ⟨A, hstk, world, mem, layout⟩ := loaded.memory _ _ _ hmem hstack
      have main := (world.linked ⟨⟨[], .Xvoid, cc_default⟩, []⟩ 0).symbol p.prog_main 0 start.pc (by
        simp only [Image.env, Env.symbolAt, loaded.main, Option.map_some]
        exact congrArg some (BitVec.add_zero _))
      refine ⟨start, rfl, .intro ⟨⟨?_, ?_, ?_, ?_⟩, mem, layout⟩ world (world.enter main ?_ rfl) ?_⟩
      · intro r
        cases r <;> simp only [Asm.set, reduceCtorEq, Preg.IR.injEq, if_false, if_true] <;> try trivial
        exact loaded.link
      · intro r; simp only [Asm.set, reduceCtorEq, if_false]; trivial
      · simp only [Asm.set, if_true]
        refine ⟨_, hstk, ?_⟩
        rw [BitVec.sub_add_cancel]
      · constructor <;> simp only [Asm.set, reduceCtorEq, if_false] <;> exact .undef _
      · simp only [Asm.set, reduceCtorEq, if_false, if_true]
        unfold LCC.Genv.symbol_address
        split
        · exact (Expanded.enter_function _ _).symm
        · rfl
      · intro b o a h ha
        simp only [Asm.set, if_true] at h
        cases h
        cases hstk.symm.trans ha
        obtain ⟨h₁, h₂⟩ := loaded.aligned
        simp only [POfs.repr, I64.repr, BitVec.toNat_sub, BitVec.toNat_ofInt]
        omega
  · intro st s r h final
    cases h with
    | intro st world pc stack =>
      cases final with
      | final_state_intro _ _ _ hpc hresult =>
        have : (s.x 0).setWidth 32 = r := (show Rep _ (.Vint r) _ from hresult ▸ st.regs.x .X0)
        rw [← this]
        exact .intro s (pc.null hpc)

end LCC.AArch64.Machine
