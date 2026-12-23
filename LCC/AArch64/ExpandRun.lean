/-
  Runs of straight-line code, extracted from executions of unexpanded
  assembly.

  Asmgen's correctness lemmas say that some execution leads from the start
  of a translated fragment to its end. To replay the fragment inside
  expanded code we need the instructions executed one by one. A program that
  contains the fragment and nothing else gives them: an execution cannot
  leave the fragment, and it is stuck at the end.
-/
import LCC.AArch64.Expanded
import LCC.AArch64.AsmExecution

namespace LCC.AArch64.Expand
open Asm Smallstep

/-- Instructions that expansion copies, that continue with the next
    instruction, and that do not write the stack pointer. -/
def plain : Instruction → Bool
  | .Pb _ | .Pbc _ _ | .Pbl _ _ | .Pbs _ _ | .Pblr _ _ | .Pbr _ _ | .Pret _
  | .Pcbnz _ _ _ | .Pcbz _ _ _ | .Ptbnz _ _ _ _ | .Ptbz _ _ _ _ | .Pbtbl _ _
  | .Pallocframe _ _ _ | .Pfreeframe _ _ | .Plabel _ | .Pbuiltin _ _ _
  | .Pldp _ _ _ | .Pstp _ _ _ | .Pcls _ _ _ | .Pclz _ _ _ | .Prev _ _ _ | .Prev16 _ _ _
  | .Prbit _ _ _ | .Pfsqrt _ _ _ | .Pfmadd _ _ _ _ _ | .Pfmsub _ _ _ _ _
  | .Pfnmadd _ _ _ _ _ | .Pfnmsub _ _ _ _ _ | .Pfmax _ _ _ _ | .Pfmin _ _ _ _
  | .Pnop | .Pcfi_adjust _ => false
  | .Paddimm _ rd _ _ | .Psubimm _ rd _ _ | .Pmov rd _ | .Paddext rd _ _ _
  | .Psubext rd _ _ _ => rd != .XSP
  | _ => true

/-- Two genvs and relocations that give every symbol the same address. -/
structure SameSymbols (rel rel' : Relocation) (ge ge' : Genv) : Prop where
  low : rel'.low ge' = rel.low ge
  high : rel'.high ge' = rel.high ge
  address : ∀ id ofs, LCC.Genv.symbol_address ge' id ofs = LCC.Genv.symbol_address ge id ofs

theorem SameSymbols.eval {rel rel' ge ge'} (h : SameSymbols rel rel' ge ge') (a : Asm.Addressing)
    (rs : Regset) : Asm.eval_addressing rel' ge' a rs = Asm.eval_addressing rel ge a rs := by
  cases a <;> simp only [Asm.eval_addressing, h.low]

theorem SameSymbols.load {rel rel' ge ge'} (h : SameSymbols rel rel' ge ge') :
    exec_load rel' ge' = exec_load rel ge := by
  funext chunk transf a r rs m
  simp only [exec_load, h.eval]

theorem SameSymbols.store {rel rel' ge ge'} (h : SameSymbols rel rel' ge ge') :
    exec_store rel' ge' = exec_store rel ge := by
  funext chunk a v rs m
  simp only [exec_store, h.eval]

set_option maxHeartbeats 4000000 in
theorem SameSymbols.exec {rel rel' ge ge'} (h : SameSymbols rel rel' ge ge') {i : Instruction}
    (p : plain i = true) (f f' : Function) (rs : Regset) (m : Mem) :
    exec_instr rel' ge' f' i rs m = exec_instr rel ge f i rs m := by
  cases i <;> first
    | (cases p; done)
    | rfl
    | (cases ‹Isize› <;>
        exact congrFun (congrFun (congrFun (congrFun (congrFun (congrFun h.load _) _) _) _) _) _)
    | exact congrFun (congrFun (congrFun (congrFun (congrFun (congrFun h.load _) _) _) _) _) _
    | exact congrFun (congrFun (congrFun (congrFun (congrFun h.store _) _) _) _) _
    | (rename_i rd id ofs
       show Outcome.Next (write rs (.IR rd) (rel'.high ge' id ofs)) m = _
       rw [h.high]; rfl)
    | (rename_i rd r1 id ofs
       show Outcome.Next (write rs (.IR rd) (Val.addl (rs (.IR r1)) (rel'.low ge' id ofs))) m = _
       rw [h.low]; rfl)
    | (rename_i rd id
       show Outcome.Next (write rs (.IR rd) (LCC.Genv.symbol_address ge' id 0)) m = _
       rw [h.address]; rfl)
    | (cases ‹Isize› <;> rfl)
    | (cases ‹Fsize› <;> rfl)
    | (cases ‹Isize› <;> cases ‹Fsize› <;> rfl)

/-- Fall through and leave the stack pointer alone. -/
def Falls (rs rs' : Regset) : Prop :=
  rs' .PC = Val.offset_ptr (rs .PC) POfs.one ∧ rs' .SP = rs .SP

theorem falls_write {rs : Regset} {r : Ireg} {v : Val} : Falls rs (write rs (.IR r) v) := ⟨rfl, rfl⟩

theorem falls_load {rel ge chunk transf a r rs m rs' m'}
    (h : exec_load rel ge chunk transf a r rs m = .Next rs' m')
    (hr : r ≠ .PC ∧ r ≠ .SP) : Falls rs rs' ∧ m' = m := by
  unfold exec_load at h
  split at h
  · contradiction
  · cases h
    refine ⟨⟨?_, ?_⟩, rfl⟩
    · simp [write, nextinstr, Asm.set, Ne.symm hr.1]
    · simp [write, nextinstr, Asm.set, Ne.symm hr.2]

theorem falls_store {rel ge chunk a v rs m rs' m'}
    (h : exec_store rel ge chunk a v rs m = .Next rs' m') : Falls rs rs' := by
  unfold exec_store at h
  split at h
  · contradiction
  · cases h
    exact ⟨rfl, rfl⟩

theorem falls_compare_float (rs : Regset) (v w : Val) : Falls rs (nextinstr (compare_float rs v w)) := by
  unfold compare_float
  split <;> exact ⟨rfl, rfl⟩

theorem falls_compare_single (rs : Regset) (v w : Val) : Falls rs (nextinstr (compare_single rs v w)) := by
  unfold compare_single
  split <;> exact ⟨rfl, rfl⟩

set_option maxHeartbeats 4000000 in
theorem plain_falls {rel ge f i rs m rs' m'} (p : plain i = true)
    (h : exec_instr rel ge f i rs m = .Next rs' m') : Falls rs rs' := by
  cases i
  case Paddimm sz rd r1 n =>
    cases sz <;> cases rd <;> first | (simp [plain] at p; done) | (cases h; exact ⟨rfl, rfl⟩)
  case Psubimm sz rd r1 n =>
    cases sz <;> cases rd <;> first | (simp [plain] at p; done) | (cases h; exact ⟨rfl, rfl⟩)
  case Pmov rd r1 => cases rd <;> first | (simp [plain] at p; done) | (cases h; exact ⟨rfl, rfl⟩)
  case Paddext rd r1 r2 x =>
    cases rd <;> first | (simp [plain] at p; done) | (cases h; exact ⟨rfl, rfl⟩)
  case Psubext rd r1 r2 x =>
    cases rd <;> first | (simp [plain] at p; done) | (cases h; exact ⟨rfl, rfl⟩)
  case Pfcmp sz _ _ =>
    cases sz <;> cases h <;> first | exact falls_compare_float _ _ _ | exact falls_compare_single _ _ _
  case Pfcmp0 sz _ =>
    cases sz <;> cases h <;> first | exact falls_compare_float _ _ _ | exact falls_compare_single _ _ _
  all_goals first
    | (cases p; done)
    | (cases h; exact ⟨rfl, rfl⟩)
    | (cases ‹Isize› <;> cases h <;> exact ⟨rfl, rfl⟩)
    | (cases ‹Fsize› <;> cases h <;> exact ⟨rfl, rfl⟩)
    | (cases ‹Isize› <;> cases ‹Fsize› <;> cases h <;> exact ⟨rfl, rfl⟩)
    | exact (falls_load h (by decide)).1
    | exact (falls_load h (by constructor <;> intro e <;> cases e)).1
    | exact falls_store h
    | (cases ‹Isize› <;> exact (falls_load h (by constructor <;> intro e <;> cases e)).1)

set_option maxRecDepth 4096 in
/-- The expanded machine agrees on every instruction that is not a frame
    pseudo-instruction, wherever unexpanded assembly has a behavior. -/
theorem exec_expanded {rel ge f i rs m rs' m'} (h : exec_instr rel ge f i rs m = .Next rs' m')
    (alloc : ∀ sz link ra, i ≠ .Pallocframe sz link ra) (free : ∀ sz link, i ≠ .Pfreeframe sz link) :
    Expanded.exec rel ge f i rs m = .Next rs' m' := by
  have load : ∀ {chunk a r}, exec_load rel ge chunk (fun v => v) a r rs m = .Next rs' m' →
      Expanded.load rel ge chunk a r rs m = .Next rs' m' := by
    intro chunk a r h
    unfold exec_load at h
    split at h
    · contradiction
    · rename_i v hv
      cases a <;> first
        | (simp only [Asm.eval_addressing, Mem.loadv] at hv; contradiction)
        | (simp only [Expanded.load, Expanded.writesBack, Expanded.address, hv]; exact h)
  have store : ∀ {chunk a r}, exec_store rel ge chunk a (rs r) rs m = .Next rs' m' →
      Expanded.store rel ge chunk a r rs m = .Next rs' m' := by
    intro chunk a r h
    unfold exec_store at h
    split at h
    · contradiction
    · rename_i v hv
      cases a <;> first
        | (simp only [Asm.eval_addressing, Mem.storev] at hv; contradiction)
        | (simp only [Expanded.store, Expanded.writesBack, Expanded.address, hv]; exact h)
  cases i
  case Pallocframe => exact absurd rfl (alloc _ _ _)
  case Pfreeframe => exact absurd rfl (free _ _)
  case Pldrx | Pldrw => exact load h
  case Pstrx | Pstrw | Pstrh | Pstrb => exact store h
  case Pldrh sz _ _ | Pldrb sz _ _ =>
    cases sz
    · exact load h
    · exact h
  case Pldp | Pstp | Pcls | Pclz | Prev | Prev16 | Prbit | Pfsqrt | Pfmadd | Pfmsub | Pfnmadd
      | Pfnmsub | Pnop | Pcfi_adjust => cases h
  all_goals exact h

/-! ## Extracting a run -/

/-- The instructions of `c`, executed in order. -/
inductive Run (rel : Relocation) (ge : Genv) : Code → Regset → Mem → Regset → Mem → Prop where
  | nil {rs m} : Run rel ge [] rs m rs m
  | cons {i c rs m rs₁ m₁ rs₂ m₂} (h : ∀ f, exec_instr rel ge f i rs m = .Next rs₁ m₁)
      (tail : Run rel ge c rs₁ m₁ rs₂ m₂) : Run rel ge (i :: c) rs m rs₂ m₂

/-- The program environment that contains one function only. -/
def isolated (ge : Genv) (b : Block) (f : Function) (h : Pos.lt b ge.genv_next) : Genv :=
  { ge with
    genv_defs := PTree.set b (.Gfun (.Internal f)) (PTree.empty _)
    genv_defs_range := by
      intro b' g hg
      rw [PTree.gsspec] at hg
      split at hg
      · rename_i e
        exact e ▸ h
      · rw [PTree.gempty] at hg
        contradiction }

theorem isolated_find {ge : Genv} {b : Block} {f : Function} {h : Pos.lt b ge.genv_next} :
    LCC.Genv.find_funct_ptr (isolated ge b f h) b = some (.Internal f) := by
  simp only [LCC.Genv.find_funct_ptr, LCC.Genv.find_def, isolated, PTree.gss]

open Classical in
/-- `rel` at `ge`, moved to another environment with the same symbols. -/
noncomputable def moved (rel : Relocation) (ge ge' : Genv)
    (same : ∀ id ofs, LCC.Genv.symbol_address ge' id ofs = LCC.Genv.symbol_address ge id ofs) :
    Relocation where
  low g := if g = ge' then rel.low ge else rel.low g
  high g := if g = ge' then rel.high ge else rel.high g
  high_low g id ofs := by
    by_cases h : g = ge'
    · subst h
      simp only [if_true, rel.high_low, same]
    · simp only [if_neg h, rel.high_low]

theorem moved_same {rel : Relocation} {ge ge' : Genv}
    (same : ∀ id ofs, LCC.Genv.symbol_address ge' id ofs = LCC.Genv.symbol_address ge id ofs) :
    SameSymbols rel (moved rel ge ge' same) ge ge' :=
  ⟨by simp only [moved, if_true], by simp only [moved, if_true], same⟩

theorem position_injective {a b : Code} (ha : list_length_z a ≤ POfs.max_unsigned)
    (hb : list_length_z b ≤ POfs.max_unsigned)
    (h : POfs.repr (list_length_z a) = POfs.repr (list_length_z b)) : a.length = b.length := by
  have e := congrArg POfs.unsigned h
  rw [show POfs.unsigned (POfs.repr (list_length_z a)) = list_length_z a from
      I64.unsigned_repr _ (by simp [list_length_z]) ha,
    show POfs.unsigned (POfs.repr (list_length_z b)) = list_length_z b from
      I64.unsigned_repr _ (by simp [list_length_z]) hb] at e
  simp only [list_length_z] at e
  omega

theorem position_unsigned {a : Code} (ha : list_length_z a ≤ POfs.max_unsigned) :
    POfs.unsigned (POfs.repr (list_length_z a)) = list_length_z a :=
  I64.unsigned_repr _ (by simp [list_length_z]) ha

theorem position_next (pre : Code) (i : Instruction) :
    POfs.add (POfs.repr (list_length_z pre)) POfs.one = POfs.repr (list_length_z (pre ++ [i])) := by
  simp only [list_length_z, List.length_append, List.length_cons, List.length_nil,
    Nat.zero_add, Int.natCast_add, Int.natCast_one, POfs.add, POfs.repr, I64.add, I64.repr, BitVec.ofInt_add]
  rfl

theorem find_instr_end (c : Code) : find_instr (list_length_z c) c = none := by
  unfold find_instr
  induction c with
  | nil => rfl
  | cons a c ih =>
    rw [list_nth_z, if_neg (by simp [list_length_z]; omega)]
    simpa [list_length_z] using ih

private theorem extract [ExternalCalls] {abi : Archi.AbiKind} {rel rel' : Relocation} {ge ge' : Genv}
    (same : SameSymbols rel rel' ge ge') {b : Block} {f : Function}
    (fn : LCC.Genv.find_funct_ptr ge' b = some (.Internal f))
    (bound : list_length_z f.fn_code ≤ POfs.max_unsigned)
    {s s' : State} {tr : Trace} (run : Star (Asm.Step abi rel') ge' s tr s') (silent : tr = E0) :
    ∀ {pre c rs m t m'}, s = .State rs m → s' = .State t m' → f.fn_code = pre ++ c →
      (∀ i ∈ c, plain i = true) → rs .PC = .Vptr b (POfs.repr (list_length_z pre)) →
      t .PC = .Vptr b (POfs.repr (list_length_z f.fn_code)) → Run rel ge c rs m t m' := by
  have size : ∀ {pre c}, f.fn_code = pre ++ c → list_length_z pre ≤ POfs.max_unsigned := by
    intro pre c h
    rw [h] at bound
    simp only [list_length_z, List.length_append] at bound ⊢
    omega
  induction run with
  | refl s =>
    intro pre c rs m t m' e e' code p pc pc'
    cases e.symm.trans e'
    have len := position_injective (size code) bound (Val.Vptr.inj (pc.symm.trans pc')).2
    rw [code, List.length_append] at len
    obtain rfl : c = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact .nil
  | @step s₀ s₁ s₂ t₁ t₂ tt h tail ht ih =>
    intro pre c rs m t m' e e' code p pc pc'
    subst e
    have silent' : t₁ = E0 ∧ t₂ = E0 := List.append_eq_nil_iff.mp (ht.symm.trans silent)
    cases c with
    | nil =>
      have code' : f.fn_code = pre := by simpa using code
      have fetch : ∀ {ofs}, rs .PC = .Vptr b ofs → find_instr (POfs.unsigned ofs) f.fn_code = none := by
        intro ofs h'
        rw [← (Val.Vptr.inj (pc.symm.trans h')).2, position_unsigned (size code), ← code', find_instr_end]
      cases h with
      | exec_step_internal b' ofs f' i _ _ _ _ hpc hf hi _ =>
        cases (Val.Vptr.inj (pc.symm.trans hpc)).1
        cases hf.symm.trans fn
        rw [fetch hpc] at hi
        contradiction
      | exec_step_builtin b' ofs f' _ _ _ _ _ _ _ _ _ _ hpc hf hi _ _ _ =>
        cases (Val.Vptr.inj (pc.symm.trans hpc)).1
        cases hf.symm.trans fn
        rw [fetch hpc] at hi
        contradiction
      | exec_step_external b' _ _ _ _ _ _ _ _ hpc hf _ _ _ =>
        cases (Val.Vptr.inj (pc.symm.trans hpc)).1
        cases hf.symm.trans fn
    | cons i c =>
      have fetch : ∀ {ofs}, rs .PC = .Vptr b ofs → find_instr (POfs.unsigned ofs) f.fn_code = some i := by
        intro ofs h'
        rw [← (Val.Vptr.inj (pc.symm.trans h')).2, position_unsigned (size code), code, find_instr_append]
      cases h with
      | exec_step_internal b' ofs f' i' _ _ rs₁ m₁ hpc hf hi ex =>
        cases (Val.Vptr.inj (pc.symm.trans hpc)).1
        cases hf.symm.trans fn
        cases (fetch hpc).symm.trans hi
        have pi := p i (by simp)
        refine .cons (fun f₀ => (same.exec pi f₀ _ rs m).symm.trans ex) ?_
        refine ih silent'.2 rfl e' (pre := pre ++ [i]) (by simpa using code)
          (fun j hj => p j (by simp [hj])) ?_ pc'
        rw [(plain_falls pi ex).1, pc]
        exact congrArg _ (position_next pre i)
      | exec_step_builtin b' ofs f' _ _ _ _ _ _ _ _ _ _ hpc hf hi _ _ _ =>
        cases (Val.Vptr.inj (pc.symm.trans hpc)).1
        cases hf.symm.trans fn
        have pi := p i (by simp)
        cases (fetch hpc).symm.trans hi
        cases pi
      | exec_step_external b' _ _ _ _ _ _ _ _ hpc hf _ _ _ =>
        cases (Val.Vptr.inj (pc.symm.trans hpc)).1
        cases hf.symm.trans fn

/-- Nothing can happen at the end of a program. -/
def Ends [ExternalCalls] (abi : Archi.AbiKind) (rel : Relocation) (ge : Genv) (rs : Regset) (c : Code) :
    Prop :=
  c = [] → ∀ m t s, ¬ Asm.Step abi rel ge (.State rs m) t s

theorem Ends.nonempty [ExternalCalls] {abi : Archi.AbiKind} {rel : Relocation} {ge : Genv} {rs : Regset}
    {c : Code} {m : Mem} {t : Trace} {s : State} (h : Ends abi rel ge rs c)
    (run : Plus (Asm.Step abi rel) ge (.State rs m) t s) : c ≠ [] := by
  intro e
  cases run with
  | left first _ _ => exact h e _ _ _ first

/-- Replay a fragment: a theorem about unexpanded executions of `c`, valid in
    every environment with the symbols of `ge`, yields a run of `c`. -/
theorem isolate [ExternalCalls] (abi : Archi.AbiKind) {rel : Relocation} {ge : Genv} {c k : Code}
    {rs : Regset} {m : Mem} {Q : Regset → Mem → Prop} (p : ∀ i ∈ c, plain i = true)
    (loc : Located ge rs (c ++ k))
    (thm : ∀ (rel' : Relocation) (ge' : Genv),
      (∀ id, LCC.Genv.find_symbol ge' id = LCC.Genv.find_symbol ge id) → Ends abi rel' ge' rs c →
      Located ge' rs c → ∃ t m', Star (Asm.Step abi rel') ge' (.State rs m) E0 (.State t m') ∧
        Located ge' t [] ∧ SameBlock rs t ∧ Q t m') :
    ∃ t m', Run rel ge c rs m t m' ∧ Q t m' := by
  obtain ⟨b, f, pre, fn, bound, code, pc⟩ := loc
  have below : Pos.lt b ge.genv_next := by
    unfold LCC.Genv.find_funct_ptr LCC.Genv.find_def at fn
    split at fn
    · rename_i h
      exact ge.genv_defs_range h
    · contradiction
  let g : Function := ⟨f.fn_sig, pre ++ c⟩
  let ge' := isolated ge b g below
  have same : ∀ id ofs, LCC.Genv.symbol_address ge' id ofs = LCC.Genv.symbol_address ge id ofs :=
    fun _ _ => rfl
  have gb : list_length_z g.fn_code ≤ POfs.max_unsigned := by
    rw [code] at bound
    simp only [g, list_length_z, List.length_append] at bound ⊢
    omega
  have ends : Ends abi (moved rel ge ge' same) ge' rs c := by
    rintro rfl m t s h
    have ge_eq : g.fn_code = pre := List.append_nil pre
    have none : ∀ {ofs i}, rs .PC = .Vptr b ofs → find_instr (POfs.unsigned ofs) g.fn_code ≠ some i := by
      intro ofs i h' find
      rw [ge_eq] at gb
      rw [ge_eq, (Val.Vptr.inj (h'.symm.trans pc)).2, position_unsigned gb, find_instr_end] at find
      cases find
    cases h with
    | exec_step_internal b' _ f' _ _ _ _ _ pc' fn' find' _ =>
      cases (Val.Vptr.inj (pc'.symm.trans pc)).1
      cases fn'.symm.trans isolated_find
      exact none pc' find'
    | exec_step_builtin b' _ f' _ _ _ _ _ _ _ _ _ _ pc' fn' find' _ _ _ =>
      cases (Val.Vptr.inj (pc'.symm.trans pc)).1
      cases fn'.symm.trans isolated_find
      exact none pc' find'
    | exec_step_external b' _ _ _ _ _ _ _ _ pc' fn' _ _ _ =>
      cases (Val.Vptr.inj (pc'.symm.trans pc)).1
      cases fn'.symm.trans isolated_find
  obtain ⟨t, m', run, stop, block, q⟩ := thm (moved rel ge ge' same) ge' (fun _ => rfl) ends
    ⟨b, g, pre, isolated_find, gb, rfl, pc⟩
  obtain ⟨b', f', pre', fn', _, code', pc'⟩ := stop
  obtain ⟨ofs, h⟩ := block b ⟨_, pc⟩
  cases (Val.Vptr.inj (h.symm.trans pc')).1
  cases fn'.symm.trans isolated_find
  have e : g.fn_code = pre' := by simpa using code'
  refine ⟨t, m', extract (moved_same same) isolated_find gb run rfl rfl rfl rfl p pc ?_, q⟩
  rw [e]
  exact pc'

/-! ## Replaying a run on the expanded machine -/

theorem step_at [ExternalCalls] (abi : Archi.AbiKind) {rel : Relocation} {ge : Genv}
    {rs rs' : Regset} {i : Instruction} {k : Code} {m m' : Mem} (loc : Located ge rs (i :: k))
    (al : Expanded.usesSP i = true → Expanded.Aligned (rs .SP))
    (run : ∀ f, Expanded.exec rel ge f i rs m = .Next rs' m') :
    Expanded.Step abi rel ge (.State rs m) E0 (.State rs' m') := by
  obtain ⟨b, ofs, f, pc, fn, find⟩ := loc.fetch
  exact .internal b ofs f i rs m rs' m' pc fn find al (run f)

theorem plain_not_frame {i : Instruction} (p : plain i = true) :
    (∀ sz link ra, i ≠ .Pallocframe sz link ra) ∧ (∀ sz link, i ≠ .Pfreeframe sz link) := by
  constructor <;> intros <;> rintro rfl <;> cases p

theorem Run.steps [ExternalCalls] (abi : Archi.AbiKind) {rel : Relocation} {ge : Genv}
    {c k : Code} {rs t : Regset} {m m' : Mem} (run : Run rel ge c rs m t m')
    (p : ∀ i ∈ c, plain i = true) (loc : Located ge rs (c ++ k)) (al : Expanded.Aligned (rs .SP)) :
    Star (Expanded.Step abi rel) ge (.State rs m) E0 (.State t m') ∧
      (c ≠ [] → Plus (Expanded.Step abi rel) ge (.State rs m) E0 (.State t m')) ∧
      Located ge t k ∧ t .SP = rs .SP ∧ SameBlock rs t := by
  induction run with
  | nil => exact ⟨.refl _, fun h => absurd rfl h, loc, rfl, fun _ h => h⟩
  | @cons i c rs m rs₁ m₁ rs₂ m₂ h tail ih =>
    have pi := p i (by simp)
    obtain ⟨pc, sp⟩ := plain_falls pi (h ⟨signature_main, []⟩)
    have step : Expanded.Step abi rel ge (.State rs m) E0 (.State rs₁ m₁) :=
      step_at abi loc (fun _ => al)
        (fun f => exec_expanded (h f) (plain_not_frame pi).1 (plain_not_frame pi).2)
    obtain ⟨rest, _, next, sp', block⟩ := ih (fun j hj => p j (by simp [hj])) (loc.next pc) (sp ▸ al)
    exact ⟨.step step rest rfl, fun _ => .left step rest rfl, next, sp'.trans sp,
      fun b hb => block b (same_block_next pc b hb)⟩

/-- `isolate` followed by a replay. -/
theorem replay [ExternalCalls] (abi : Archi.AbiKind) {rel : Relocation} {ge : Genv} {c k : Code}
    {rs : Regset} {m : Mem} {Q : Regset → Mem → Prop} (p : ∀ i ∈ c, plain i = true)
    (loc : Located ge rs (c ++ k)) (al : Expanded.Aligned (rs .SP))
    (thm : ∀ (rel' : Relocation) (ge' : Genv),
      (∀ id, LCC.Genv.find_symbol ge' id = LCC.Genv.find_symbol ge id) → Ends abi rel' ge' rs c →
      Located ge' rs c → ∃ t m', Star (Asm.Step abi rel') ge' (.State rs m) E0 (.State t m') ∧
        Located ge' t [] ∧ SameBlock rs t ∧ Q t m') :
    ∃ t m', Star (Expanded.Step abi rel) ge (.State rs m) E0 (.State t m') ∧
      (c ≠ [] → Plus (Expanded.Step abi rel) ge (.State rs m) E0 (.State t m')) ∧
      Located ge t k ∧ t .SP = rs .SP ∧ SameBlock rs t ∧ Q t m' := by
  obtain ⟨t, m', run, q⟩ := isolate abi p loc thm
  obtain ⟨star, plus, next, sp, block⟩ := run.steps abi p loc al
  exact ⟨t, m', star, plus, next, sp, block, q⟩

end LCC.AArch64.Expand
