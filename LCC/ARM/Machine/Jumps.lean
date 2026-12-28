/- Branches, calls and returns, and with them all instructions. -/
import LCC.ARM.Machine.World
import LCC.ARM.Machine.Division

namespace LCC.ARM.A32
open Asm Preg
open Expanded (Regs)

attribute [local instance] byteOffsets

variable [Caller] {A : Place} {Z : Zones} {T : Address → Prop} {rs rs' : Regset} {r r' : Regs} {m m' : Mem} {s s' s₁ : MState} {l : List Item}
  {ge : Genv Asm.Fundef} {cfg : Config} {f : Function} {i : Instruction} {v : Val} {w : BitVec 32} {b : Block} {o : Int32} {base : Address}
  {address : Ident → Option Address} {library : Address → Option ExternalFunction} {lbl : Pos} {t : Target} {st' : Expanded.State}

/-- At least one instruction is executed. -/
def Ran (t : Target) (Z : Zones) (l : List Item) (base : Address) (s s' : MState) : Prop :=
  ∃ k c x s₁, s.pc = base + BitVec.ofNat 32 (4 * k) ∧ l[k]? = some (.inst c x) ∧ c ≠ 15 ∧ perform t c x s = some s₁ ∧
    Quiet Z x s s₁ ∧ Run t Z l base s₁ s'

/-- The machine does what the instruction `i` does. Instructions without
    words do nothing, and control moves on. -/
def Moves (A : Place) (Z : Zones) (t : Target) (ge : Genv Asm.Fundef) (i : Instruction) (l : List Item) (rs : Regset) (s : MState)
    (st : Expanded.State) : Prop :=
  ∃ s', (Ran t Z l s.pc s s' ∨ s' = s ∧ words i = 0 ∧ st.regs.rs PC = Val.offset_ptr (rs PC) 1) ∧
    Start A Z st.regs st.m s' ∧ PcRel A ge st.regs.rs s'

theorem linked_same {st st₁ : Expanded.State} (hi : branches i = false) : Expanded.linked ge f i st st₁ = st₁ := by
  cases i <;> first | rfl | cases hi

theorem words_le {c : Code} {n : Nat} (h : c[n]? = some i) : words i ≤ codeWords c := by
  have := byteOffset_succ h
  have := byteOffset_le c (n+1)
  omega

/-- An instruction after which the next one follows. -/
theorem Fits.moves (h : Fits A Z t i l s st') (here : Here A T address library ge f b o base i rs s)
    (hpc : st'.regs.rs PC = Val.offset_ptr (rs PC) 1) : Moves A Z t ge i l rs s st' := by
  obtain ⟨s', run, start, pc⟩ := h
  refine ⟨s', ?_, start, here.step hpc pc⟩
  cases run with
  | done =>
    refine .inr ⟨rfl, ?_, hpc⟩
    have := words_le here.instr
    have := here.placed.sizes
    have e := congrArg BitVec.toNat pc
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at e
    omega
  | step k h₁ h₂ h₃ h₄ h₅ h₆ => exact .inl ⟨k, _, _, _, h₁, h₂, h₃, h₄, h₅, h₆⟩

/-! ## Branches to labels -/

theorem jumpTo_some {c : BitVec 4} {link : Bool} {source : Address} {target : Option Address} {x : Item}
    (h : jumpTo c link source target = some x) :
    ∃ d a, x = .inst c (.branch link d) ∧ target = some a ∧ source + 8 + d.signExtend 32 <<< 2 = a := by
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
  refine ⟨d, a, (Option.some.inj h).symm, ha, ?_⟩
  unfold distance at hd
  dsimp only at hd
  split at hd <;> cases hd
  assumption

theorem exec_branch {link : Bool} {d : BitVec 24} : exec t (.branch link d) s =
    some { (if link then s.setR 14 (s.pc + 4) else s) with pc := s.pc + 8 + d.signExtend 32 <<< 2 } := rfl

theorem goto_some {rs : Regset} {st : Asm.State} (h : goto_label f lbl rs m = some st) (hpc : rs PC = .Vptr b o) :
    ∃ pos, label_pos lbl 0 f.fn_code = some pos ∧ st = ⟨set rs PC (.Vptr b (I32.repr pos)), m⟩ := by
  obtain ⟨pos, hp, h⟩ := Option.bind_eq_some_iff.mp h
  rw [hpc] at h
  exact ⟨pos, hp, (Option.some.inj h).symm⟩

/-- Arriving at a label. -/
theorem Here.goto (here : Here A T address library ge f b o base i rs s) {pos : Nat} {a : Address}
    (hp : label_pos lbl 0 f.fn_code = some pos) (ha : (env address f base).label lbl = some a) (hs : s'.pc = a) :
    PcRel A ge (set rs' PC (.Vptr b (I32.repr pos))) s' := by
  obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp ha
  obtain ⟨le, off⟩ := label_offset hp hk
  have small : (I32.repr (pos : Int)).toNat = pos := by
    rw [repr_nat, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt le here.placed.sizes.1)
  refine ⟨?_, ?_, ?_⟩
  · intro b' o' f' hpc' hf' _
    rw [set_same] at hpc'
    cases hpc'
    cases here.func.symm.trans hf'
    refine ⟨base, here.place, ?_⟩
    rw [small, off, hs]; rfl
  · intro b' ef hpc' hf'
    rw [set_same] at hpc'
    obtain ⟨rfl, -⟩ := Val.Vptr.inj hpc'
    cases here.func.symm.trans hf'
  · intro n hpc'
    rw [set_same] at hpc'
    cases hpc'

/-- The program counter, as a register of both, does not matter for the rest. -/
theorem Start.goto (st : Start A Z r m s) (v : Val) (a : Address) : Start A Z ⟨set r.rs PC v, r.odd⟩ m { s with pc := a } :=
  ⟨st.regs.congr rfl (st.regs.core.congr (fun q hq => set_other _ _ _ _ hq) rfl rfl rfl) rfl fun f => by simp [Asm.set], st.mem, st.layout⟩

theorem Start.of (st : Start A Z r m s) : Start A Z (.of r.rs) m s := ⟨st.regs.core.of, st.mem, st.layout⟩

/-- One word that is a branch. -/
theorem Ran.branch {c : BitVec 4} {link : Bool} {d : BitVec 24} (hl : l = [.inst c (.branch link d)]) (hc : c ≠ 15)
    (h : holds c s.flags = true) : Ran t Z l s.pc s
      { (if link then s.setR 14 (s.pc + 4) else s) with pc := s.pc + 8 + d.signExtend 32 <<< 2 } := by
  subst hl
  refine ⟨0, _, _, _, by simp, rfl, hc, (perform_do h).trans exec_branch, ⟨fun x _ => ?_, .none rfl⟩, .done _⟩
  split <;> rfl

theorem Ran.not {c : BitVec 4} {x : Inst} (hl : l = [.inst c x]) (hc : c ≠ 15) (h : holds c s.flags = false)
    (hr : Reads Z x s := by exact .none rfl) : Ran t Z l s.pc s s.next := by
  subst hl
  exact ⟨0, _, _, _, by simp, rfl, hc, perform_not h, ⟨fun x _ => rfl, hr⟩, .done _⟩

theorem cond_moves (st : Start A Z r m s) (here : Here A T address library ge f b o base i r.rs s) (c : Testcond)
    (hw : words i = 1) (hl : (jumpTo (condition c) false s.pc ((env address f base).label lbl)).bind (fun x => some [x]) = some l)
    {st₁ : Asm.State} (h : (eval_testcond c r.rs).bind (fun t => if t then goto_label f lbl r.rs m else some ⟨nextinstr r.rs, m⟩) = some st₁) :
    Moves A Z t ge i l r.rs s ⟨.of st₁.rs, st₁.m⟩ := by
  obtain ⟨x, hx, hl⟩ := Option.bind_eq_some_iff.mp hl
  obtain ⟨d, a, rfl, ha, hd⟩ := jumpTo_some hx
  obtain ⟨t', ht, h⟩ := Option.bind_eq_some_iff.mp h
  have hold := (st.regs.core.flags.cond ht).1
  cases t' with
  | true =>
    obtain ⟨pos, hp, rfl⟩ := goto_some h here.pc
    refine ⟨_, .inl (.branch (Option.some.inj hl).symm (condition_ne c).1 hold), (st.goto _ _).of, here.goto hp ha hd⟩
  | false =>
    cases h
    refine ⟨_, .inl (.not (Option.some.inj hl).symm (condition_ne c).1 hold),
      ⟨st.regs.core.next.of, st.mem, st.layout⟩, here.step (by simp [Expanded.Regs.of, nextinstr]) (by rw [hw]; rfl)⟩

/-! ## Jump tables -/

theorem tableTo_length {e : Env} {source : Address} {tbl : List Pos} {l : List Item} (h : tableTo e source tbl = some l) :
    l.length = tbl.length := by
  induction tbl generalizing source l with
  | nil => cases h; rfl
  | cons q tbl ih =>
    obtain ⟨x, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨l', h', h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    simp [ih h']

theorem tableTo_get {e : Env} {source : Address} {tbl : List Pos} {l : List Item} (h : tableTo e source tbl = some l) {n : Nat}
    (hn : tbl[n]? = some lbl) : ∃ x, l[n]? = some x ∧ jumpTo 14 false (source + BitVec.ofNat 32 (4 * n)) (e.label lbl) = some x := by
  induction tbl generalizing source l n with
  | nil => simp at hn
  | cons q tbl ih =>
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨l', h', h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    cases n with
    | zero =>
      cases hn
      exact ⟨x, rfl, by simpa using hx⟩
    | succ n =>
      obtain ⟨y, hy, hj⟩ := ih h' (by simpa using hn)
      refine ⟨y, by simpa using hy, ?_⟩
      rw [← hj, show 4 * (n+1) = 4 + 4 * n by omega, BitVec.ofNat_add, ← BitVec.add_assoc]
      rfl

theorem table_moves (st : Start A Z r m s) {q : Ireg} {tbl : List Pos}
    (here : Here A T address library ge f b o base (.Pbtbl q tbl) r.rs s)
    (hl : lower (env address f base) s.pc (.Pbtbl q tbl) = some l) {st₁ : Asm.State}
    (h : exec_misc cfg ge.symbols f (.Pbtbl q tbl) r.rs m = some st₁) :
    Moves A Z t ge (.Pbtbl q tbl) l r.rs s ⟨.of st₁.rs, st₁.m⟩ := by
  have hl : (tableTo (env address f base) (s.pc + 8) tbl).bind (fun l' => some
    (always (.alu .add false 15 14 (.shift (num q) 0 2)) :: always (.jump false 14) :: l')) = some l := hl
  obtain ⟨l', htbl, hl⟩ := Option.bind_eq_some_iff.mp hl
  cases hl
  have h : (match r.rs (.IR q) with
    | .Vint n => (tbl[n.toNat]?).bind fun l => goto_label f l (set r.rs (.IR .IR14) .Vundef) m
    | _ => none) = some st₁ := h
  split at h <;> try contradiction
  rename_i n hn
  obtain ⟨lbl, hlbl, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨pos, hp, rfl⟩ := goto_some (b := b) (o := o) h (by simpa [Asm.set] using here.pc)
  obtain ⟨x, hx, hj⟩ := tableTo_get htbl hlbl
  obtain ⟨d, a, rfl, ha, hd⟩ := jumpTo_some hj
  have value : s.x (num q) = n := (show Rep A (.Vint n) _ from hn ▸ st.regs.core.x q)
  have at_ : s.pc + 8 + n <<< 2 = s.pc + BitVec.ofNat 32 (4 * (2 + n.toNat)) := by
    rw [BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    change ((8 % 2^32) + _) % _ = _
    omega
  have e₁ : exec t (.alu .add false 15 14 (.shift (num q) 0 2)) s = some (s.setR 14 (s.pc + BitVec.ofNat 32 (4 * (2 + n.toNat)))).next := by
    have : operand s (.shift (num q) 0 2) = some (n <<< 2) := by
      simp only [operand, r_num, value]; rfl
    rw [← at_]
    simp only [exec, this, Option.bind_eq_bind, Option.bind_some, MState.r, if_true]
    rw [show alu .add (s.pc + 8) (n <<< 2) s.flags.c = ((alu .add (s.pc + 8) (n <<< 2) s.flags.c).1, (alu .add (s.pc + 8) (n <<< 2) s.flags.c).2)
      from rfl, alu_add]
    rfl
  generalize hz : (s.setR 14 (s.pc + BitVec.ofNat 32 (4 * (2 + n.toNat)))).next = s₁ at e₁
  have x14 : s₁.x 14 = s.pc + BitVec.ofNat 32 (4 * (2 + n.toNat)) := by subst hz; exact (setR_x s .IR14 .IR14 _).trans (if_pos rfl)
  have pc₁ : s₁.pc = s.pc + 4 := by subst hz; rfl
  have m₁ : s₁.mem = s.mem := by subst hz; rfl
  have e₂ : exec t (.jump false 14) s₁ = some { s₁ with pc := s.pc + BitVec.ofNat 32 (4 * (2 + n.toNat)) } := by
    simp only [exec]
    rw [x14]; rfl
  have core : Core A (set r.rs (.IR .IR14) .Vundef) s₁ := by
    subst hz
    exact (st.regs.core.setR .IR14 (v := .Vundef) trivial).congr (fun _ _ => rfl) rfl rfl rfl
  have e₃ : exec t (.branch false d) { s₁ with pc := s.pc + BitVec.ofNat 32 (4 * (2 + n.toNat)) } = some { s₁ with pc := a } := by
    have : s.pc + BitVec.ofNat 32 (4 * (2 + n.toNat)) + 8 + d.signExtend 32 <<< 2 = a := by
      rw [← hd, show (4 * (2 + n.toNat)) = 8 + 4 * n.toNat by omega, BitVec.ofNat_add, ← BitVec.add_assoc]
      rfl
    rw [exec_branch]
    simp only [Bool.false_eq_true, if_false, this]
  refine ⟨{ s₁ with pc := a }, .inl ⟨0, _, _, _, by simp, rfl, by decide, perform_always e₁, ⟨fun x _ => congrFun m₁ x, .none rfl⟩,
    .step 1 pc₁ rfl (by decide) (perform_always e₂) ⟨fun _ _ => rfl, .none rfl⟩
      (.step (2 + n.toNat) rfl (by simpa [Nat.add_comm 2] using hx) (by decide)
        (perform_always e₃) ⟨fun _ _ => rfl, .none rfl⟩ (.done _))⟩, ⟨?_, m₁ ▸ st.mem, st.layout⟩, here.goto hp ha rfl⟩
  · exact (core.congr (s' := { s₁ with pc := a }) (fun q hq => set_other _ _ _ _ hq) rfl rfl rfl).of

/-! ## All instructions -/

theorem exec_jump {link : Bool} {q : Ireg} : exec t (.jump link (num q)) s =
    some { (if link then s.setR 14 (s.pc + 4) else s) with pc := s.x (num q) } := by
  simp only [exec, num_ne, if_false]

/-- Jumps and calls: the new program counter and the return address. -/
theorem Start.enter (st : Start A Z r m s) (link : Bool) {v₁ v₂ : Val} {a : Address} (h₁ : link = true → Rep A v₁ (s.pc + 4)) :
    Start A Z ⟨set (if link then set r.rs (.IR .IR14) v₁ else r.rs) PC v₂, r.odd⟩ m
      { (if link then s.setR 14 (s.pc + 4) else s) with pc := a } := by
  cases link with
  | false => exact st.goto v₂ a
  | true =>
    have core := st.regs.core.setR .IR14 (h₁ rfl)
    exact ⟨st.regs.congr rfl (core.congr (fun q hq => set_other _ _ _ _ hq) rfl rfl rfl) rfl fun f => by simp [Asm.set],
      st.mem, st.layout⟩

theorem symbol_rep {e : Env} (ok : Linked A ge.symbols e) {id : Ident} {a : Address} (h : e.symbol id = some a) :
    Rep A (symbol_address ge.symbols id 0) a := by
  unfold symbol_address
  cases hs : ge.symbols id with
  | none => trivial
  | some b => exact ⟨a, ok _ _ _ hs h, (BitVec.add_zero a).symm⟩

/-- Marks in the code. -/
theorem set_twice {rs : Regset} {q : Preg} {a b : Val} : set (set rs q a) q b = set rs q b := by
  funext p
  simp only [Asm.set]
  split <;> rfl

theorem set_link {rs : Regset} {a v b c : Val} :
    set (set (set (set rs (.IR .IR14) a) PC v) (.IR .IR14) b) PC c = set (set rs (.IR .IR14) b) PC c := by
  funext p
  simp only [Asm.set]
  split
  · rfl
  · split <;> rfl

theorem bind_some {α β : Type} {x : Option α} {k : α → β} {y : β} (h : (x.bind fun t => some (k t)) = some y) : ∃ t, x = some t ∧ y = k t := by
  obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨t, ht, (Option.some.inj h).symm⟩

theorem idle_step (st : Start A Z r m s) (hw : words i = 0) (hl : l = []) (h : st' = ⟨⟨nextinstr r.rs, r.odd⟩, m⟩ ∨ st' = ⟨.of (nextinstr r.rs), m⟩) :
    Fits A Z t i l s st' := by
  subst hl
  have next : Start A Z ⟨nextinstr r.rs, r.odd⟩ m s := st.goto _ s.pc
  refine ⟨s, .done _, ?_, by rw [hw]; exact (BitVec.add_zero _).symm⟩
  rcases h with rfl | rfl
  · exact next
  · exact next.of

theorem arrive_symbol {id : Ident} : Expanded.arrive ge (symbol_address ge.symbols id 0) = symbol_address ge.symbols id 0 := by
  unfold symbol_address
  split
  · simp only [Expanded.arrive]
    split
    · rw [Expanded.Offsets.found_zero]
    · rfl
  · rfl

theorem exec_call {d : BitVec 24} {a : Address} (link : Bool) (hd : s.pc + 8 + d.signExtend 32 <<< 2 = a) :
    exec t (.branch link d) s = some { (if link then s.setR 14 (s.pc + 4) else s) with pc := a } := by
  rw [exec_branch, hd]

theorem Ran.one {x : Inst} (hl : l = [always x]) {link : Bool} {a : Address}
    (h : exec t x s = some { (if link then s.setR 14 (s.pc + 4) else s) with pc := a })
    (hr : Reads Z x s := by exact .none rfl) :
    Ran t Z l s.pc s { (if link then s.setR 14 (s.pc + 4) else s) with pc := a } := by
  subst hl
  refine ⟨0, _, _, _, by simp, rfl, by decide, perform_always h, ⟨fun x _ => ?_, hr⟩, .done _⟩
  split <;> rfl

theorem instruction_step (st : Start A Z r m s) (plain : Plain cfg)
    (here : Here A T address library ge f b o base i r.rs s) (sub : ∀ x, T x → Z.readable x) (hl : lower (env address f base) s.pc i = some l)
    (size : l.length = words i) (holds : Holds s.mem s.pc l) (h : Expanded.exec cfg ge.symbols f i ⟨r,m⟩ = some st') :
    Moves A Z cfg.target ge i l r.rs s (Expanded.linked ge f i ⟨r,m⟩ st') := by
  have linked : Linked A ge.symbols (env address f base) := here.world.symbol
  by_cases hb : branches i = false
  · rw [linked_same hb]
    have fits : Fits A Z cfg.target i l s st' := by
      cases hm : r.move i with
      | some r' => exact copy_step st hm hl h
      | none =>
        by_cases h₁ : arithmetic i = true
        · exact arithmetic_step st h₁ hl h
        by_cases h₂ : floating i = true
        · exact floating_step st h₂ hl (by simpa using here.pc_mod 0) holds
            (fun k hk => sub _ (here.text (by omega))) linked h
        by_cases h₃ : memory i = true
        · exact memory_step st plain.little h₃ hl h
        by_cases h₄ : blocks i = true
        · exact block_step st h₄ hl h
        by_cases h₆ : divides i = true
        · exact division_step st plain.soft h₆ hl h
        by_cases h₅ : words i = 0 ∧ l = []
        · refine idle_step st h₅.1 h₅.2 ?_
          cases i <;> first
            | cases h₅.1; done
            | cases hb; done
            | (cases h; exact .inl rfl)
            | (cases h; exact .inr rfl)
            | cases h; done
            | exact absurd h₅.1 (by simp [words])
        exfalso
        cases i <;> first
          | exact h₁ rfl
          | exact h₂ rfl
          | exact h₃ rfl
          | exact h₄ rfl
          | exact h₆ rfl
          | cases hb; done
          | cases hm; done
          | cases hl; done
          | cases h; done
          | (cases hl; exact h₅ ⟨rfl, rfl⟩)
    exact fits.moves here (falls hb h)
  · cases i <;> first | exact absurd rfl hb | skip
    case Pb lbl =>
      obtain ⟨t', h', rfl⟩ := bind_some (x := goto_label f lbl r.rs m) h
      obtain ⟨x, hx, hl⟩ := Option.bind_eq_some_iff.mp hl
      obtain ⟨d, a, rfl, ha, hd⟩ := jumpTo_some hx
      obtain ⟨pos, hp, rfl⟩ := goto_some h' here.pc
      exact ⟨_, .inl (.one (link := false) (Option.some.inj hl).symm (exec_call _ hd)), st.goto _ _, here.goto hp ha rfl⟩
    case Pbc c lbl =>
      obtain ⟨t', h', rfl⟩ := bind_some (x := (eval_testcond c r.rs).bind (fun t => if t then goto_label f lbl r.rs m else some ⟨nextinstr r.rs, m⟩)) h
      exact cond_moves st here c rfl hl h'
    case Pbne lbl =>
      obtain ⟨t', h', rfl⟩ := orElse_none (x := (eval_testcond .TCne r.rs).bind (fun t => if t then goto_label f lbl r.rs m else some ⟨nextinstr r.rs, m⟩)) h
      exact cond_moves st here .TCne rfl hl h'
    case Pbsymb id sg =>
      cases h
      obtain ⟨x, hx, hl⟩ := Option.bind_eq_some_iff.mp hl
      obtain ⟨d, a, rfl, ha, hd⟩ := jumpTo_some hx
      refine ⟨_, .inl (.one (link := false) (Option.some.inj hl).symm (exec_call _ hd)), st.goto _ _, ?_⟩
      exact here.world.enter (symbol_rep linked ha)
        (show set r.rs PC (symbol_address ge.symbols id 0) PC = _ from (set_same ..).trans arrive_symbol.symm) rfl
    case Pbreg q sg =>
      cases h
      cases hl
      have e : (Expanded.linked ge f (.Pbreg q sg) ⟨r,m⟩ ⟨⟨set r.rs PC (r.rs (.IR q)), r.odd⟩, m⟩) =
          ⟨⟨set r.rs PC (Expanded.arrive ge (r.rs (.IR q))), r.odd⟩, m⟩ := by
        simp only [Expanded.linked, set_same, set_twice]
      refine (show Moves A Z cfg.target ge _ _ r.rs s (Expanded.linked ge f (.Pbreg q sg) ⟨r,m⟩ ⟨⟨set r.rs PC (r.rs (.IR q)), r.odd⟩, m⟩) from ?_)
      rw [e]
      exact ⟨_, .inl (.one (link := false) rfl exec_jump), st.goto _ _, here.world.enter (st.regs.core.x q) (by simp [Asm.set]) rfl⟩
    case Pblsymb id sg =>
      cases h
      obtain ⟨x, hx, hl⟩ := Option.bind_eq_some_iff.mp hl
      obtain ⟨d, a, rfl, ha, hd⟩ := jumpTo_some hx
      have e : (Expanded.linked ge f (.Pblsymb id sg) ⟨r,m⟩
          ⟨⟨set (set r.rs (.IR .IR14) (Val.add (r.rs PC) Vone)) PC (symbol_address ge.symbols id 0), r.odd⟩, m⟩) =
          ⟨⟨set (set r.rs (.IR .IR14) (Expanded.linkAddress f (r.rs PC))) PC (Expanded.arrive ge (symbol_address ge.symbols id 0)), r.odd⟩, m⟩ := by
        simp only [Expanded.linked, set_link]
        simp [Asm.set]
      refine (show Moves A Z cfg.target ge _ _ r.rs s (Expanded.linked ge f (.Pblsymb id sg) ⟨r,m⟩
          ⟨⟨set (set r.rs (.IR .IR14) (Val.add (r.rs PC) Vone)) PC (symbol_address ge.symbols id 0), r.odd⟩, m⟩) from ?_)
      rw [e]
      exact ⟨_, .inl (.one (link := true) (Option.some.inj hl).symm (exec_call _ hd)), st.enter true fun _ => here.link rfl,
        here.world.enter (symbol_rep linked ha) (by simp [Asm.set]) rfl⟩
    case Pblreg q sg =>
      cases h
      cases hl
      have e : (Expanded.linked ge f (.Pblreg q sg) ⟨r,m⟩
          ⟨⟨set (set r.rs (.IR .IR14) (Val.add (r.rs PC) Vone)) PC (r.rs (.IR q)), r.odd⟩, m⟩) =
          ⟨⟨set (set r.rs (.IR .IR14) (Expanded.linkAddress f (r.rs PC))) PC (Expanded.arrive ge (r.rs (.IR q))), r.odd⟩, m⟩ := by
        simp only [Expanded.linked, set_link]
        simp [Asm.set]
      refine (show Moves A Z cfg.target ge _ _ r.rs s (Expanded.linked ge f (.Pblreg q sg) ⟨r,m⟩
          ⟨⟨set (set r.rs (.IR .IR14) (Val.add (r.rs PC) Vone)) PC (r.rs (.IR q)), r.odd⟩, m⟩) from ?_)
      rw [e]
      exact ⟨_, .inl (.one (link := true) rfl exec_jump), st.enter true fun _ => here.link rfl,
        here.world.enter (st.regs.core.x q) (by simp [Asm.set]) rfl⟩
    case Pbtbl q tbl =>
      obtain ⟨t', h', rfl⟩ := bind_some (x := exec_misc cfg ge.symbols f (.Pbtbl q tbl) r.rs m) h
      exact table_moves st here hl h'

end LCC.ARM.A32
