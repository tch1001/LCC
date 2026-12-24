/- Where the instructions of a function are in memory. Offsets into the code
   count bytes, so return addresses are the addresses that the processor
   saves. -/
import LCC.ARM.Machine.Copy
import LCC.ARM.AsmPosition

namespace LCC.ARM.A32
open Asm Preg
open Expanded (Regs)

/-! ## Positions and offsets -/

/-- The offset of the instruction at position `n`. -/
def byteOffset (c : Code) (n : Nat) : Nat := 4 * codeWords (c.take n)

theorem codeWords_append (a b : Code) : codeWords (a ++ b) = codeWords a + codeWords b := by
  induction a with
  | nil => simp [codeWords]
  | cons i a ih => simp only [List.cons_append, codeWords, ih]; omega

theorem byteOffset_succ {c : Code} {n : Nat} {i : Instruction} (h : c[n]? = some i) :
    byteOffset c (n+1) = byteOffset c n + 4 * words i := by
  simp only [byteOffset, List.take_add_one, h, Option.toList_some, codeWords_append, codeWords]
  omega

theorem codeWords_take (c : Code) (n : Nat) : codeWords c = codeWords (c.take n) + codeWords (c.drop n) := by
  rw [← codeWords_append, List.take_append_drop]

theorem byteOffset_mono (c : Code) {n k : Nat} (h : n ≤ k) : byteOffset c n ≤ byteOffset c k := by
  have e : c.take n = (c.take k).take n := by rw [List.take_take, Nat.min_eq_left h]
  unfold byteOffset
  rw [e, codeWords_take (c.take k) n]
  omega

theorem byteOffset_le (c : Code) (n : Nat) : byteOffset c n ≤ 4 * codeWords c := by
  unfold byteOffset; rw [codeWords_take c n]; omega

/-- The code has addresses for all its instructions. -/
def small (c : Code) : Bool := decide (c.length < 2^32) && decide (4 * codeWords c < 2^32)

/-- The first position with an offset. Other offsets lead to the end of the
    code, where there is nothing to execute. -/
def position (c : Code) (o : Nat) : Nat := ((List.range c.length).find? fun n => byteOffset c n = o).getD c.length

theorem position_offset {c : Code} {o : Nat} (h : position c o < c.length) : byteOffset c (position c o) = o := by
  unfold position at *
  cases e : (List.range c.length).find? fun n => decide (byteOffset c n = o) with
  | none => rw [e] at h; exact absurd h (Nat.lt_irrefl _)
  | some n => simpa using List.find?_some e

theorem position_eq {c : Code} {n : Nat} (hn : n ≤ c.length) (first : ∀ k < n, byteOffset c k ≠ byteOffset c n) :
    position c (byteOffset c n) = n := by
  unfold position
  cases e : (List.range c.length).find? fun k => decide (byteOffset c k = byteOffset c n) with
  | none =>
    rw [List.find?_eq_none] at e
    by_cases h : n < c.length
    · exact absurd (e n (List.mem_range.mpr h)) (by simp)
    · exact Nat.le_antisymm (Nat.not_lt.mp h) hn
  | some k =>
    rw [List.find?_range_eq_some] at e
    obtain ⟨he, -, before⟩ := e
    simp only [decide_eq_true_eq] at he
    rcases Nat.lt_trichotomy k n with lt | rfl | gt
    · exact absurd he (first k lt)
    · rfl
    · simpa using before n gt

theorem call_words {i : Instruction} (h : Expanded.calls i = true) : words i = 1 := by cases i <;> first | rfl | cases h

theorem repr_nat (n : Nat) : I32.repr (n : Int) = BitVec.ofNat 32 n := BitVec.ofInt_natCast 32 n

/-- Return addresses in bytes. Functions that do not fit into memory keep the
    positions. -/
def byteOffsets : Expanded.Offsets where
  saved c n := if small c then BitVec.ofNat 32 (byteOffset c n) else I32.repr n
  found c o := if small c then BitVec.ofNat 32 (position c o.toNat) else o
  found_zero c := by
    split
    · have : position c (byteOffset c 0) = 0 := position_eq (Nat.zero_le _) (by omega)
      rw [show ((0 : Int32).toNat) = byteOffset c 0 from by simp [byteOffset, codeWords], this]
      rfl
    · rfl
  found_saved := by
    intro c n i hi call _
    split
    · rename_i fits
      simp only [small, Bool.and_eq_true, decide_eq_true_eq] at fits
      have lt := (List.getElem?_eq_some_iff.mp hi).1
      have next := byteOffset_succ hi
      rw [call_words call] at next
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (byteOffset_le c _) fits.2), position_eq (by omega), repr_nat]
      intro k hk
      have := byteOffset_mono c (Nat.lt_succ_iff.mp hk)
      omega
    · rfl

/-! ## Labels -/

theorem label_words_other {l : Pos} {i : Instruction} (c : Code) (h : i ≠ .Plabel l) :
    labelWords l (i :: c) = (labelWords l c).map (words i + ·) := by
  cases i <;> try rfl
  next l' =>
    change (if l = l' then some 0 else labelWords l c) = _
    rw [if_neg fun e => h (congrArg Instruction.Plabel e.symm), show words (.Plabel l') = 0 from rfl]
    cases labelWords l c <;> simp

theorem label_pos_other {l : Pos} {i : Instruction} (n : Nat) (c : Code) (h : i ≠ .Plabel l) :
    label_pos l n (i :: c) = label_pos l (n+1) c := by
  cases i <;> try rfl
  next l' =>
    change (if l = l' then some (n+1) else label_pos l (n+1) c) = _
    rw [if_neg fun e => h (congrArg Instruction.Plabel e.symm)]

theorem label_split {l : Pos} {c : Code} {pos p k : Nat} (h : label_pos l pos c = some p) (hk : labelWords l c = some k) :
    ∃ pre suf, c = pre ++ .Plabel l :: suf ∧ p = pos + pre.length + 1 ∧ k = codeWords pre := by
  induction c generalizing pos k with
  | nil => simp [label_pos] at h
  | cons i c ih =>
    by_cases hi : i = .Plabel l
    · subst hi
      simp only [label_pos, labelWords, if_true] at h hk
      cases h; cases hk
      exact ⟨[], c, rfl, by simp, rfl⟩
    · rw [label_pos_other _ _ hi] at h
      rw [label_words_other _ hi] at hk
      obtain ⟨k', hk', rfl⟩ := Option.map_eq_some_iff.mp hk
      obtain ⟨pre, suf, rfl, hp, rfl⟩ := ih h hk'
      exact ⟨i :: pre, suf, rfl, by simp only [List.length_cons]; omega, rfl⟩

theorem label_offset {l : Pos} {c : Code} {p k : Nat} (h : label_pos l 0 c = some p) (hk : labelWords l c = some k) :
    p ≤ c.length ∧ byteOffset c p = 4 * k := by
  obtain ⟨pre, suf, rfl, rfl, rfl⟩ := label_split h hk
  refine ⟨by simp, ?_⟩
  rw [byteOffset, show pre ++ .Plabel l :: suf = (pre ++ [Instruction.Plabel l]) ++ suf by simp,
    show 0 + pre.length + 1 = (pre ++ [Instruction.Plabel l]).length by simp, List.take_left, codeWords_append]
  rfl

/-! ## Words in memory -/

theorem Holds.left {mem : Memory} {pc : Address} {a b : List Item} (h : Holds mem pc (a ++ b)) : Holds mem pc a :=
  fun k x hx => h k x (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx).1]; exact hx)

theorem Holds.right {mem : Memory} {pc : Address} {a b : List Item} (h : Holds mem pc (a ++ b)) :
    Holds mem (pc + BitVec.ofNat 32 (4 * a.length)) b := by
  intro k x hx
  have := h (a.length + k) x (by rw [List.getElem?_append_right (by omega)]; simpa using hx)
  rwa [Nat.mul_add, BitVec.ofNat_add, ← BitVec.add_assoc] at this

theorem lowerCode_cons {e : Env} {pc : Address} {i : Instruction} {c : Code} {out : List Item} (h : lowerCode e pc (i :: c) = some out) :
    ∃ l out', lower e pc i = some l ∧ l.length = words i ∧ lowerCode e (wordAt pc (words i)) c = some out' ∧ out = l ++ out' := by
  simp only [lowerCode] at h
  obtain ⟨l, hl, h⟩ := Option.bind_eq_some_iff.mp h
  by_cases size : l.length = words i
  · simp only [size, ne_eq, not_true_eq_false, if_false] at h
    obtain ⟨out', h', e⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨l, out', hl, size, h', (Option.some.inj e).symm⟩
  · simp [size] at h

theorem wordAt_add (base : Address) (n k : Nat) : wordAt (wordAt base n) k = wordAt base (n + k) := by
  unfold wordAt; rw [Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]

theorem lowerCode_split {e : Env} {pc : Address} {pre suf : Code} {i : Instruction} {out : List Item} {mem : Memory}
    (h : lowerCode e pc (pre ++ i :: suf) = some out) (hm : Holds mem pc out) :
    ∃ l, lower e (wordAt pc (codeWords pre)) i = some l ∧ l.length = words i ∧ Holds mem (wordAt pc (codeWords pre)) l := by
  induction pre generalizing pc out with
  | nil =>
    obtain ⟨l, out', h₁, h₂, -, rfl⟩ := lowerCode_cons h
    have e : wordAt pc (codeWords []) = pc := BitVec.add_zero pc
    rw [e]
    exact ⟨l, h₁, h₂, hm.left⟩
  | cons j pre ih =>
    obtain ⟨l, out', h₁, h₂, h₃, rfl⟩ := lowerCode_cons h
    have := hm.right
    rw [h₂] at this
    obtain ⟨l', h₁', h₂', h₃'⟩ := ih h₃ this
    rw [wordAt_add] at h₁' h₃'
    exact ⟨l', h₁', h₂', h₃'⟩

theorem lowerCode_length {e : Env} {pc : Address} {c : Code} {out : List Item} (h : lowerCode e pc c = some out) :
    out.length = codeWords c := by
  induction c generalizing pc out with
  | nil => cases h; rfl
  | cons i c ih =>
    obtain ⟨l, out', -, h₂, h₃, rfl⟩ := lowerCode_cons h
    rw [List.length_append, codeWords, h₂, ih h₃]

theorem code_split {c : Code} {n : Nat} {i : Instruction} (h : c[n]? = some i) : c = c.take n ++ i :: c.drop (n+1) := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.getElem_cons_drop, List.take_append_drop]

/-- The words of the instruction at position `n`. -/
theorem Holds.at {e : Env} {pc : Address} {c : Code} {i : Instruction} {out : List Item} {mem : Memory} {n : Nat}
    (hm : Holds mem pc out) (h : lowerCode e pc c = some out) (hi : c[n]? = some i) :
    ∃ l, lower e (pc + BitVec.ofNat 32 (byteOffset c n)) i = some l ∧ l.length = words i ∧
      Holds mem (pc + BitVec.ofNat 32 (byteOffset c n)) l := by
  rw [code_split hi] at h
  exact lowerCode_split h hm

/-! ## The next instruction -/

variable {cfg : Config} {ge : Symbols} {f : Function} {i : Instruction} {r r' : Regs} {rs rs' : Regset} {m : Mem}

/-- Instructions after which control may go elsewhere. -/
def branches : Instruction → Bool
  | .Pb _ | .Pbc .. | .Pbne _ | .Pbsymb .. | .Pbreg .. | .Pblsymb .. | .Pblreg .. | .Pbtbl .. => true
  | _ => false

theorem next_set {q : Preg} {v : Val} (hq : q ≠ PC) : nextinstr (set rs q v) PC = Val.offset_ptr (rs PC) 1 := by
  simp [nextinstr, set_other _ _ _ _ (Ne.symm hq)]

theorem set_regs_pc {q : Freg × Bool} {v : Val} : (r.set q v).rs PC = r.rs PC := by
  unfold Expanded.Regs.set; split <;> simp [Asm.set]

theorem move_pc (h : r.move i = some r') : r'.rs PC = r.rs PC := by
  cases i <;> cases h <;> first | rfl | simp [Asm.set, set_regs_pc]

theorem data_pc {vp : ValidPtr} (h : exec_data cfg ge vp i rs = some rs') : rs' PC = Val.offset_ptr (rs PC) 1 := by
  have e := exec_data_at (cfg := cfg) (ge := ge) (vp := vp) (i := i) (rs := rs) (v := rs PC)
  rw [at_self, h] at e
  simp only [Option.map_some, Option.some.injEq] at e
  rw [e]; exact at_pc

theorem load_pc {c : MemoryChunk} {a : Val} {q : Preg} {t : Asm.State} (h : exec_load cfg c a q rs m = some t) (hq : q ≠ PC) :
    t.rs PC = Val.offset_ptr (rs PC) 1 := by
  obtain ⟨v, -, h⟩ := Option.bind_eq_some_iff.mp h
  cases h; exact next_set hq

theorem store_pc {c : MemoryChunk} {a : Val} {q : Preg} {t : Asm.State} (h : exec_store cfg c a q rs m = some t) :
    t.rs PC = Val.offset_ptr (rs PC) 1 := by
  obtain ⟨v, -, h⟩ := Option.bind_eq_some_iff.mp h
  cases h; simp [nextinstr]

theorem instr_pc {t : Asm.State} (hi : branches i = false) (hf : Expanded.frames i = false) (h : exec_instr cfg ge f i rs m = some t) :
    t.rs PC = Val.offset_ptr (rs PC) 1 := by
  unfold exec_instr at h
  split at h
  · cases h; exact data_pc (by assumption)
  · cases i <;> first
      | cases hi; done
      | cases hf; done
      | cases h; done
      | exact load_pc h (by simp)
      | exact store_pc h

theorem sub_flags_pc {a b : Val} : Expanded.subFlags rs a b PC = rs PC := rfl
theorem add_flags_pc {a b : Val} : addFlags rs a b PC = rs PC := addFlags_keeps _ (by simp)

theorem expanded_pc {t : Asm.State} (hi : branches i = false) (h : Expanded.exec_expanded cfg f i rs m = some t) :
    t.rs PC = Val.offset_ptr (rs PC) 1 := by
  cases i <;> first
    | cases hi; done
    | cases h; done
    | (obtain ⟨-, _, -, rfl⟩ := loadPost_some h; simp [nextinstr, Asm.set]; done)
    | (obtain ⟨-, _, -, rfl⟩ := storePost_some h; simp [nextinstr, Asm.set]; done)
    | (cases h; simp [nextinstr, nextinstr_nf, undef_flags, Asm.set, sub_flags_pc, add_flags_pc]; done)
    | skip
  case Ppush =>
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
    cases h; simp [nextinstr, Asm.set]
  case Pcopy w s a d b =>
    have h : Expanded.copyFixed w s a d b rs m = some t := h
    unfold Expanded.copyFixed at h
    split at h <;> try contradiction
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [Expanded.copyScratch]
    split <;> simp [nextinstr, Asm.set]
  case Pcopy_p w s d =>
    have h : Expanded.copyPost w s d rs m = some t := h
    unfold Expanded.copyPost at h
    split at h <;> try contradiction
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h
    simp [nextinstr, Asm.set, sub_flags_pc]

theorem falls {s s' : Expanded.State} (hi : branches i = false) (h : Expanded.exec cfg ge f i s = some s') :
    s'.regs.rs PC = Val.offset_ptr (s.regs.rs PC) 1 := by
  unfold Expanded.exec at h
  split at h
  · rename_i r' hr
    cases h
    simp only [nextinstr, set_same, move_pc hr]
  · by_cases hf : Expanded.frames i = true
    · simp [hf] at h
    · simp only [hf] at h
      obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
      have pc : t.rs PC = Val.offset_ptr (s.regs.rs PC) 1 := by
        cases he : Expanded.exec_expanded cfg f i s.regs.rs s.m with
        | some t' => rw [he] at ht; cases ht; exact expanded_pc hi he
        | none => rw [he] at ht; exact instr_pc hi (by simpa using hf) ht
      cases h
      dsimp only
      split <;> exact pc

end LCC.ARM.A32
