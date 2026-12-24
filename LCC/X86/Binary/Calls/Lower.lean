/- The machine instructions of each expanded Asm instruction without memory
   or control effects, and the proof that they compute the same registers
   and flags, for every choice of the flags AMD64 leaves undefined. -/
import LCC.X86.Binary.Calls.Floating

namespace LCC.Binary.Calls

open Asm

def num (r : Ireg) : Reg := ⟨reg r,reg_lt r⟩

theorem num_inj {a b : Ireg} (h : num a = num b) : a = b := by
  revert h
  cases a <;> cases b <;> first | (intro; rfl) | (intro h; exact absurd h (by decide))

/-- All sixteen integer registers correspond. -/
def RegRel (w : World) (rs : regset) (regs : Reg → Word) : Prop :=
  ∀ r : Ireg, Rel w (rs (.IR r)) (regs (num r))

theorem RegRel.replace {w rs regs d} (h : ∀ r ≠ d, Rel w (rs (.IR r)) (regs (num r))) {v x}
    (hv : Rel w v x) : RegRel w (Pregmap.set (.IR d) v rs) (set regs (num d) x) := by
  intro r
  by_cases hr : r = d
  · subst r
    simpa [Pregmap.set, Calls.set] using hv
  · rw [show Calls.set regs (num d) x (num r) = regs (num r) from if_neg fun e => hr (num_inj e)]
    simpa [Pregmap.set, hr] using h r hr

theorem RegRel.set {w rs regs} (h : RegRel w rs regs) {d v x} (hv : Rel w v x) :
    RegRel w (Pregmap.set (.IR d) v rs) (set regs (num d) x) := .replace (fun r _ => h r) hv

def fnum : Freg → Reg
  | .XMM0 => 0 | .XMM1 => 1 | .XMM2 => 2 | .XMM3 => 3 | .XMM4 => 4 | .XMM5 => 5 | .XMM6 => 6 | .XMM7 => 7
  | .XMM8 => 8 | .XMM9 => 9 | .XMM10 => 10 | .XMM11 => 11 | .XMM12 => 12 | .XMM13 => 13 | .XMM14 => 14
  | .XMM15 => 15

theorem fnum_inj {a b : Freg} (h : fnum a = fnum b) : a = b := by
  revert h
  cases a <;> cases b <;> first | (intro; rfl) | (intro h; exact absurd h (by decide))

/-- The low halves of all vector registers correspond. -/
def FloatRel (w : World) (rs : regset) (xmm : Reg → Word) : Prop :=
  ∀ r : Freg, Rel w (rs (.FR r)) (xmm (fnum r))

theorem FloatRel.set {w rs xmm} (h : FloatRel w rs xmm) {d v x} (hv : Rel w v x) :
    FloatRel w (Pregmap.set (.FR d) v rs) (set xmm (fnum d) x) := by
  intro r
  by_cases hr : r = d
  · subst r
    simpa [Pregmap.set, Calls.set] using hv
  · rw [show Calls.set xmm (fnum d) x (fnum r) = xmm (fnum r) from if_neg fun e => hr (fnum_inj e)]
    simpa [Pregmap.set, hr] using h r

/-! ## Machine effects outside the destination -/

def Move.writes : Move → List Reg
  | .load _ _ d | .merge _ d | .lea d => [d]
  | .store .. | .loadV .. | .storeV .. | .mask .. => []

def Vector.writes : Vector → List Reg
  | .toInt _ _ d _ => [d]
  | _ => []

def Op.writes : Op → List Reg
  | .mov _ d _ | .literal d _ | .lea32 d _ | .lea64 d _ | .load _ d _ | .unary _ _ d
  | .mul _ d _ _ | .shift _ _ d _ | .cmov _ d _ | .setcc _ d | .movzb d _ | .movslq d _ | .widen d _
  | .narrow _ _ d _ | .shld d _ _ => [d]
  | .vector k => k.writes
  | .move m _ | .rip m _ => m.writes
  | .alu _ k d _ => if k = .cmp ∨ k = .test then [] else [d]
  | .constant k d _ => if k = some .cmp ∨ k = some .test then [] else [d]
  | .mulPair .. | .divPair .. => [0,2]
  | .extend _ => [2]
  | .store .. | .jmp .. | .jmpReg _ | .constantV .. => []
  | .call _ | .callReg _ | .ret => [rsp]
  | .movs .. => [1,6,7]

theorem set_other {regs : Reg → Word} {d r x} (h : r ≠ d) : set regs d x r = regs r := if_neg h

theorem Move.exec_writes {m : Move} {p s} {r : Reg} (hr : r ∉ m.writes) :
    (m.exec p s).regs r = s.regs r := by
  cases m with
  | load | merge | lea => exact set_other fun e => hr (by simp [Move.writes, e])
  | store | loadV | storeV | mask => rfl

theorem Vector.exec_writes {k : Vector} {s} {r : Reg} (hr : r ∉ k.writes) : (k.exec s).regs r = s.regs r := by
  cases k with
  | toInt double wide =>
    cases double <;> cases wide <;> exact set_other fun e => hr (by simp [Vector.writes, e])
  | arith double | compare double | ofInt double => cases double <;> rfl
  | _ => rfl

/-- The instruction for an operation at an address. Plain moves of 32 and 64
    bits have their own form. -/
def Move.at (m : Move) (x : Address) : Op :=
  match m with
  | .load .b4 false d => .load false d x
  | .load .b8 false d => .load true d x
  | .store .b4 r => .store false x r
  | .store .b8 r => .store true x r
  | m => .move m x

theorem Move.at_exec {m : Move} {x next choice s} :
    (m.at x).exec next choice s = some (m.exec (x.eval s.regs) { s with rip := next }) := by
  unfold Move.at
  split <;> rfl

/-- A load of n bytes which are not taken for a value. -/
def Move.take (n : Size) (d : Reg) : Move :=
  match n with
  | .b4 | .b8 => .load n false d
  | _ => .merge n d

/-- The operation with this value as an immediate operand. -/
def Op.fill : Op → Word → Op
  | .constant (some k) d _, x => .alu true k d (.imm x.toInt)
  | .constant none d _, x => .mul true d d (some x.toInt)
  | op, _ => op

theorem Op.fill_exec {k d disp next choice s} :
    (Op.constant k d disp).exec next choice s =
      ((Op.constant k d disp).fill (BitVec.ofNat 64 (read s.mem (next + BitVec.ofInt 64 disp).toNat 8))).exec next choice s := by
  cases k <;> simp only [Op.fill, Op.exec, Source.value, BitVec.ofInt_toInt, if_true, Option.map_some, Option.getD_some]

theorem Op.exec_writes {op : Op} {next choice s t} (h : op.exec next choice s = some t)
    {r : Reg} (hr : r ∉ op.writes) : t.regs r = s.regs r := by
  cases op with
  | mov wide =>
    cases wide <;> cases h <;> exact set_other fun e => hr (by simp [Op.writes, e])
  | move | rip =>
    cases h
    exact Move.exec_writes hr
  | vector => cases h; exact Vector.exec_writes hr
  | constantV k => cases k <;> cases h <;> rfl
  | literal | lea32 | lea64 | setcc | movzb | movslq | widen | narrow | shld =>
    cases h <;> exact set_other fun e => hr (by simp [Op.writes, e])
  | load wide =>
    cases wide <;> simp only [Op.exec, if_true, if_false, Bool.false_eq_true] at h <;>
      injection h with h <;> subst h <;> exact set_other fun e => hr (by simp [Op.writes, e])
  | mul wide =>
    cases wide <;> simp only [Op.exec, if_true, if_false, Bool.false_eq_true] at h
    · generalize multiply true _ _ = p at h
      injection h with h; subst h; exact set_other fun e => hr (by simp [Op.writes, e])
    · generalize multiply true _ _ = p at h
      injection h with h; subst h; exact set_other fun e => hr (by simp [Op.writes, e])
  | shift wide =>
    cases wide <;> simp only [Op.exec, if_true, if_false, Bool.false_eq_true] at h
    · generalize Shift.apply _ _ _ _ _ = p at h
      injection h with h; subst h; exact set_other fun e => hr (by simp [Op.writes, e])
    · generalize Shift.apply _ _ _ _ _ = p at h
      injection h with h; subst h; exact set_other fun e => hr (by simp [Op.writes, e])
  | unary wide kind =>
    cases kind <;> cases wide <;>
      simp only [Op.exec, if_true, if_false, Bool.false_eq_true] at h <;>
      injection h with h <;> subst h <;> exact set_other fun e => hr (by simp [Op.writes, e])
  | cmov c =>
    cases h
    dsimp only
    split
    · exact set_other fun e => hr (by simp [Op.writes, e])
    · rfl
  | store wide => simp only [Op.exec] at h; injection h with h; subst h; rfl
  | movs rep =>
    simp only [Op.writes, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    cases rep <;> cases h
    · exact (set_other hr.2.2).trans (set_other hr.2.1)
    · exact (set_other hr.1).trans ((set_other hr.2.2).trans (set_other hr.2.1))
  | jmp | jmpReg => cases h; rfl
  | extend wide =>
    cases wide <;> simp only [Op.exec, if_true, if_false, Bool.false_eq_true] at h <;>
      injection h with h <;> subst h <;> exact set_other fun e => hr (by simp [Op.writes, e])
  | call | callReg | ret =>
    simp only [Op.exec] at h
    injection h with h
    subst h
    exact set_other fun e => hr (by simp [Op.writes, e])
  | constant k d disp =>
    rw [Op.fill_exec] at h
    cases k with
    | none =>
      simp only [Op.fill, Op.exec, if_true] at h
      generalize multiply true _ _ = p at h
      injection h with h; subst h; exact set_other fun e => hr (by simp [Op.writes, e])
    | some k =>
      cases k with
      | cmp | test => simp only [Op.fill, Op.exec, if_true] at h; injection h with h; subst h; rfl
      | _ =>
        simp only [Op.fill, Op.exec, if_true] at h
        injection h with h; subst h
        exact set_other fun e => hr (by simp [Op.writes, e])
  | mulPair wide =>
    have h0 : r ≠ 0 := fun e => hr (by simp [Op.writes, e])
    have h2 : r ≠ 2 := fun e => hr (by simp [Op.writes, e])
    cases wide <;> simp only [Op.exec, if_true, if_false, Bool.false_eq_true] at h <;>
      injection h with h <;> subst h <;> exact (set_other h2).trans (set_other h0)
  | divPair wide =>
    have h0 : r ≠ 0 := fun e => hr (by simp [Op.writes, e])
    have h2 : r ≠ 2 := fun e => hr (by simp [Op.writes, e])
    cases wide <;> simp only [Op.exec, if_true, if_false, Bool.false_eq_true] at h <;>
      obtain ⟨⟨q,m⟩,_,rfl⟩ := Option.map_eq_some_iff.mp h <;>
      exact (set_other h2).trans (set_other h0)
  | alu wide k d src =>
    cases k with
    | cmp | test =>
      cases wide <;> simp only [Op.exec, if_true, if_false, Bool.false_eq_true] at h <;>
        injection h with h <;> subst h <;> rfl
    | _ =>
      cases wide <;> simp only [Op.exec, if_true, if_false, Bool.false_eq_true] at h <;>
        injection h with h <;> subst h <;>
        exact set_other fun e => hr (by simp [Op.writes, e])

/-! ## Small results

A register whose upper half is zero may be used as a 64-bit index where Asm
only knows a 32-bit integer. -/

/-- Written registers which get a value below 2^32. -/
def Op.narrows : Op → List Reg
  | .mov false d _ | .lea32 d _ | .load false d _ | .unary false _ d | .mul false d _ _ | .shift false _ d _
  | .movzb d _ | .shld d _ _ | .vector (.toInt _ false d _) => [d]
  | .narrow n _ d _ | .move (.load n _ d) _ | .rip (.load n _ d) _ => if n = .b8 then [] else [d]
  | .alu false k d _ => if k = .cmp ∨ k = .test then [] else [d]
  | .alu true .and d (.imm n) => if 0 ≤ n ∧ n < 2^32 then [d] else []
  | .literal d n => if n.toNat < 2^32 then [d] else []
  | .mulPair false .. | .divPair false .. => [0,2]
  | .extend false => [2]
  | _ => []

/-- A copied register. -/
def Op.copied (S : List Reg) : Op → List Reg
  | .mov true d x => if x ∈ S ∧ x ≠ rsp then [d] else []
  | _ => []

/-- The registers below 2^32 after an operation. Nothing is said of RSP. -/
def Op.short (S : List Reg) (op : Op) : List Reg :=
  op.narrows ++ op.copied S ++ S.filter (· ∉ op.writes)

def Short (S : List Reg) (regs : Reg → Word) : Prop := ∀ r ∈ S, r ≠ rsp → (regs r).toNat < 2^32

theorem wide_short (v : LCC.Int32) : (v.setWidth 64).toNat < 2^32 := by
  rw [BitVec.toNat_setWidth]
  omega

theorem set32_short {regs : Reg → Word} {d v} : (set32 regs d v d).toNat < 2^32 := by
  rw [show set32 regs d v d = v.setWidth 64 from if_pos rfl]
  exact wide_short v

theorem extend_short {n : Size} {sign x} (h : n ≠ .b8) : (n.extend sign x).toNat < 2^32 := by
  cases n with
  | b8 => exact (h rfl).elim
  | b4 => exact wide_short _
  | _ => cases sign <;> simp only [Size.extend] <;> first | exact wide_short _ | (simp; omega)

theorem Op.exec_narrows {op : Op} {next choice s t} (h : op.exec next choice s = some t)
    {r : Reg} (hr : r ∈ op.narrows) : (t.regs r).toNat < 2^32 := by
  have at_ : ∀ {regs : Reg → Word} {d : Reg} {v : Word}, r ∈ [d] → v.toNat < 2^32 → (set regs d v r).toNat < 2^32 := by
    intro regs d v hm hv
    rw [List.mem_singleton.mp hm, show set regs d v d = v from if_pos rfl]
    exact hv
  cases op with
  | mov wide =>
    cases wide with
    | true => exact nomatch hr
    | false => cases h; exact at_ hr (wide_short _)
  | lea32 => cases h; exact at_ hr (wide_short _)
  | literal d n =>
    cases h
    replace hr : r ∈ (if _ then _ else _) := hr
    by_cases hn : n.toNat < 2^32
    · rw [if_pos hn] at hr; exact at_ hr hn
    · rw [if_neg hn] at hr; exact nomatch hr
  | load wide =>
    cases wide with
    | true => exact nomatch hr
    | false => cases h; exact at_ hr (wide_short _)
  | movzb =>
    cases h
    exact at_ hr (by rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]; omega)
  | narrow n sign d x =>
    cases h
    replace hr : r ∈ (if _ then _ else _) := hr
    by_cases hn : n = .b8
    · rw [if_pos hn] at hr; exact nomatch hr
    · rw [if_neg hn] at hr; exact at_ hr (extend_short hn)
  | shld d x n =>
    simp only [Op.exec] at h
    injection h with h; subst h
    exact at_ hr (wide_short _)
  | move m a | rip m a =>
    cases m with
    | load n =>
      cases h
      replace hr : r ∈ (if _ then _ else _) := hr
      by_cases hn : n = .b8
      · rw [if_pos hn] at hr; exact nomatch hr
      · rw [if_neg hn] at hr; exact at_ hr (extend_short hn)
    | _ => exact nomatch hr
  | vector k =>
    cases k with
    | toInt double wide =>
      cases wide with
      | true => exact nomatch hr
      | false => cases double <;> cases h <;> exact at_ hr (wide_short _)
    | _ => exact nomatch hr
  | unary wide kind =>
    cases wide with
    | true => exact nomatch hr
    | false =>
      cases kind <;> simp only [Op.exec, if_false, Bool.false_eq_true] at h <;>
        injection h with h <;> subst h <;> exact at_ hr (wide_short _)
  | mul wide =>
    cases wide with
    | true => exact nomatch hr
    | false =>
      simp only [Op.exec, if_false, Bool.false_eq_true] at h
      generalize multiply true _ _ = p at h
      injection h with h; subst h; exact at_ hr (wide_short _)
  | shift wide =>
    cases wide with
    | true => exact nomatch hr
    | false =>
      simp only [Op.exec, if_false, Bool.false_eq_true] at h
      generalize Shift.apply _ _ _ _ _ = p at h
      injection h with h; subst h; exact at_ hr (wide_short _)
  | extend wide =>
    cases wide with
    | true => exact nomatch hr
    | false =>
      simp only [Op.exec, if_false, Bool.false_eq_true] at h
      injection h with h; subst h; exact at_ hr (wide_short _)
  | alu wide k d src =>
    cases wide with
    | true =>
      cases k with
      | and =>
        cases src with
        | reg => exact nomatch hr
        | imm n =>
          cases h
          replace hr : r ∈ (if _ then _ else _) := hr
          by_cases hn : 0 ≤ n ∧ n < 2^32
          · rw [if_pos hn] at hr
            refine at_ hr (Nat.lt_of_le_of_lt (Nat.and_le_right (m := (BitVec.ofInt 64 n).toNat)) ?_)
            rw [BitVec.toNat_ofInt]
            omega
          · rw [if_neg hn] at hr; exact nomatch hr
      | _ => exact nomatch hr
    | false =>
      simp only [Op.exec, if_false, Bool.false_eq_true] at h
      injection h with h
      subst h
      replace hr : r ∈ (if _ then _ else _) := hr
      by_cases hn : k = .cmp ∨ k = .test
      · rw [if_pos hn] at hr; exact nomatch hr
      · rw [if_neg hn] at hr
        cases k with
        | cmp => exact (hn (.inl rfl)).elim
        | test => exact (hn (.inr rfl)).elim
        | _ => exact at_ hr (wide_short _)
  | mulPair wide | divPair wide =>
    cases wide with
    | true => exact nomatch hr
    | false =>
      have two : ∀ {regs : Reg → Word} {v w : LCC.Int32}, (set32 (set32 regs 0 v) 2 w r).toNat < 2^32 := by
        intro regs v w
        rcases List.mem_cons.mp hr with rfl | hr
        · exact at_ (regs := regs) (.head _) (wide_short _)
        · exact at_ hr (wide_short _)
      simp only [Op.exec, if_false, Bool.false_eq_true] at h
      first
        | (injection h with h; subst h; exact two)
        | (obtain ⟨⟨q,m⟩,_,rfl⟩ := Option.map_eq_some_iff.mp h; exact two)
  | _ => exact nomatch hr

theorem Op.exec_short {op : Op} {next choice s t} (h : op.exec next choice s = some t) {S : List Reg}
    (hs : Short S s.regs) : Short (op.short S) t.regs := by
  intro r hr hn
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · exact Op.exec_narrows h hr
    · cases op with
      | mov wide d x =>
        cases wide with
        | false => exact nomatch hr
        | true =>
          change r ∈ (if _ then _ else _) at hr
          split at hr
          · next hx =>
            obtain rfl := List.mem_singleton.mp hr
            cases h
            change (set s.regs r (s.regs x) r).toNat < _
            rw [show set s.regs r (s.regs x) r = s.regs x from if_pos rfl]
            exact hs x hx.1 hx.2
          · exact nomatch hr
      | _ => exact nomatch hr
  · obtain ⟨hr,hw⟩ := List.mem_filter.mp hr
    rw [Op.exec_writes h (of_decide_eq_true hw)]
    exact hs r hr hn

/-! ## Operands -/

/-- Base, index and scale of an address without a symbol. -/
def address : Addrmode → Option Address
  | .Addrmode b idx (.inl d) =>
    if idx.all fun p => decide (0 ≤ p.2) then
      some ⟨b.map num,idx.map fun p => (num p.1,p.2.toNat),d⟩ else none
  | _ => none

theorem address_eval {w rs regs a x} (ge : genv) (h : address a = some x) (hr : RegRel w rs regs) :
    Rel w (eval_addrmode64 ge a rs) (x.eval regs) := by
  obtain ⟨b,idx,c⟩ := a
  cases c with
  | inr => contradiction
  | inl d =>
    simp only [address] at h
    split at h <;> try contradiction
    next hk =>
    injection h with h
    subst h
    refine Rel.addl rfl ?_ (Rel.addl rfl ?_ rfl)
    · cases b with
      | none => rfl
      | some r => exact hr r
    · cases idx with
      | none => rfl
      | some p =>
        obtain ⟨r,k⟩ := p
        have hk : 0 ≤ k := of_decide_eq_true hk
        dsimp only [Option.map, Option.getD]
        split
        next he =>
          subst he
          change Rel w (rs (.IR r)) (regs (num r) * 1#64)
          rw [BitVec.mul_one]
          exact hr r
        next =>
          refine Rel.mull rfl (hr r) ?_
          rw [Rel.long]
          obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hk
          simp [I64.repr]

private theorem base32 {w rs regs} (hr : RegRel w rs regs) (b : Option Ireg) :
    ∃ p : Word, low p = ((b.map num).map fun r => low (regs r)).getD 0 ∧
      Rel w (match b with | none => .Vint I32.zero | some r => rs (.IR r)) p := by
  cases b with
  | none => exact ⟨0,rfl,rfl⟩
  | some r => exact ⟨_,rfl,hr r⟩

private theorem index32 {w rs regs} (hr : RegRel w rs regs) (idx : Option (Ireg × Int)) :
    idx.all (fun p => decide (0 ≤ p.2)) = true → ∃ q : Word, low q = ((idx.map fun p => (num p.1,p.2.toNat)).map fun x =>
        low (regs x.1) * BitVec.ofNat 32 x.2).getD 0 ∧
      Rel w (match idx with
        | none => .Vint I32.zero
        | some (r, scale) => if scale = 1 then rs (.IR r)
          else Val.mul (rs (.IR r)) (.Vint (I32.repr scale))) q := by
  intro hk
  cases idx with
  | none => exact ⟨0,rfl,rfl⟩
  | some p =>
    obtain ⟨r,k⟩ := p
    have hk : 0 ≤ k := of_decide_eq_true hk
    dsimp only [Option.map, Option.getD]
    split
    next he =>
      subst he
      refine ⟨regs (num r),?_,hr r⟩
      change _ = low (regs (num r)) * 1#32
      rw [BitVec.mul_one]
    next =>
      refine ⟨(low (regs (num r)) * BitVec.ofNat 32 k.toNat).setWidth 64,low_wide _,?_⟩
      refine Rel.mul (y := BitVec.ofInt 64 k) ?_ (hr r) (low_ofInt k)
      rw [low_wide, low_ofInt]
      obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hk
      simp

theorem address_eval32 {w rs regs a x z} (ge : genv) (h : address a = some x)
    (hz : low z = x.eval32 regs) (hr : RegRel w rs regs) : Rel w (eval_addrmode32 ge a rs) z := by
  obtain ⟨b,idx,c⟩ := a
  cases c with
  | inr => contradiction
  | inl d =>
    simp only [address] at h
    split at h <;> try contradiction
    next hk =>
    injection h with h
    subst h
    obtain ⟨p,hp,hp'⟩ := base32 hr b
    obtain ⟨q,hq,hq'⟩ := index32 hr idx hk
    refine Rel.add (x := p) (y := q + BitVec.ofInt 64 d) ?_ hp'
      (Rel.add (low_add _ _) hq' (low_ofInt d))
    rw [hz, low_add, hp, hq, low_ofInt]
    rfl

/-! ## Lowering -/

def lower : Asm.Instruction → Option (List Op)
  | .Plabel _ | .Pcfi_adjust _ | .Pmovls_rr _ => some []
  | .Pmov_rr d s => some [.mov true (num d) (num s)]
  | .Pmovl_ri d n => some [.literal (num d) (n.setWidth 64)]
  | .Pmovq_ri d n => some [.literal (num d) n]
  | .Pmovzb_rr d s => some [.movzb (num d) (num s)]
  | .Pmovsb_rr d s => some [.narrow .b1 true (num d) (num s)]
  | .Pmovzw_rr d s => some [.narrow .b2 false (num d) (num s)]
  | .Pmovsw_rr d s => some [.narrow .b2 true (num d) (num s)]
  | .Pmovzl_rr d s => some [.mov false (num d) (num s)]
  | .Pmovsl_rr d s => some [.movslq (num d) (num s)]
  | .Pleal d a => (address a).map fun x => [.lea32 (num d) x]
  | .Pleaq d a => (address a).map fun x => [.lea64 (num d) x]
  | .Pnegl d => some [.unary false .neg (num d)]
  | .Pnegq d => some [.unary true .neg (num d)]
  | .Pnotl d => some [.unary false .not (num d)]
  | .Pnotq d => some [.unary true .not (num d)]
  | .Pbswap32 d => some [.unary false .swap (num d)]
  | .Pbswap64 d => some [.unary true .swap (num d)]
  | .Paddl_ri d n => some [.alu false .add (num d) (.imm (I32.signed n))]
  | .Paddq_ri d n => some [.alu true .add (num d) (.imm (I64.signed n))]
  | .Psubl_rr d s => some [.alu false .sub (num d) (.reg (num s))]
  | .Psubq_rr d s => some [.alu true .sub (num d) (.reg (num s))]
  | .Psubq_ri d n => some [.alu true .sub (num d) (.imm (I64.signed n))]
  | .Pimull_rr d s => some [.mul false (num d) (num s) none]
  | .Pimulq_rr d s => some [.mul true (num d) (num s) none]
  | .Pimull_ri d n => some [.mul false (num d) (num d) (some (I32.signed n))]
  | .Pimulq_ri d n => some [.mul true (num d) (num d) (some (I64.signed n))]
  | .Pimull_r s => some [.mulPair false true (num s)]
  | .Pimulq_r s => some [.mulPair true true (num s)]
  | .Pmull_r s => some [.mulPair false false (num s)]
  | .Pmulq_r s => some [.mulPair true false (num s)]
  | .Pcltd => some [.extend false]
  | .Pcqto => some [.extend true]
  | .Pdivl s => some [.divPair false false (num s)]
  | .Pdivq s => some [.divPair true false (num s)]
  | .Pidivl s => some [.divPair false true (num s)]
  | .Pidivq s => some [.divPair true true (num s)]
  | .Pandl_rr d s => some [.alu false .and (num d) (.reg (num s))]
  | .Pandq_rr d s => some [.alu true .and (num d) (.reg (num s))]
  | .Pandl_ri d n => some [.alu false .and (num d) (.imm (I32.signed n))]
  | .Pandq_ri d n => some [.alu true .and (num d) (.imm (I64.signed n))]
  | .Porl_rr d s => some [.alu false .or (num d) (.reg (num s))]
  | .Porq_rr d s => some [.alu true .or (num d) (.reg (num s))]
  | .Porl_ri d n => some [.alu false .or (num d) (.imm (I32.signed n))]
  | .Porq_ri d n => some [.alu true .or (num d) (.imm (I64.signed n))]
  | .Pxorl_r d => some [.alu false .xor (num d) (.reg (num d))]
  | .Pxorq_r d => some [.alu true .xor (num d) (.reg (num d))]
  | .Pxorl_rr d s => some [.alu false .xor (num d) (.reg (num s))]
  | .Pxorq_rr d s => some [.alu true .xor (num d) (.reg (num s))]
  | .Pxorl_ri d n => some [.alu false .xor (num d) (.imm (I32.signed n))]
  | .Pxorq_ri d n => some [.alu true .xor (num d) (.imm (I64.signed n))]
  | .Psall_rcl d => some [.shift false .shl (num d) .cl]
  | .Psalq_rcl d => some [.shift true .shl (num d) .cl]
  | .Pshrl_rcl d => some [.shift false .shr (num d) .cl]
  | .Pshrq_rcl d => some [.shift true .shr (num d) .cl]
  | .Psarl_rcl d => some [.shift false .sar (num d) .cl]
  | .Psarq_rcl d => some [.shift true .sar (num d) .cl]
  | .Psall_ri d n => some [.shift false .shl (num d) (.imm n.toNat)]
  | .Psalq_ri d n => some [.shift true .shl (num d) (.imm n.toNat)]
  | .Pshrl_ri d n => some [.shift false .shr (num d) (.imm n.toNat)]
  | .Pshrq_ri d n => some [.shift true .shr (num d) (.imm n.toNat)]
  | .Psarl_ri d n => some [.shift false .sar (num d) (.imm n.toNat)]
  | .Psarq_ri d n => some [.shift true .sar (num d) (.imm n.toNat)]
  | .Prorl_ri d n => some [.shift false .ror (num d) (.imm n.toNat)]
  | .Prorq_ri d n => some [.shift true .ror (num d) (.imm n.toNat)]
  | .Pcmpl_rr a b => some [.alu false .cmp (num a) (.reg (num b))]
  | .Pcmpq_rr a b => some [.alu true .cmp (num a) (.reg (num b))]
  | .Pcmpl_ri a n => some [.alu false .cmp (num a) (.imm (I32.signed n))]
  | .Pcmpq_ri a n => some [.alu true .cmp (num a) (.imm (I64.signed n))]
  | .Ptestl_rr a b => some [.alu false .test (num a) (.reg (num b))]
  | .Ptestq_rr a b => some [.alu true .test (num a) (.reg (num b))]
  | .Ptestl_ri a n => some [.alu false .test (num a) (.imm (I32.signed n))]
  | .Pcmov c d s => some [.cmov (cc c) (num d) (num s)]
  | .Psetcc c d => some [.setcc (cc c) (num d),.movzb (num d) (num d)]
  | .Pshld_ri d s n => some [.shld (num d) (num s) n.toNat]
  | .Pmovsd_ff d s => some [.vector (.copy (fnum d) (fnum s))]
  | .Pcvtsd2ss_ff d s => some [.vector (.toSingle (fnum d) (fnum s))]
  | .Pcvtss2sd_ff d s => some [.vector (.toDouble (fnum d) (fnum s))]
  | .Pcvttsd2si_rf d s => some [.vector (.toInt true false (num d) (fnum s))]
  | .Pcvttsd2sl_rf d s => some [.vector (.toInt true true (num d) (fnum s))]
  | .Pcvttss2si_rf d s => some [.vector (.toInt false false (num d) (fnum s))]
  | .Pcvttss2sl_rf d s => some [.vector (.toInt false true (num d) (fnum s))]
  | .Pcvtsi2sd_fr d s => some [.vector (.ofInt true false (fnum d) (num s))]
  | .Pcvtsl2sd_fr d s => some [.vector (.ofInt true true (fnum d) (num s))]
  | .Pcvtsi2ss_fr d s => some [.vector (.ofInt false false (fnum d) (num s))]
  | .Pcvtsl2ss_fr d s => some [.vector (.ofInt false true (fnum d) (num s))]
  | .Paddd_ff d s => some [.vector (.arith true .add (fnum d) (fnum s))]
  | .Psubd_ff d s => some [.vector (.arith true .sub (fnum d) (fnum s))]
  | .Pmuld_ff d s => some [.vector (.arith true .mul (fnum d) (fnum s))]
  | .Pdivd_ff d s => some [.vector (.arith true .div (fnum d) (fnum s))]
  | .Padds_ff d s => some [.vector (.arith false .add (fnum d) (fnum s))]
  | .Psubs_ff d s => some [.vector (.arith false .sub (fnum d) (fnum s))]
  | .Pmuls_ff d s => some [.vector (.arith false .mul (fnum d) (fnum s))]
  | .Pdivs_ff d s => some [.vector (.arith false .div (fnum d) (fnum s))]
  | .Psqrtsd d s => some [.vector (.sqrt (fnum d) (fnum s))]
  | .Pcomisd_ff a b => some [.vector (.compare true (fnum a) (fnum b))]
  | .Pcomiss_ff a b => some [.vector (.compare false (fnum a) (fnum b))]
  | .Pxorpd_f d | .Pxorps_f d => some [.vector (.xor (fnum d) (fnum d))]
  | _ => none

/-- Operands which must not hold a return address. Asm subtracts and compares
    addresses by block, which has no counterpart for code. -/
def scalars : Asm.Instruction → List Ireg
  | .Psubq_rr _ s => [s]
  | .Pcmpq_rr a b => [a,b]
  | .Pcmpq_ri a _ => [a]
  | _ => []

/-- All operands of these instructions. -/
def sources : Asm.Instruction → List Ireg
  | .Psubq_rr d s => [d,s]
  | .Pcmpq_rr a b => [a,b]
  | .Pcmpq_ri a _ => [a]
  | _ => []

/-- What is known of the operands: they are numbers or addresses in data or
    in the backed stack, or all of them are clean. -/
def Operands (w : World) (i : Asm.Instruction) (rs : regset) (regs : Reg → Word) : Prop :=
  (∀ r ∈ scalars i, Spot w (rs (.IR r))) ∨ ∀ r ∈ sources i, Clean w (rs (.IR r)) (regs (num r))

/-- Comparisons whose flags may depend on the layout of memory. -/
def ordered : Asm.Instruction → Bool
  | .Pcmpq_rr .. | .Pcmpq_ri .. | .Ptestq_rr .. => true
  | _ => false

/-- The operations run in turn from any state with the given registers and
    flags, wherever they are placed and whichever undefined flags arise. -/
def Runs (P : State → Prop) : List Op → State → Prop
  | [], s => P s
  | op :: ops, s => ∀ next choice, ∃ t, op.exec next choice s = some t ∧
      t.rip = next ∧ t.mem = s.mem ∧ Runs P ops t

/-- They end with registers and flags as in Asm. -/
abbrev Realises (w : World) (rs : regset) : List Op → State → Prop :=
  Runs fun s => RegRel w rs s.regs ∧ FlagRel rs s.flags ∧ FloatRel w rs s.xmm

theorem Runs.and {P Q : State → Prop} {ops s} (h : Runs P ops s) (h' : Runs Q ops s) :
    Runs (fun t => P t ∧ Q t) ops s := by
  induction ops generalizing s with
  | nil => exact ⟨h,h'⟩
  | cons op ops ih =>
    intro next choice
    obtain ⟨t,ht,h1,h2,h3⟩ := h next choice
    obtain ⟨t',ht',_,_,h3'⟩ := h' next choice
    cases Option.some.inj (ht.symm.trans ht')
    exact ⟨t,ht,h1,h2,ih h3 h3'⟩

theorem Runs.mono {P Q : State → Prop} {ops s} (h : Runs P ops s) (hpq : ∀ t, P t → Q t) : Runs Q ops s := by
  induction ops generalizing s with
  | nil => exact hpq _ h
  | cons op ops ih =>
    intro next choice
    obtain ⟨t,ht,h1,h2,h3⟩ := h next choice
    exact ⟨t,ht,h1,h2,ih h3⟩

theorem Runs.short {P : State → Prop} {ops s} {S : List Reg} (h : Runs P ops s) (hs : Short S s.regs) :
    Runs (fun t => P t ∧ Short (ops.foldl Op.short S) t.regs) ops s := by
  induction ops generalizing s S with
  | nil => exact ⟨h,hs⟩
  | cons op ops ih =>
    intro next choice
    obtain ⟨t,ht,h1,h2,h3⟩ := h next choice
    exact ⟨t,ht,h1,h2,ih h3 (Op.exec_short ht hs)⟩

/-- Registers whose Asm value may change. `Pmovls_rr` has no machine
    instruction and narrows the view of its register. -/
def touched (i : Asm.Instruction) (ops : List Op) : List Reg :=
  (match i with | .Pmovls_rr d => [num d] | _ => []) ++ ops.flatMap Op.writes

structure Lowered (w : World) (i : Asm.Instruction) (rs rs' : regset) (m m' : LCC.Mem) (ops : List Op)
    (s : State) : Prop where
  mem : m' = m
  pc : rs' .PC = Val.offset_ptr (rs .PC) POfs.one
  same : ∀ r, num r ∉ touched i ops → rs' (.IR r) = rs (.IR r)
  run : Realises w rs' ops s

section Shapes
variable {w : World} {i : Asm.Instruction} {rs : regset} {m : LCC.Mem} {s : State}

theorem clear_flags {v : regset} {flags : Flags} : FlagRel (nextinstr_nf v) flags := by
  intro c n h
  cases c <;> cases h

theorem regs_nf {v : regset} {regs} (h : RegRel w v regs) : RegRel w (nextinstr_nf v) regs := h
theorem floats_nf {v : regset} {xmm} (h : FloatRel w v xmm) : FloatRel w (nextinstr_nf v) xmm := h
private theorem regs_next {v : regset} {regs} (h : RegRel w v regs) : RegRel w (nextinstr v) regs := h

/-- Instructions that leave the Asm flags undefined. -/
private theorem one_nf {op : Op} {d : Ireg} {v : Val} (hr : RegRel w rs s.regs) (hv : FloatRel w rs s.xmm)
    (hw : op.writes = [num d])
    (ho : ∀ next choice, ∃ x f, op.exec next choice s = some ⟨next,set s.regs (num d) x,f,s.mem,s.xmm⟩ ∧
      Rel w v x) :
    Lowered w i rs (nextinstr_nf (Pregmap.set (.IR d) v rs)) m m [op] s where
  mem := rfl
  pc := rfl
  same r h := by
    have : r ≠ d := fun e => h (by simp [touched, hw, e])
    change Pregmap.set (.IR d) v rs (.IR r) = _
    simp [Pregmap.set, this]
  run next choice := by
    obtain ⟨x,f,he,hx⟩ := ho next choice
    exact ⟨_,he,rfl,rfl,regs_nf (hr.set hx),clear_flags,fun r => hv r⟩

/-- Instructions that keep the flags. -/
private theorem one_keep {op : Op} {d : Ireg} {v : Val} (hr : RegRel w rs s.regs) (hv : FloatRel w rs s.xmm)
    (hf : FlagRel rs s.flags) (hw : op.writes = [num d])
    (ho : ∀ next choice, ∃ x, op.exec next choice s =
      some ⟨next,set s.regs (num d) x,s.flags,s.mem,s.xmm⟩ ∧ Rel w v x) :
    Lowered w i rs (nextinstr (Pregmap.set (.IR d) v rs)) m m [op] s where
  mem := rfl
  pc := rfl
  same r h := by
    have : r ≠ d := fun e => h (by simp [touched, hw, e])
    change Pregmap.set (.IR d) v rs (.IR r) = _
    simp [Pregmap.set, this]
  run next choice := by
    obtain ⟨x,he,hx⟩ := ho next choice
    exact ⟨_,he,rfl,rfl,regs_next (hr.set hx),fun c n h => hf c n h,fun r => hv r⟩

/-- The two implicit destinations of a widening multiplication or a division. -/
private theorem pair_nf {op : Op} {v u : Val} (hr : RegRel w rs s.regs) (hv : FloatRel w rs s.xmm) (hw : op.writes = [0,2])
    (ho : ∀ next choice, ∃ x y f, op.exec next choice s =
      some ⟨next,set (set s.regs 0 x) 2 y,f,s.mem,s.xmm⟩ ∧ Rel w v x ∧ Rel w u y) :
    Lowered w i rs (nextinstr_nf (Pregmap.set (.IR .RDX) u (Pregmap.set (.IR .RAX) v rs))) m m [op] s where
  mem := rfl
  pc := rfl
  same r h := by
    have h0 : r ≠ .RAX := fun e =>
      h (List.mem_append_right _ (by rw [e]; simp [hw]; decide))
    have h2 : r ≠ .RDX := fun e =>
      h (List.mem_append_right _ (by rw [e]; simp [hw]; decide))
    change Pregmap.set (.IR .RDX) u (Pregmap.set (.IR .RAX) v rs) (.IR r) = _
    simp [Pregmap.set, h0, h2]
  run next choice := by
    obtain ⟨x,y,f,he,hx,hy⟩ := ho next choice
    exact ⟨_,he,rfl,rfl,regs_nf ((hr.set (d := .RAX) hx).set (d := .RDX) hy),clear_flags,fun r => hv r⟩

private theorem compare_shape {op : Op} {v : regset} (hr : RegRel w rs s.regs) (hv : FloatRel w rs s.xmm)
    (hi : ∀ r, v (.IR r) = rs (.IR r)) (hp : v .PC = rs .PC) (hq : ∀ r, v (.FR r) = rs (.FR r))
    (h : ∀ next choice, ∃ f, op.exec next choice s = some ⟨next,s.regs,f,s.mem,s.xmm⟩ ∧ FlagRel v f) :
    Lowered w i rs (nextinstr v) m m [op] s where
  mem := rfl
  pc := by change Val.offset_ptr (v .PC) _ = _; rw [hp]
  same r _ := hi r
  run next choice := by
    obtain ⟨f,he,hf⟩ := h next choice
    refine ⟨_,he,rfl,rfl,?_,fun c n h => hf c n h,?_⟩
    · intro r
      change Rel w (v (.IR r)) _
      rw [hi]
      exact hr r
    · intro r
      change Rel w (v (.FR r)) _
      rw [hq]
      exact hv r

/-- Instructions with a vector register as destination. -/
private theorem float_keep {op : Op} {d : Freg} {v : Val} (hr : RegRel w rs s.regs) (hv : FloatRel w rs s.xmm)
    (hf : FlagRel rs s.flags)
    (ho : ∀ next choice, ∃ x, op.exec next choice s =
      some ⟨next,s.regs,s.flags,s.mem,set s.xmm (fnum d) x⟩ ∧ Rel w v x) :
    Lowered w i rs (nextinstr (Pregmap.set (.FR d) v rs)) m m [op] s where
  mem := rfl
  pc := rfl
  same _ _ := rfl
  run next choice := by
    obtain ⟨x,he,hx⟩ := ho next choice
    exact ⟨_,he,rfl,rfl,fun r => hr r,fun c n h => hf c n h,hv.set hx⟩

private theorem float_nf {op : Op} {d : Freg} {v : Val} (hr : RegRel w rs s.regs) (hv : FloatRel w rs s.xmm)
    (ho : ∀ next choice, ∃ x, op.exec next choice s =
      some ⟨next,s.regs,s.flags,s.mem,set s.xmm (fnum d) x⟩ ∧ Rel w v x) :
    Lowered w i rs (nextinstr_nf (Pregmap.set (.FR d) v rs)) m m [op] s where
  mem := rfl
  pc := rfl
  same _ _ := rfl
  run next choice := by
    obtain ⟨x,he,hx⟩ := ho next choice
    exact ⟨_,he,rfl,rfl,fun r => hr r,clear_flags,floats_nf (hv.set hx)⟩

end Shapes

private theorem sub_zero_flags {n : Nat} (x : BitVec n) (choice : Flags) :
    settle (logicFlags x) choice = settle (subFlags x 0) choice := by
  funext c
  cases c <;> simp [settle, logicFlags, subFlags, resultFlags]

private theorem low_byte (x : Word) :
    low ((x.setWidth 8).setWidth 64) = ((low x).setWidth 8).setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [low, BitVec.toNat_setWidth]
  omega

private theorem signed_mul {n : Nat} (u v : BitVec n) : BitVec.ofInt n (u.toInt * v.toInt) = u * v := by
  simp [BitVec.ofInt_mul]

private theorem unsigned_mul {n : Nat} (u v : BitVec n) : BitVec.ofNat n (u.toNat * v.toNat) = u * v := by
  simp [BitVec.ofNat_mul]

private theorem set_same (regs : Reg → Word) (r : Reg) : set regs r (regs r) = regs := by
  funext t
  by_cases h : t = r
  · subst t; exact if_pos rfl
  · exact if_neg h

private theorem byte_bool (x : Word) (b : Bool) :
    (((x >>> 8) <<< 8 ||| (if b then 1 else 0)).setWidth 8).setWidth 64 = (if b then 1 else 0 : Word) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  cases b <;> simp <;> omega

private theorem test32 {w : World} {v : Val} {x : Int32} {rs m choice}
    (h : Rel w v (x.setWidth 64)) :
    FlagRel (compare_ints v Vzero rs m) (settle (logicFlags x) choice) := by
  have := compare_ints_rel (rs := rs) (m := m) (choice := choice) h
    (show Rel w Vzero 0 from rfl)
  rwa [low_wide, show low 0 = 0 from rfl, ← sub_zero_flags] at this

private theorem test64 {w : World} {a b : Val} {x y : Word} {rs m mm choice} (hw : w.Fits) (data : Data w m mm)
    (ha : Rel w a x) (hb : Rel w b y) :
    FlagRel (compare_longs (Val.andl a b) (.Vlong I64.zero) rs m) (settle (logicFlags (x &&& y)) choice) := by
  have hs : Scalar (Val.andl a b) := by
    cases a <;> cases b <;> first | exact .undef | exact .long
  rw [sub_zero_flags]
  exact compare_longs_rel hw data hs.spot trivial (by cases a <;> cases b <;> trivial) (.andl rfl ha hb) rfl

theorem divl_inv {ge f r rs m rs' m'}
    (hx : exec_instr ge f (.Pdivl r) rs m = .Next rs' m') :
    ∃ h l d q u, rs (.IR .RDX) = .Vint h ∧ rs (.IR .RAX) = .Vint l ∧ rs (.IR r) = .Vint d ∧
      I32.divmodu2 h l d = some (q,u) ∧ m' = m ∧ rs' = nextinstr_nf
        (Pregmap.set (.IR .RDX) (.Vint u) (Pregmap.set (.IR .RAX) (.Vint q) rs)) := by
  unfold exec_instr at hx
  dsimp only at hx
  split at hx
  case h_2 => cases hx
  rename_i h l d h2 h0 hd
  split at hx
  case h_2 => cases hx
  rename_i q u hq
  cases hx
  exact ⟨h,l,d,q,u,h2,h0,hd,hq,rfl,rfl⟩

theorem divq_inv {ge f r rs m rs' m'}
    (hx : exec_instr ge f (.Pdivq r) rs m = .Next rs' m') :
    ∃ h l d q u, rs (.IR .RDX) = .Vlong h ∧ rs (.IR .RAX) = .Vlong l ∧ rs (.IR r) = .Vlong d ∧
      I64.divmodu2 h l d = some (q,u) ∧ m' = m ∧ rs' = nextinstr_nf
        (Pregmap.set (.IR .RDX) (.Vlong u) (Pregmap.set (.IR .RAX) (.Vlong q) rs)) := by
  unfold exec_instr at hx
  dsimp only at hx
  split at hx
  case h_2 => cases hx
  rename_i h l d h2 h0 hd
  split at hx
  case h_2 => cases hx
  rename_i q u hq
  cases hx
  exact ⟨h,l,d,q,u,h2,h0,hd,hq,rfl,rfl⟩

theorem idivl_inv {ge f r rs m rs' m'}
    (hx : exec_instr ge f (.Pidivl r) rs m = .Next rs' m') :
    ∃ h l d q u, rs (.IR .RDX) = .Vint h ∧ rs (.IR .RAX) = .Vint l ∧ rs (.IR r) = .Vint d ∧
      I32.divmods2 h l d = some (q,u) ∧ m' = m ∧ rs' = nextinstr_nf
        (Pregmap.set (.IR .RDX) (.Vint u) (Pregmap.set (.IR .RAX) (.Vint q) rs)) := by
  unfold exec_instr at hx
  dsimp only at hx
  split at hx
  case h_2 => cases hx
  rename_i h l d h2 h0 hd
  split at hx
  case h_2 => cases hx
  rename_i q u hq
  cases hx
  exact ⟨h,l,d,q,u,h2,h0,hd,hq,rfl,rfl⟩

theorem idivq_inv {ge f r rs m rs' m'}
    (hx : exec_instr ge f (.Pidivq r) rs m = .Next rs' m') :
    ∃ h l d q u, rs (.IR .RDX) = .Vlong h ∧ rs (.IR .RAX) = .Vlong l ∧ rs (.IR r) = .Vlong d ∧
      I64.divmods2 h l d = some (q,u) ∧ m' = m ∧ rs' = nextinstr_nf
        (Pregmap.set (.IR .RDX) (.Vlong u) (Pregmap.set (.IR .RAX) (.Vlong q) rs)) := by
  unfold exec_instr at hx
  dsimp only at hx
  split at hx
  case h_2 => cases hx
  rename_i h l d h2 h0 hd
  split at hx
  case h_2 => cases hx
  rename_i q u hq
  cases hx
  exact ⟨h,l,d,q,u,h2,h0,hd,hq,rfl,rfl⟩

set_option maxHeartbeats 1000000 in
/-- Registers and flags after an accepted instruction agree with Asm. -/
theorem lower_sound {w : World} {ge f i ops rs rs' m m'} {s : State} (hl : lower i = some ops)
    (hx : AsmexpandProof.exec ge f i rs m = .Next rs' m') (layout : ordered i = true → w.Fits ∧ ∃ mm, Data w m mm)
    (hs : Operands w i rs s.regs)
    (hj : ∀ a b, i = .Pcmpq_rr a b → Unjoined w (rs (.IR a)) (rs (.IR b)))
    (hr : RegRel w rs s.regs) (hf : FlagRel rs s.flags) (hv : FloatRel w rs s.xmm) :
    Lowered w i rs rs' m m' ops s := by
  have cl : Counts (rs (.IR .RCX)) ((s.regs 1).toNat % 256) := Counts.cl (hr .RCX)
  cases i
  case Plabel | Pcfi_adjust =>
    cases hl; cases hx
    exact ⟨rfl,rfl,fun _ _ => rfl,hr,fun c n h => hf c n h,fun r => hv r⟩
  case Pmovls_rr d =>
    cases hl; cases hx
    refine ⟨rfl,rfl,?_,?_,fun c n h => hf c n h,fun r => hv r⟩
    · intro r h
      have : r ≠ d := fun e => h (by simp [touched, e])
      change Pregmap.set (.IR d) _ rs (.IR r) = _
      simp [Pregmap.set, this]
    · intro r
      change Rel w (Pregmap.set (.IR d) _ rs (.IR r)) _
      by_cases h : r = d
      · subst r
        simpa [Pregmap.set] using Rel.loword (hr d)
      · simpa [Pregmap.set, h] using hr r
  case Pmov_rr d r =>
    cases hl; cases hx
    exact one_keep hr hv hf rfl fun _ _ => ⟨_,rfl,hr _⟩
  case Pmovl_ri d n =>
    cases hl; cases hx
    exact one_nf hr hv rfl fun _ _ => ⟨_,_,rfl,.int32⟩
  case Pmovq_ri d n =>
    cases hl; cases hx
    exact one_nf hr hv rfl fun _ _ => ⟨_,_,rfl,rfl⟩
  case Pmovzb_rr d r =>
    cases hl; cases hx
    exact one_keep hr hv hf rfl fun _ _ => ⟨_,rfl,.zero_ext (low_byte _) (hr _)⟩
  case Pmovsb_rr d r =>
    cases hl; cases hx
    exact one_keep hr hv hf rfl fun _ _ => ⟨_,rfl,.sign_ext ((low_wide _).trans
      (congrArg (BitVec.signExtend 32) (low_part (n := 8) (by decide) _).symm)) (hr _)⟩
  case Pmovzw_rr d r =>
    cases hl; cases hx
    exact one_keep hr hv hf rfl fun _ _ => ⟨_,rfl,.zero_ext ((low_wide _).trans
      (congrArg (BitVec.setWidth 32) (low_part (n := 16) (by decide) _).symm)) (hr _)⟩
  case Pmovsw_rr d r =>
    cases hl; cases hx
    exact one_keep hr hv hf rfl fun _ _ => ⟨_,rfl,.sign_ext ((low_wide _).trans
      (congrArg (BitVec.signExtend 32) (low_part (n := 16) (by decide) _).symm)) (hr _)⟩
  case Pmovzl_rr d r =>
    cases hl; cases hx
    exact one_keep hr hv hf rfl fun _ _ => ⟨_,rfl,.longofintu rfl (hr _)⟩
  case Pmovsl_rr d r =>
    cases hl; cases hx
    exact one_keep hr hv hf rfl fun _ _ => ⟨_,rfl,.longofint rfl (hr _)⟩
  case Paddl_ri d n =>
    cases hl; cases hx
    exact one_nf hr hv rfl fun _ _ => ⟨_,_,rfl,.add (low_wide _) (hr _) (.imm32 n)⟩
  case Paddq_ri d n =>
    cases hl; cases hx
    exact one_nf hr hv rfl fun _ _ => ⟨_,_,rfl,.addl rfl (hr _) (.imm64 n)⟩
  case Pandl_ri d n =>
    cases hl; cases hx
    exact one_nf hr hv rfl fun _ _ => ⟨_,_,rfl,.and (low_wide _) (hr _) (.imm32 n)⟩
  case Pandl_rr d r =>
    cases hl; cases hx
    exact one_nf hr hv rfl fun _ _ => ⟨_,_,rfl,.and (low_wide _) (hr _) (hr _)⟩
  case Pandq_ri d n =>
    cases hl; cases hx
    exact one_nf hr hv rfl fun _ _ => ⟨_,_,rfl,.andl rfl (hr _) (.imm64 n)⟩
  case Pandq_rr d r =>
    cases hl; cases hx
    exact one_nf hr hv rfl fun _ _ => ⟨_,_,rfl,.andl rfl (hr _) (hr _)⟩
  case Porl_ri d n =>
    cases hl; cases hx
    exact one_nf hr hv rfl fun _ _ => ⟨_,_,rfl,.or (low_wide _) (hr _) (.imm32 n)⟩
  case Porl_rr d r =>
    cases hl; cases hx
    exact one_nf hr hv rfl fun _ _ => ⟨_,_,rfl,.or (low_wide _) (hr _) (hr _)⟩
  case Porq_ri d n =>
    cases hl; cases hx
    exact one_nf hr hv rfl fun _ _ => ⟨_,_,rfl,.orl rfl (hr _) (.imm64 n)⟩
  case Porq_rr d r =>
    cases hl; cases hx
    exact one_nf hr hv rfl fun _ _ => ⟨_,_,rfl,.orl rfl (hr _) (hr _)⟩
  case Pxorl_ri d n =>
    cases hl; cases hx
    exact one_nf hr hv rfl fun _ _ => ⟨_,_,rfl,.xor (low_wide _) (hr _) (.imm32 n)⟩
  case Pxorl_rr d r =>
    cases hl; cases hx
    exact one_nf hr hv rfl fun _ _ => ⟨_,_,rfl,.xor (low_wide _) (hr _) (hr _)⟩
  case Pxorq_ri d n =>
    cases hl; cases hx
    exact one_nf hr hv rfl fun _ _ => ⟨_,_,rfl,.xorl rfl (hr _) (.imm64 n)⟩
  case Pxorq_rr d r =>
    cases hl; cases hx
    exact one_nf hr hv rfl fun _ _ => ⟨_,_,rfl,.xorl rfl (hr _) (hr _)⟩
  case Psubl_rr d r =>
    cases hl; cases hx
    exact one_nf hr hv rfl fun _ _ => ⟨_,_,rfl,.sub (low_wide _) (hr _) (hr _)⟩
  case Psubq_rr d r =>
    cases hl; cases hx
    exact one_nf hr hv rfl fun _ _ => ⟨_,_,rfl,hs.elim (fun hs => .subl rfl (hs r (by simp [scalars])) (hr _) (hr _))
      fun hs => .subl_clean rfl (hs d (by simp [sources])) (hs r (by simp [sources]))⟩
  case Psubq_ri d n =>
    cases hl; cases hx
    exact one_nf hr hv rfl fun _ _ => ⟨_,_,rfl,.subl rfl trivial (hr _) (.imm64 n)⟩
  case Pimull_rr d r =>
    cases hl; cases hx
    exact one_nf hr hv rfl fun _ _ => ⟨_,_,rfl,.mul ((low_wide _).trans ((signed_mul _ _).trans (BitVec.mul_comm _ _))) (hr _) (hr _)⟩
  case Pimulq_rr d r =>
    cases hl; cases hx
    exact one_nf hr hv rfl fun _ _ => ⟨_,_,rfl,.mull ((signed_mul _ _).trans (BitVec.mul_comm _ _)) (hr _) (hr _)⟩
  case Pimull_ri d n =>
    cases hl; cases hx
    exact one_nf hr hv rfl fun _ _ => ⟨_,_,rfl,.mul (by rw [low_wide, low_ofInt]; exact signed_mul _ _) (hr _) (.imm32 n)⟩
  case Pimulq_ri d n =>
    cases hl; cases hx
    exact one_nf hr hv rfl fun _ _ => ⟨_,_,rfl,.mull (signed_mul _ _) (hr _) (.imm64 n)⟩
  case Pnegl d =>
    cases hl; cases hx
    exact one_nf hr hv rfl fun _ _ => ⟨_,_,rfl,.neg (low_wide _) (hr _)⟩
  case Pnegq d =>
    cases hl; cases hx
    exact one_nf hr hv rfl fun _ _ => ⟨_,_,rfl,.negl rfl (hr _)⟩
  case Pnotl d =>
    cases hl; cases hx
    exact one_nf hr hv rfl fun _ _ => ⟨_,_,rfl,.not (low_wide _) (hr _)⟩
  case Pnotq d =>
    cases hl; cases hx
    exact one_nf hr hv rfl fun _ _ => ⟨_,_,rfl,.notl rfl (hr _)⟩
  case Pbswap32 d =>
    cases hl; cases hx
    exact one_keep hr hv hf rfl fun _ _ => ⟨_,rfl,.swap32 (low_wide _) (hr _)⟩
  case Pbswap64 d =>
    cases hl; cases hx
    exact one_keep hr hv hf rfl fun _ _ => ⟨_,rfl,.swap64 rfl (hr _)⟩
  case Pxorl_r d =>
    cases hl; cases hx
    exact one_nf hr hv rfl fun _ _ => ⟨_,_,rfl,(low_wide _).trans BitVec.xor_self⟩
  case Pxorq_r d =>
    cases hl; cases hx
    exact one_nf hr hv rfl fun _ _ => ⟨_,_,rfl,BitVec.xor_self⟩
  case Pimull_r r =>
    cases hl; cases hx
    exact pair_nf hr hv rfl fun _ _ => ⟨_,_,_,rfl,.mul ((low_wide _).trans (signed_mul _ _)) (hr _) (hr _),.mulhs (low_wide _) (hr _) (hr _)⟩
  case Pmull_r r =>
    cases hl; cases hx
    exact pair_nf hr hv rfl fun _ _ => ⟨_,_,_,rfl,.mul ((low_wide _).trans (unsigned_mul _ _)) (hr _) (hr _),.mulhu (low_wide _) (hr _) (hr _)⟩
  case Pimulq_r r =>
    cases hl; cases hx
    exact pair_nf hr hv rfl fun _ _ => ⟨_,_,_,rfl,.mull (signed_mul _ _) (hr _) (hr _),.mullhs rfl (hr _) (hr _)⟩
  case Pmulq_r r =>
    cases hl; cases hx
    exact pair_nf hr hv rfl fun _ _ => ⟨_,_,_,rfl,.mull (unsigned_mul _ _) (hr _) (hr _),.mullhu rfl (hr _) (hr _)⟩
  case Pcltd =>
    cases hl; cases hx
    exact one_nf hr hv rfl fun _ _ => ⟨_,_,rfl,.shr (n := 31) (low_wide _) (hr _) (.imm (I32.repr 31))⟩
  case Pcqto =>
    cases hl; cases hx
    exact one_nf hr hv rfl fun _ _ => ⟨_,_,rfl,.shrl (n := 63) rfl (hr _) (.imm (I32.repr 63))⟩
  case Psall_rcl d =>
    cases hl; cases hx
    exact one_nf hr hv rfl fun _ _ => ⟨_,_,rfl,.shl (low_wide _) (hr _) cl⟩
  case Psalq_rcl d =>
    cases hl; cases hx
    exact one_nf hr hv rfl fun _ _ => ⟨_,_,rfl,.shll rfl (hr _) cl⟩
  case Psall_ri d n =>
    cases hl; cases hx
    exact one_nf hr hv rfl fun _ _ => ⟨_,_,rfl,.shl (low_wide _) (hr _) (.imm n)⟩
  case Psalq_ri d n =>
    cases hl; cases hx
    exact one_nf hr hv rfl fun _ _ => ⟨_,_,rfl,.shll rfl (hr _) (.imm n)⟩
  case Pshrl_rcl d =>
    cases hl; cases hx
    exact one_nf hr hv rfl fun _ _ => ⟨_,_,rfl,.shru (low_wide _) (hr _) cl⟩
  case Pshrq_rcl d =>
    cases hl; cases hx
    exact one_nf hr hv rfl fun _ _ => ⟨_,_,rfl,.shrlu rfl (hr _) cl⟩
  case Pshrl_ri d n =>
    cases hl; cases hx
    exact one_nf hr hv rfl fun _ _ => ⟨_,_,rfl,.shru (low_wide _) (hr _) (.imm n)⟩
  case Pshrq_ri d n =>
    cases hl; cases hx
    exact one_nf hr hv rfl fun _ _ => ⟨_,_,rfl,.shrlu rfl (hr _) (.imm n)⟩
  case Psarl_rcl d =>
    cases hl; cases hx
    exact one_nf hr hv rfl fun _ _ => ⟨_,_,rfl,.shr (low_wide _) (hr _) cl⟩
  case Psarq_rcl d =>
    cases hl; cases hx
    exact one_nf hr hv rfl fun _ _ => ⟨_,_,rfl,.shrl rfl (hr _) cl⟩
  case Psarl_ri d n =>
    cases hl; cases hx
    exact one_nf hr hv rfl fun _ _ => ⟨_,_,rfl,.shr (low_wide _) (hr _) (.imm n)⟩
  case Psarq_ri d n =>
    cases hl; cases hx
    exact one_nf hr hv rfl fun _ _ => ⟨_,_,rfl,.shrl rfl (hr _) (.imm n)⟩
  case Prorl_ri d n =>
    cases hl; cases hx
    exact one_nf hr hv rfl fun _ _ => ⟨_,_,rfl,.ror (low_wide _) (hr _)⟩
  case Prorq_ri d n =>
    cases hl; cases hx
    exact one_nf hr hv rfl fun _ _ => ⟨_,_,rfl,.rorl rfl (hr _)⟩
  case Pcmpl_rr a b =>
    cases hl; cases hx
    exact compare_shape hr hv (fun _ => rfl) rfl (fun _ => rfl) fun _ _ => ⟨_,rfl,compare_ints_rel (hr _) (hr _)⟩
  case Pcmpl_ri a n =>
    cases hl; cases hx
    exact compare_shape hr hv (fun _ => rfl) rfl (fun _ => rfl) fun _ _ => ⟨_,rfl,compare_ints_rel (hr _) (.imm32 n)⟩
  case Pcmpq_rr a b =>
    cases hl; cases hx
    obtain ⟨hw,_,data⟩ := layout rfl
    exact compare_shape hr hv (fun _ => rfl) rfl (fun _ => rfl) fun _ _ => ⟨_,rfl,hs.elim
      (fun hs => compare_longs_rel hw data (hs a (by simp [scalars])) (hs b (by simp [scalars])) (hj a b rfl) (hr _) (hr _))
      fun hs => compare_clean_rel hw data (hs a (by simp [sources])) (hs b (by simp [sources])) (hj a b rfl)⟩
  case Pcmpq_ri a n =>
    cases hl; cases hx
    obtain ⟨hw,_,data⟩ := layout rfl
    exact compare_shape hr hv (fun _ => rfl) rfl (fun _ => rfl) fun _ _ => ⟨_,rfl,hs.elim
      (fun hs => compare_longs_rel hw data (hs a (by simp [scalars])) trivial
        (by cases rs (.IR a) <;> trivial) (hr _) (.imm64 n))
      fun hs => compare_clean_rel hw data (hs a (by simp [sources])) ⟨trivial,.imm64 n⟩
        (by cases rs (.IR a) <;> trivial)⟩
  case Ptestl_rr a b =>
    cases hl; cases hx
    exact compare_shape hr hv (fun _ => rfl) rfl (fun _ => rfl) fun _ _ =>
      ⟨_,rfl,test32 (.and (low_wide _) (hr _) (hr _))⟩
  case Ptestl_ri a n =>
    cases hl; cases hx
    exact compare_shape hr hv (fun _ => rfl) rfl (fun _ => rfl) fun _ _ =>
      ⟨_,rfl,test32 (.and (low_wide _) (hr _) (.imm32 n))⟩
  case Ptestq_rr a b =>
    cases hl; cases hx
    obtain ⟨hw,_,data⟩ := layout rfl
    exact compare_shape hr hv (fun _ => rfl) rfl (fun _ => rfl) fun _ _ => ⟨_,rfl,test64 hw data (hr _) (hr _)⟩
  case Pleal d a =>
    obtain ⟨x,ha,rfl⟩ := Option.map_eq_some_iff.mp hl
    cases hx
    exact one_keep hr hv hf rfl fun _ _ => ⟨_,rfl,address_eval32 ge ha (low_wide _) hr⟩
  case Pleaq d a =>
    obtain ⟨x,ha,rfl⟩ := Option.map_eq_some_iff.mp hl
    cases hx
    exact one_keep hr hv hf rfl fun _ _ => ⟨_,rfl,address_eval ge ha hr⟩
  case Pdivl r =>
    cases hl
    obtain ⟨nh,nl,d,q,u,h2,h0,hd,hq,rfl,rfl⟩ := divl_inv (ge := ge) (f := f) hx
    have e2 : low (s.regs 2) = nh := by have := hr .RDX; rw [h2] at this; exact this
    have e0 : low (s.regs 0) = nl := by have := hr .RAX; rw [h0] at this; exact this
    have ed : low (s.regs (num r)) = d := by have := hr r; rw [hd] at this; exact this
    refine pair_nf hr hv rfl fun _ choice => ⟨q.setWidth 64,u.setWidth 64,choice,?_,.int32,.int32⟩
    rw [divide_unsigned32, ← e2, ← e0, ← ed] at hq
    simp only [Op.exec, if_false, Bool.false_eq_true]
    rw [hq]
    rfl
  case Pdivq r =>
    cases hl
    obtain ⟨nh,nl,d,q,u,h2,h0,hd,hq,rfl,rfl⟩ := divq_inv (ge := ge) (f := f) hx
    have e2 : s.regs 2 = nh := by have := hr .RDX; rw [h2] at this; exact this
    have e0 : s.regs 0 = nl := by have := hr .RAX; rw [h0] at this; exact this
    have ed : s.regs (num r) = d := by have := hr r; rw [hd] at this; exact this
    refine pair_nf hr hv rfl fun _ choice => ⟨q,u,choice,?_,rfl,rfl⟩
    rw [divide_unsigned64, ← e2, ← e0, ← ed] at hq
    simp only [Op.exec, if_true]
    rw [hq]
    rfl
  case Pidivl r =>
    cases hl
    obtain ⟨nh,nl,d,q,u,h2,h0,hd,hq,rfl,rfl⟩ := idivl_inv (ge := ge) (f := f) hx
    have e2 : low (s.regs 2) = nh := by have := hr .RDX; rw [h2] at this; exact this
    have e0 : low (s.regs 0) = nl := by have := hr .RAX; rw [h0] at this; exact this
    have ed : low (s.regs (num r)) = d := by have := hr r; rw [hd] at this; exact this
    refine pair_nf hr hv rfl fun _ choice => ⟨q.setWidth 64,u.setWidth 64,choice,?_,.int32,.int32⟩
    rw [divide_signed32, ← e2, ← e0, ← ed] at hq
    simp only [Op.exec, if_false, Bool.false_eq_true]
    rw [hq]
    rfl
  case Pidivq r =>
    cases hl
    obtain ⟨nh,nl,d,q,u,h2,h0,hd,hq,rfl,rfl⟩ := idivq_inv (ge := ge) (f := f) hx
    have e2 : s.regs 2 = nh := by have := hr .RDX; rw [h2] at this; exact this
    have e0 : s.regs 0 = nl := by have := hr .RAX; rw [h0] at this; exact this
    have ed : s.regs (num r) = d := by have := hr r; rw [hd] at this; exact this
    refine pair_nf hr hv rfl fun _ choice => ⟨q,u,choice,?_,rfl,rfl⟩
    rw [divide_signed64, ← e2, ← e0, ← ed] at hq
    simp only [Op.exec, if_true]
    rw [hq]
    rfl
  case Pcmov c d r =>
    cases hl; cases hx
    refine one_keep hr hv hf rfl fun _ _ =>
      ⟨if holds s.flags (cc c) then s.regs (num r) else s.regs (num d),?_,?_⟩
    · simp only [Op.exec]
      split
      · rfl
      · rw [set_same]
    · cases h : eval_testcond c rs with
      | none => trivial
      | some b =>
        rw [hf.condition h]
        cases b
        · exact hr d
        · exact hr r
  case Psetcc c d =>
    cases hl; cases hx
    refine ⟨rfl,rfl,?_,?_⟩
    · intro r h
      have : r ≠ d := fun e => h (by simp [touched, Op.writes, e])
      change Pregmap.set (.IR d) _ rs (.IR r) = _
      simp [Pregmap.set, this]
    · intro next choice
      refine ⟨_,rfl,rfl,rfl,fun next' choice' => ⟨_,rfl,rfl,rfl,?_,fun c n h => hf c n h,fun r => hv r⟩⟩
      refine regs_next (.replace ?_ ?_)
      · intro r h
        have : num r ≠ num d := fun e => h (num_inj e)
        change Rel w _ (Calls.set s.regs (num d) _ (num r))
        rw [set_other this]
        exact hr r
      · change Rel w _ (((Calls.set s.regs (num d) _ (num d)).setWidth 8).setWidth 64)
        rw [show ∀ (g : Reg → Word) x, Calls.set g (num d) x (num d) = x from
          fun _ _ => if_pos rfl, byte_bool]
        cases h : eval_testcond c rs with
        | none => trivial
        | some b =>
          rw [hf.condition h]
          cases b <;> rfl
  case Pshld_ri d r n =>
    cases hl; cases hx
    refine one_nf hr hv rfl fun _ _ => ⟨_,_,rfl,.shld (hr _) (hr _) ?_⟩
    rw [low_wide]
  case Pmovsd_ff d r =>
    cases hl; cases hx
    exact float_keep hr hv hf fun _ _ => ⟨_,rfl,hv _⟩
  case Pcvtsd2ss_ff d r =>
    cases hl; cases hx
    exact float_keep hr hv hf fun _ _ => ⟨_,rfl,.toSingle (hv _)⟩
  case Pcvtss2sd_ff d r =>
    cases hl; cases hx
    exact float_keep hr hv hf fun _ _ => ⟨_,rfl,.toDouble (hv _)⟩
  case Pcvtsi2sd_fr d r =>
    cases hl; cases hx
    exact float_keep hr hv hf fun _ _ => ⟨_,rfl,.floatofint (hr _)⟩
  case Pcvtsl2sd_fr d r =>
    cases hl; cases hx
    exact float_keep hr hv hf fun _ _ => ⟨_,rfl,.floatoflong (hr _)⟩
  case Pcvtsi2ss_fr d r =>
    cases hl; cases hx
    exact float_keep hr hv hf fun _ _ => ⟨_,rfl,.singleofint (hr _)⟩
  case Pcvtsl2ss_fr d r =>
    cases hl; cases hx
    exact float_keep hr hv hf fun _ _ => ⟨_,rfl,.singleoflong (hr _)⟩
  case Paddd_ff d r =>
    cases hl; cases hx
    exact float_keep hr hv hf fun _ _ => ⟨_,rfl,.of_eq addf_value (.arith (hv _) (hv _))⟩
  case Psubd_ff d r =>
    cases hl; cases hx
    exact float_keep hr hv hf fun _ _ => ⟨_,rfl,.of_eq subf_value (.arith (hv _) (hv _))⟩
  case Pmuld_ff d r =>
    cases hl; cases hx
    exact float_keep hr hv hf fun _ _ => ⟨_,rfl,.of_eq mulf_value (.arith (hv _) (hv _))⟩
  case Pdivd_ff d r =>
    cases hl; cases hx
    exact float_keep hr hv hf fun _ _ => ⟨_,rfl,.of_eq divf_value (.arith (hv _) (hv _))⟩
  case Padds_ff d r =>
    cases hl; cases hx
    exact float_keep hr hv hf fun _ _ => ⟨_,rfl,.of_eq addfs_value (.ariths (hv _) (hv _))⟩
  case Psubs_ff d r =>
    cases hl; cases hx
    exact float_keep hr hv hf fun _ _ => ⟨_,rfl,.of_eq subfs_value (.ariths (hv _) (hv _))⟩
  case Pmuls_ff d r =>
    cases hl; cases hx
    exact float_keep hr hv hf fun _ _ => ⟨_,rfl,.of_eq mulfs_value (.ariths (hv _) (hv _))⟩
  case Pdivs_ff d r =>
    cases hl; cases hx
    exact float_keep hr hv hf fun _ _ => ⟨_,rfl,.of_eq divfs_value (.ariths (hv _) (hv _))⟩
  case Psqrtsd d r =>
    cases hl; cases hx
    exact float_keep hr hv hf fun _ _ => ⟨_,rfl,.sqrt (hv _)⟩
  case Pcvttsd2si_rf d r =>
    cases hl; cases hx
    exact one_keep hr hv hf rfl fun _ _ => ⟨_,rfl,.intoffloat (hv _)⟩
  case Pcvttsd2sl_rf d r =>
    cases hl; cases hx
    exact one_keep hr hv hf rfl fun _ _ => ⟨_,rfl,.longoffloat (hv _)⟩
  case Pcvttss2si_rf d r =>
    cases hl; cases hx
    exact one_keep hr hv hf rfl fun _ _ => ⟨_,rfl,.intofsingle (hv _)⟩
  case Pcvttss2sl_rf d r =>
    cases hl; cases hx
    exact one_keep hr hv hf rfl fun _ _ => ⟨_,rfl,.longofsingle (hv _)⟩
  case Pcomisd_ff a b =>
    cases hl; cases hx
    exact compare_shape hr hv (fun r => floats_other rfl) (floats_other rfl) (fun r => floats_other rfl) fun _ _ =>
      ⟨_,rfl,compare_floats_rel (hv _) (hv _)⟩
  case Pcomiss_ff a b =>
    cases hl; cases hx
    exact compare_shape hr hv (fun r => floats32_other rfl) (floats32_other rfl) (fun r => floats32_other rfl) fun _ _ =>
      ⟨_,rfl,compare_floats32_rel (hv _) (hv _)⟩
  case Pxorpd_f d =>
    cases hl; cases hx
    exact float_nf hr hv fun _ _ => ⟨_,rfl,(BitVec.xor_self).trans (by decide)⟩
  case Pxorps_f d =>
    cases hl; cases hx
    refine float_nf hr hv fun _ _ => ⟨_,rfl,?_⟩
    rw [BitVec.xor_self]
    exact (by decide : low 0 = Float32'.to_bits Float32'.zero)
  all_goals exact nomatch hl

end LCC.Binary.Calls
