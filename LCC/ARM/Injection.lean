/- Memory injections for ARM32. Offsets add modulo 2^32, so LCC.Mem.inject
   (whose stored pointers move modulo 2^64) is wrong for stored ARM pointers
   that wrap. We keep it for the part that ignores contents: permissions,
   alignment, overlap and allocation, stated on the source memory with its
   contents erased. Contents and representability have ARM clauses. -/
import LCC.ARM.Memory

namespace LCC.ARM

abbrev Meminj := LCC.Val.Meminj

namespace Val

inductive inject (j : Meminj) : Val → Val → Prop where
  | int (n : Int32) : inject j (Vint n) (Vint n)
  | long (n : Int64) : inject j (Vlong n) (Vlong n)
  | float (f : Float) : inject j (Vfloat f) (Vfloat f)
  | single (f : Float32') : inject j (Vsingle f) (Vsingle f)
  | ptr (b₁ : Block) (o₁ : Ptrofs) (b₂ : Block) (o₂ : Ptrofs) (d : Int)
      (map : j b₁ = some (b₂, d)) (shift : o₂ = I32.add o₁ (I32.repr d)) :
      inject j (Vptr b₁ o₁) (Vptr b₂ o₂)
  | undef (v : Val) : inject j Vundef v

abbrev inject_list (j : Meminj) := ListForall2 (inject j)

variable {j j' : Meminj} {v v' u u' w w' : Val} {vs vs' : List Val}

theorem inject.incr (h : inject j v v') (up : inject_incr j j') : inject j' v v' := by
  cases h <;> constructor
  · exact up _ _ _ ‹_›
  · assumption

theorem inject_list.incr (h : inject_list j vs vs') (up : inject_incr j j') :
    inject_list j' vs vs' := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (h.incr up) ih

theorem inject.has_type (h : inject j v v') {t : Typ} (ty : v'.has_type t) : v.has_type t := by
  cases h <;> cases t <;> first | exact ty | trivial

theorem inject.load_result (h : inject j v v') (c : MemoryChunk) :
    inject j (load_result c v) (load_result c v') := by
  cases h
  case ptr => cases c <;> first | exact .undef _ | (exact .ptr _ _ _ _ _ ‹_› ‹_›)
  case undef => cases c <;> exact .undef _
  all_goals
    cases c <;> simp only [Val.load_result, norm_bool] <;> try constructor
    try (split <;> constructor)

theorem inject.offset (h : inject j v v') (d : Ptrofs) :
    inject j (v.offset_ptr d) (v'.offset_ptr d) := by
  cases h <;> try exact .undef _
  next map shift =>
    refine .ptr _ _ _ _ _ map ?_
    rw [shift, I32.add_assoc, I32.add_commut (I32.repr _), ← I32.add_assoc]

theorem inject.longofwords (h : inject j v v') (g : inject j u u') :
    inject j (longofwords v u) (longofwords v' u') := by
  cases h <;> cases g <;> constructor

theorem inject.loword (h : inject j v v') : inject j v.loword v'.loword := by
  cases h <;> constructor

theorem inject.hiword (h : inject j v v') : inject j v.hiword v'.hiword := by
  cases h <;> constructor

theorem inject.normalize (h : inject j v v') (t : Typ) :
    inject j (v.normalize t) (v'.normalize t) := by
  cases h <;> cases t <;> first
    | exact .undef _
    | (constructor <;> assumption)
    | constructor

/-- Two injections of the same defined value agree. -/
theorem inject.unique (h : inject j u v) (g : inject j u w) (d : u ≠ Vundef) : v = w := by
  cases h <;> cases g <;> try rfl
  · next m e _ _ _ m' e' =>
      rw [m] at m'; cases m'; rw [e, e']
  · exact absurd rfl d

/-- The value kept by a memory fragment. It does not depend on the target. -/
def raw : Val → LCC.Val
  | Vundef => LCC.Vundef
  | Vint n => LCC.Vint n
  | Vlong n => LCC.Vlong n
  | Vfloat f => LCC.Vfloat f
  | Vsingle f => LCC.Vsingle f
  | Vptr b o => LCC.Vptr b (o.setWidth 64)

theorem to_raw (cfg : Config) (v : Val) : (toTarget cfg v).toVal = raw v := by cases v <;> rfl

theorem of_raw (cfg : Config) (v : Val) :
    fromTarget cfg (Target.Value.ofVal cfg.target (raw v)) = v := by
  rw [← to_raw cfg, Target.Value.ofVal_toVal, from_to]

theorem raw_inj (h : raw v = raw w) : v = w := by
  have c : Config := ⟨.armv7a, false, .hardfloat, false, rfl⟩
  rw [← of_raw c v, h, of_raw]

theorem raw_undef (h : raw v = LCC.Vundef) : v = Vundef := raw_inj h

end Val

/-- ARM relation of stored bytes. -/
inductive ByteInj (j : Meminj) : Memval → Memval → Prop where
  | byte (n : Byte) : ByteInj j (.Byte n) (.Byte n)
  | frag (u w : Val) (q : Quantity) (n : Nat) (h : Val.inject j u w) :
      ByteInj j (.Fragment u.raw q n) (.Fragment w.raw q n)
  | undef (x : Memval) : ByteInj j .Undef x

namespace ByteInj

variable {j j' : Meminj} {l l' : List Memval} {u w : Val}

theorem incr {x y : Memval} (h : ByteInj j x y) (up : inject_incr j j') : ByteInj j' x y := by
  cases h
  · exact .byte _
  · next h => exact .frag _ _ _ _ (h.incr up)
  · exact .undef _

abbrev All (j : Meminj) := ListForall2 (ByteInj j)

theorem bytes (h : All j l l') : ∀ bs, proj_bytes l = some bs → proj_bytes l' = some bs := by
  induction h with
  | nil => exact fun _ h => h
  | @cons x y l l' h _ ih =>
    intro bs p
    cases h <;> simp only [proj_bytes] at p ⊢ <;> try contradiction
    cases q : proj_bytes l with
    | none => rw [q] at p; contradiction
    | some r => rw [q] at p; rw [ih r q]; exact p

theorem not_bytes (h : All j l l') (n : proj_bytes l = none) (n' : proj_bytes l' ≠ none) :
    Memval.Undef ∈ l := by
  induction h with
  | nil => simp [proj_bytes] at n
  | @cons x y l l' h _ ih =>
    cases h with
    | byte b =>
      simp only [proj_bytes] at n n'
      cases p : proj_bytes l with
      | some r => rw [p] at n; contradiction
      | none =>
        cases p' : proj_bytes l' with
        | none => rw [p'] at n'; exact absurd rfl n'
        | some r => exact List.mem_cons_of_mem _ (ih p (by rw [p']; simp))
    | frag => simp [proj_bytes] at n'
    | undef => exact List.mem_cons_self ..

theorem check (h : All j l l') (hv : Val.inject j u w) (d : u ≠ Vundef) :
    ∀ n q, check_value n u.raw q l = true → check_value n w.raw q l' = true := by
  induction h with
  | nil => intro n q c; cases n <;> exact c
  | @cons x y l l' h _ ih =>
    intro n q c
    cases n with
    | zero => simp [check_value] at c
    | succ n =>
      cases h with
      | byte | undef => simp [check_value] at c
      | frag u' w' q' n' h =>
        simp only [check_value, Bool.and_eq_true, decide_eq_true_eq] at c
        obtain ⟨⟨⟨ev, eq⟩, en⟩, c⟩ := c
        obtain rfl := Val.raw_inj ev
        subst eq en
        obtain rfl := hv.unique h d
        simp [check_value, ih _ _ c]

theorem value (h : All j l l') (q : Quantity) :
    proj_value q l = LCC.Vundef ∨
      ∃ u w, proj_value q l = Val.raw u ∧ proj_value q l' = Val.raw w ∧ Val.inject j u w := by
  cases h with
  | nil => exact .inl rfl
  | @cons x y l l' h t =>
    cases h with
    | byte | undef => exact .inl rfl
    | frag u w q' n h =>
      simp only [proj_value]
      by_cases c : check_value (size_quantity_nat q) u.raw q (.Fragment u.raw q' n :: l) = true
      · by_cases d : u = Vundef
        · subst d; exact .inl (by simp [Val.raw])
        · right
          exact ⟨u, w, if_pos c, if_pos (check (.cons (.frag _ _ _ _ h) t) h d _ _ c), h⟩
      · exact .inl (if_neg c)

theorem undef_any : ∀ l, All j (List.replicate (List.length l) .Undef) l
  | [] => .nil
  | _ :: l => .cons (.undef _) (undef_any l)

theorem inj_bytes_self : ∀ bs : List Byte, All j (inj_bytes bs) (inj_bytes bs)
  | [] => .nil
  | _ :: bs => .cons (.byte _) (inj_bytes_self bs)

theorem inj_value_raw (h : Val.inject j u w) (q : Quantity) :
    All j (inj_value q u.raw) (inj_value q w.raw) := by
  unfold inj_value
  generalize size_quantity_nat q = n
  induction n with
  | zero => exact .nil
  | succ n ih => exact .cons (.frag _ _ _ _ h) ih

theorem encode (cfg : Config) (c : MemoryChunk) (h : Val.inject j u w) :
    All j (cfg.target.encode_val c (Val.toTarget cfg u))
      (cfg.target.encode_val c (Val.toTarget cfg w)) := by
  have e32 : ∀ v, cfg.target.encode_val .Many32 (Val.toTarget cfg v) = inj_value .Q32 v.raw := by
    intro v; cases v <;> rfl
  have e64 : ∀ v, cfg.target.encode_val .Many64 (Val.toTarget cfg v) = inj_value .Q64 v.raw := by
    intro v; cases v <;> rfl
  have any : ∀ (c : MemoryChunk) (l : List Memval), l.length = size_chunk_nat c →
      All j (List.replicate (size_chunk_nat c) .Undef) l := by
    intro c l e; rw [← e]; exact undef_any l
  cases h with
  | undef v =>
    cases c <;> first
      | exact any _ _ (Target.encode_val_length ..)
      | (rw [e32,e32]; exact inj_value_raw (.undef _) _)
      | (rw [e64,e64]; exact inj_value_raw (.undef _) _)
  | ptr _ _ _ _ _ m s =>
    have h : Val.inject j _ _ := .ptr _ _ _ _ _ m s
    cases c <;> first
      | exact any _ _ (Target.encode_val_length ..)
      | (rw [e32,e32]; exact inj_value_raw h _)
      | (rw [e64,e64]; exact inj_value_raw h _)
      | exact inj_value_raw h .Q32
      | exact any .Mint64 (List.replicate 8 .Undef) rfl
  | int n | long n | float n | single n =>
    cases c <;> first
      | exact any _ _ (Target.encode_val_length ..)
      | (rw [e32]; exact inj_value_raw (by constructor) _)
      | (rw [e64]; exact inj_value_raw (by constructor) _)
      | (simp only [Target.encode_val,Val.toTarget]; exact inj_bytes_self _)

private theorem data (cfg : Config) (c : MemoryChunk) (bs : List Byte) :
    Val.inject j (Val.fromTarget cfg (cfg.target.decode_val c (inj_bytes bs)))
      (Val.fromTarget cfg (cfg.target.decode_val c (inj_bytes bs))) := by
  unfold Target.decode_val
  rw [proj_inj_bytes]
  cases c <;> try constructor
  simp only [LCC.Val.norm_bool]
  split <;> constructor

theorem decode (cfg : Config) (c : MemoryChunk) (h : All j l l') :
    Val.inject j (Val.fromTarget cfg (cfg.target.decode_val c l))
      (Val.fromTarget cfg (cfg.target.decode_val c l')) := by
  have frag : ∀ q, Val.inject j
      (Val.fromTarget cfg (cfg.target.load_result c (Target.Value.ofVal _ (proj_value q l))))
      (Val.fromTarget cfg (cfg.target.load_result c (Target.Value.ofVal _ (proj_value q l')))) := by
    intro q
    obtain h|⟨u,w,h,h',i⟩ := value h q
    · rw [h]
      cases c <;> exact .undef _
    · rw [h,h',← Val.to_raw cfg,← Val.to_raw cfg,Target.Value.ofVal_toVal,
        Target.Value.ofVal_toVal,Val.from_load_result,Val.from_load_result]
      exact i.load_result c
  cases p : proj_bytes l with
  | some bs =>
    have p' := bytes h bs p
    have d := data (j := j) cfg c bs
    unfold Target.decode_val at d ⊢
    rw [proj_inj_bytes] at d
    rw [p,p']
    exact d
  | none =>
    cases p' : proj_bytes l' with
    | some bs =>
      have un := not_bytes h p (by rw [p']; simp)
      have z : Val.fromTarget cfg (cfg.target.decode_val c l) = Vundef := by
        unfold Target.decode_val
        rw [p]
        cases c <;> first
          | rfl
          | simp only [proj_value_undef _ _ un]; rfl
      rw [z]; exact .undef _
    | none =>
      unfold Target.decode_val
      rw [p,p']
      cases c <;> first
        | exact .undef _
        | exact frag _

end ByteInj

/-- The same block table and permissions, with every cell undefined. -/
def blank (m : Mem) : Mem where
  mem_contents := PMap.init (ZMap.init .Undef)
  mem_access := m.mem_access
  nextblock := m.nextblock
  access_max := m.access_max
  nextblock_noaccess := m.nextblock_noaccess
  contents_default _ := rfl

def cell (m : Mem) (b : Block) (ofs : Int) : Memval := ZMap.get ofs (PMap.get b m.mem_contents)

structure Inject (j : Meminj) (m tm : Mem) : Prop where
  shape : Mem.inject j (blank m) tm
  contents : ∀ b ofs b' d, j b = some (b', d) → Mem.perm m b ofs .Cur .Readable →
    ByteInj j (cell m b ofs) (cell tm b' (ofs + d))
  representable : ∀ b b' d (ofs : Ptrofs), j b = some (b', d) →
    (Mem.perm m b (I32.unsigned ofs) .Max .Nonempty ∨
      Mem.perm m b (I32.unsigned ofs - 1) .Max .Nonempty) →
    0 ≤ d ∧ 0 ≤ I32.unsigned ofs + d ∧ I32.unsigned ofs + d ≤ I32.max_unsigned

variable {j j' : Meminj} {m m' tm tm' : Mem} {b b' : Block} {d ofs lo hi : Int}

/-- The common injection on erased memories only sees permissions and the
    next block. -/
theorem shape_congr (h : Mem.inject j m tm)
    (a : m'.mem_access = m.mem_access) (n : m'.nextblock = m.nextblock)
    (ta : tm'.mem_access = tm.mem_access) (tn : tm'.nextblock = tm.nextblock) :
    Mem.inject j (blank m') tm' := by
  have p : ∀ b ofs k q, Mem.perm (blank m') b ofs k q ↔ Mem.perm m b ofs k q := by
    intro b ofs k q; simp only [Mem.perm, blank, a]
  have tp : ∀ b ofs k q, Mem.perm tm' b ofs k q ↔ Mem.perm tm b ofs k q := by
    intro b ofs k q; simp only [Mem.perm, ta]
  constructor
  · constructor
    · intro b b' d ofs k q hj hp
      exact (tp ..).mpr (h.mi_inj.mi_perm b b' d ofs k q hj ((p ..).mp hp))
    · intro b b' d ofs sz q hj hs hr
      exact h.mi_inj.mi_align b b' d ofs sz q hj hs fun x hx => (p ..).mp (hr x hx)
    · intros; exact .undef _
  · intro b hv
    exact h.mi_freeblocks b (by simpa only [Mem.valid_block, blank, n] using hv)
  · intro b b' d hj
    simpa only [Mem.valid_block, tn] using h.mi_mappedblocks b b' d hj
  · intro b₁ b₁' d₁ b₂ b₂' d₂ o₁ o₂ ne h₁ h₂ p₁ p₂
    exact h.mi_no_overlap _ _ _ _ _ _ _ _ ne h₁ h₂ ((p ..).mp p₁) ((p ..).mp p₂)
  · intro b b' d ofs hj hp
    exact h.mi_representable b b' d ofs hj (hp.imp (p ..).mp (p ..).mp)
  · intro b ofs b' d k q hj hp
    rcases h.mi_perm_inv b ofs b' d k q hj ((tp ..).mp hp) with h|h
    · exact .inl ((p ..).mpr h)
    · exact .inr fun g => h ((p ..).mp g)

namespace Inject

theorem perm (h : Inject j m tm) (map : j b = some (b', d)) {k : PermKind} {p : Permission}
    (hp : Mem.perm m b ofs k p) : Mem.perm tm b' (ofs + d) k p :=
  h.shape.mi_inj.mi_perm b b' d ofs k p map hp

theorem valid (h : Inject j m tm) (map : j b = some (b', d)) :
    Mem.valid_block m b ∧ Mem.valid_block tm b' :=
  ⟨Mem.valid_block_inject_1 (m₁ := blank m) map h.shape, h.shape.mi_mappedblocks _ _ _ map⟩

theorem range (h : Inject j m tm) (map : j b = some (b', d)) {k : PermKind} {p : Permission}
    (hr : Mem.range_perm m b lo hi k p) : Mem.range_perm tm b' (lo + d) (hi + d) k p := by
  intro x hx
  have := h.perm map (hr (x - d) (by omega))
  rwa [Int.sub_add_cancel] at this

theorem no_overlap (h : Inject j m tm) {b₁ b₁' b₂ b₂' : Block} {d₁ d₂ o₁ o₂ : Int}
    (ne : b₁ ≠ b₂) (h₁ : j b₁ = some (b₁', d₁)) (h₂ : j b₂ = some (b₂', d₂))
    (p₁ : Mem.perm m b₁ o₁ .Max .Nonempty) (p₂ : Mem.perm m b₂ o₂ .Max .Nonempty) :
    b₁' ≠ b₂' ∨ o₁ + d₁ ≠ o₂ + d₂ :=
  h.shape.mi_no_overlap _ _ _ _ _ _ _ _ ne h₁ h₂ p₁ p₂

private theorem nonempty {k : PermKind} {p : Permission} (h : Mem.perm m b ofs k p) :
    Mem.perm m b ofs .Max .Nonempty :=
  Mem.perm_implies _ _ _ _ p _ (Mem.perm_max _ _ _ k _ h) (.perm_any_N _)

/-- A valid or one-past-valid pointer moves without wrapping. -/
theorem address (h : Inject j m tm) (map : j b = some (b', d)) (o : Ptrofs)
    (hp : Mem.perm m b (I32.unsigned o) .Max .Nonempty ∨
      Mem.perm m b (I32.unsigned o - 1) .Max .Nonempty) :
    I32.unsigned (I32.add o (I32.repr d)) = I32.unsigned o + d := by
  obtain ⟨nn, lo, hi⟩ := h.representable b b' d o map hp
  have ho := I32.unsigned_range o
  rw [I32.add_unsigned, I32.unsigned_repr d nn (by omega)]
  exact I32.unsigned_repr _ lo hi

theorem getN (h : Inject j m tm) (map : j b = some (b', d)) (n : Nat) (ofs : Int)
    (hr : Mem.range_perm m b ofs (ofs + n) .Cur .Readable) :
    ByteInj.All j (Mem.getN n ofs (PMap.get b m.mem_contents))
      (Mem.getN n (ofs + d) (PMap.get b' tm.mem_contents)) := by
  induction n generalizing ofs with
  | zero => exact .nil
  | succ n ih =>
    refine .cons (h.contents b ofs b' d map (hr ofs (by omega))) ?_
    rw [show ofs + d + 1 = ofs + 1 + d by omega]
    exact ih _ fun x hx => hr x (by omega)

theorem loadbytes (h : Inject j m tm) (map : j b = some (b', d)) {n : Int} {l : List Memval}
    (ld : Mem.loadbytes m b ofs n = some l) :
    ∃ l', Mem.loadbytes tm b' (ofs + d) n = some l' ∧ ByteInj.All j l l' := by
  have hr := Mem.loadbytes_range_perm _ _ _ _ _ ld
  have hr' := h.range map hr
  unfold Mem.loadbytes at ld ⊢
  rw [if_pos hr] at ld
  rw [show ofs + n + d = ofs + d + n by omega] at hr'
  rw [if_pos hr']
  cases ld
  exact ⟨_, rfl, h.getN map _ _ fun x hx => hr x (by omega)⟩

end Inject

private theorem setN_get (l : List Memval) (p q : Int) (c : ZMap.t Memval)
    (h : p ≤ q ∧ q < p + l.length) :
    ZMap.get q (Mem.setN l p c) = l[(q - p).toNat]'(by omega) := by
  induction l generalizing p c with
  | nil => simp at h; omega
  | cons x l ih =>
    simp only [Mem.setN]
    by_cases e : q = p
    · subst e
      rw [Mem.setN_outside _ _ _ _ (.inl (by omega)), ZMap.gss]
      simp
    · rw [ih (p + 1) _ (by simp at h; omega)]
      have : (q - p).toNat = (q - (p + 1)).toNat + 1 := by omega
      simp [this]

theorem forall_get {P : Memval → Memval → Prop} {l l' : List Memval}
    (h : ListForall2 P l l') : ∀ i (a : i < l.length) (a' : i < l'.length), P l[i] l'[i] := by
  induction h with
  | nil => intro i a; simp at a
  | cons h _ ih =>
    intro i a a'
    cases i with
    | zero => exact h
    | succ i => exact ih i (by simpa using a) (by simpa using a')

theorem cell_storebytes {l : List Memval} (st : Mem.storebytes m b ofs l = some m')
    (x : Block) (q : Int) (hq : x ≠ b ∨ q < ofs ∨ ofs + l.length ≤ q) :
    cell m' x q = cell m x q := by
  simp only [cell, Mem.storebytes_mem_contents _ _ _ _ _ st, PMap.gsspec]
  split
  · next e =>
      subst e
      have hq := hq.resolve_left (not_not_intro rfl)
      exact Mem.setN_outside _ _ _ _ (by omega)
  · rfl

theorem cell_storebytes_in {l : List Memval} (st : Mem.storebytes m b ofs l = some m')
    (q : Int) (hq : ofs ≤ q ∧ q < ofs + l.length) :
    cell m' b q = l[(q - ofs).toNat]'(by omega) := by
  simp only [cell, Mem.storebytes_mem_contents _ _ _ _ _ st, PMap.gss]
  exact setN_get _ _ _ _ hq

namespace Inject

theorem storebytes (h : Inject j m tm) (map : j b = some (b', d)) {l l' : List Memval}
    (st : Mem.storebytes m b ofs l = some m') (hl : ByteInj.All j l l') :
    ∃ tm', Mem.storebytes tm b' (ofs + d) l' = some tm' ∧ Inject j m' tm' := by
  have hr := Mem.storebytes_range_perm _ _ _ _ _ st
  have hr' := h.range map hr
  have len := hl.length_eq
  obtain ⟨tm', st'⟩ := Mem.range_perm_storebytes tm b' (ofs + d) l'
    (by rw [← len, show ofs + d + (l.length : Int) = ofs + l.length + d by omega]; exact hr')
  have a := Mem.storebytes_access _ _ _ _ _ st
  have p : ∀ x q k r, Mem.perm m' x q k r ↔ Mem.perm m x q k r := by
    intro x q k r; simp only [Mem.perm, a]
  refine ⟨tm', st', shape_congr h.shape a (Mem.nextblock_storebytes m _ _ _ _ st)
    (Mem.storebytes_access _ _ _ _ _ st') (Mem.nextblock_storebytes _ _ _ _ _ st'), ?_, ?_⟩
  · intro x q x' dx mx hp
    have hp := (p ..).mp hp
    by_cases e : x = b
    · subst e
      rw [map] at mx; cases mx
      by_cases i : ofs ≤ q ∧ q < ofs + l.length
      · rw [cell_storebytes_in st q i, cell_storebytes_in st' (q + d) (by omega)]
        have := forall_get hl (q - ofs).toNat (by omega) (by omega)
        simpa only [show q + d - (ofs + d) = q - ofs by omega] using this
      · rw [cell_storebytes st x q (by omega), cell_storebytes st' b' (q + d) (by omega)]
        exact h.contents x q b' d map hp
    · rw [cell_storebytes st x q (.inl e), cell_storebytes st' x' (q + dx)]
      · exact h.contents x q x' dx mx hp
      · by_cases i : x' = b'
        · right
          apply Classical.byContradiction
          intro n
          have w := nonempty (hr (q + dx - d) (by omega))
          exact (h.no_overlap e mx map (nonempty hp) w).elim (· i) (by omega)
        · exact .inl i
  · intro x x' dx o mx hp
    exact h.representable x x' dx o mx (hp.imp (p ..).mp (p ..).mp)

theorem alignment (h : Inject j m tm) (map : j b = some (b', d)) (cfg : Config) (c : MemoryChunk)
    {k : PermKind} {p : Permission} (hr : Mem.range_perm m b ofs (ofs + size_chunk c) k p) :
    cfg.target.align_chunk c ∣ d := by
  have hd := h.shape.mi_inj.mi_align b b' d ofs (size_chunk c) p map (size_chunk_pos c)
    fun x hx => Mem.perm_max _ _ _ k _ (hr x hx)
  refine Int.dvd_trans ?_ hd
  cases c <;> first | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | (exact ⟨4, rfl⟩) | exact ⟨8, rfl⟩

theorem load (h : Inject j m tm) (map : j b = some (b', d)) {cfg : Config} {c : MemoryChunk}
    {v : Val} (ld : Memory.load cfg c m b ofs = some v) :
    ∃ v', Memory.load cfg c tm b' (ofs + d) = some v' ∧ Val.inject j v v' := by
  unfold Memory.load at ld ⊢
  split at ld <;> try contradiction
  next al =>
    obtain ⟨l, bs, rfl⟩ := Option.map_eq_some_iff.mp ld
    obtain ⟨l', bs', hl⟩ := h.loadbytes map bs
    rw [if_pos (Int.dvd_add al (h.alignment map cfg c (Mem.loadbytes_range_perm _ _ _ _ _ bs))), bs']
    exact ⟨_, rfl, ByteInj.decode cfg c hl⟩

theorem store (h : Inject j m tm) (map : j b = some (b', d)) {cfg : Config} {c : MemoryChunk}
    {v v' : Val} (st : Memory.store cfg c m b ofs v = some m') (hv : Val.inject j v v') :
    ∃ tm', Memory.store cfg c tm b' (ofs + d) v' = some tm' ∧ Inject j m' tm' := by
  unfold Memory.store at st ⊢
  split at st <;> try contradiction
  next al =>
    have hr := Mem.storebytes_range_perm _ _ _ _ _ st
    rw [Target.encode_val_length, ← size_chunk_conv] at hr
    rw [if_pos (Int.dvd_add al (h.alignment map cfg c hr))]
    exact h.storebytes map st (ByteInj.encode cfg c hv)

private theorem load_nonempty {cfg : Config} {c : MemoryChunk} {v : Val}
    (ld : Memory.load cfg c m b ofs = some v) : Mem.perm m b ofs .Max .Nonempty := by
  unfold Memory.load at ld
  split at ld <;> try contradiction
  obtain ⟨l, ld, _⟩ := Option.map_eq_some_iff.mp ld
  have := size_chunk_pos c
  exact nonempty (Mem.loadbytes_range_perm _ _ _ _ _ ld ofs (by omega))

theorem _root_.LCC.ARM.Memory.store_range {cfg : Config} {c : MemoryChunk} {v : Val}
    (st : Memory.store cfg c m b ofs v = some m') :
    Mem.range_perm m b ofs (ofs + size_chunk c) .Cur .Writable := by
  unfold Memory.store at st
  split at st <;> try contradiction
  have hr := Mem.storebytes_range_perm _ _ _ _ _ st
  rwa [Target.encode_val_length, ← size_chunk_conv] at hr

theorem _root_.LCC.ARM.Memory.store_nextblock {cfg : Config} {c : MemoryChunk} {v : Val}
    (st : Memory.store cfg c m b ofs v = some m') : m'.nextblock = m.nextblock := by
  unfold Memory.store at st
  split at st <;> try contradiction
  exact Mem.nextblock_storebytes _ _ _ _ _ st

private theorem store_nonempty {cfg : Config} {c : MemoryChunk} {v : Val}
    (st : Memory.store cfg c m b ofs v = some m') : Mem.perm m b ofs .Max .Nonempty := by
  have := size_chunk_pos c
  exact nonempty (Memory.store_range st ofs (by omega))

theorem loadv (h : Inject j m tm) {cfg : Config} {c : MemoryChunk} {a a' v : Val}
    (ld : Memory.loadv cfg c m a = some v) (ha : Val.inject j a a') :
    ∃ v', Memory.loadv cfg c tm a' = some v' ∧ Val.inject j v v' := by
  cases ha <;> try contradiction
  next b o b' o' d map shift =>
    subst shift
    simp only [Memory.loadv] at ld ⊢
    rw [h.address map o (.inl (load_nonempty ld))]
    exact h.load map ld

theorem storev (h : Inject j m tm) {cfg : Config} {c : MemoryChunk} {a a' v v' : Val}
    (st : Memory.storev cfg c m a v = some m') (ha : Val.inject j a a') (hv : Val.inject j v v') :
    ∃ tm', Memory.storev cfg c tm a' v' = some tm' ∧ Inject j m' tm' := by
  cases ha <;> try contradiction
  next b o b' o' d map shift =>
    subst shift
    simp only [Memory.storev] at st ⊢
    rw [h.address map o (.inl (store_nonempty st))]
    exact h.store map st hv

theorem free_left (h : Inject j m tm) (f : Mem.free m b lo hi = some m') : Inject j m' tm := by
  have back := Mem.perm_free_3 _ _ _ _ _ f
  have f' : Mem.free (blank m) b lo hi = some (Mem.unchecked_free (blank m) b lo hi) := by
    unfold Mem.free at f ⊢
    split at f <;> try contradiction
    next hr => exact if_pos hr
  have e := Mem.free_result _ _ _ _ _ f
  refine ⟨shape_congr (m := Mem.unchecked_free (blank m) b lo hi)
    (Mem.free_left_inject h.shape f') ?_ ?_ rfl rfl, ?_, ?_⟩
  · subst e; rfl
  · subst e; rfl
  · intro x q x' dx mx hp
    have := h.contents x q x' dx mx (back _ _ _ _ hp)
    simpa only [cell, Mem.free_contents _ _ _ _ _ f] using this
  · intro x x' dx o mx hp
    exact h.representable x x' dx o mx (hp.imp (back _ _ _ _) (back _ _ _ _))

/-- Contents and permissions seen through the injection are all that matters
    on the right. -/
theorem valid_pointer (h : Inject j m tm) (map : j b = some (b', d))
    (hv : Mem.valid_pointer m b ofs = true) : Mem.valid_pointer tm b' (ofs + d) = true := by
  rw [Mem.valid_pointer_nonempty_perm] at hv ⊢
  exact h.perm map hv

theorem weak_valid_pointer (h : Inject j m tm) (map : j b = some (b', d))
    (hv : Mem.weak_valid_pointer m b ofs = true) :
    Mem.weak_valid_pointer tm b' (ofs + d) = true := by
  rw [Mem.weak_valid_pointer_spec] at hv ⊢
  rcases hv with hv|hv
  · exact .inl (h.valid_pointer map hv)
  · have := h.valid_pointer map hv
    rw [show ofs - 1 + d = ofs + d - 1 by omega] at this
    exact .inr this

theorem weak_nonempty (hv : Mem.weak_valid_pointer m b ofs = true) :
    Mem.perm m b ofs .Max .Nonempty ∨ Mem.perm m b (ofs - 1) .Max .Nonempty := by
  rw [Mem.weak_valid_pointer_spec, Mem.valid_pointer_nonempty_perm,
    Mem.valid_pointer_nonempty_perm] at hv
  exact hv.imp (Mem.perm_cur_max _ _ _ _) (Mem.perm_cur_max _ _ _ _)

/-- Pointer comparisons defined on the source give the same answer on the
    target. -/
theorem cmpu_bool (h : Inject j m tm) {c : Comparison} {u u' v v' : Val} {r : Bool}
    (cu : Val.cmpu_bool (Mem.valid_pointer m) c u v = some r)
    (hu : Val.inject j u u') (hv : Val.inject j v v') :
    Val.cmpu_bool (Mem.valid_pointer tm) c u' v' = some r := by
  have weak : ∀ {b b' : Block} {d : Int} (o : Ptrofs), j b = some (b', d) →
      Val.weak_valid_ptr (Mem.valid_pointer m) b (I32.unsigned o) = true →
      I32.unsigned (I32.add o (I32.repr d)) = I32.unsigned o + d ∧
      Val.weak_valid_ptr (Mem.valid_pointer tm) b' (I32.unsigned (I32.add o (I32.repr d))) = true := by
    intro b b' d o map w
    have a := h.address map o (weak_nonempty w)
    exact ⟨a, by rw [a]; exact h.weak_valid_pointer map w⟩
  have strong : ∀ {b : Block} {o : Int}, Mem.valid_pointer m b o = true →
      Val.weak_valid_ptr (Mem.valid_pointer m) b o = true := by
    intro b o w; simp [Val.weak_valid_ptr, w]
  cases hu <;> cases hv <;> simp only [Val.cmpu_bool] at cu ⊢ <;> try contradiction
  · exact cu
  · next n b₁ o₁ b₂ o₂ d map shift =>
    subst shift
    split at cu <;> try contradiction
    next g =>
      rw [Bool.and_eq_true] at g
      rw [g.1, (weak o₁ map g.2).2]
      exact cu
  · next b₁ o₁ b₂ o₂ d map shift n =>
    subst shift
    split at cu <;> try contradiction
    next g =>
      rw [Bool.and_eq_true] at g
      rw [g.1, (weak o₁ map g.2).2]
      exact cu
  · next b₁ o₁ b₁' o₁' d₁ map₁ shift₁ b₂ o₂ b₂' o₂' d₂ map₂ shift₂ =>
    subst shift₁ shift₂
    split at cu
    next e =>
      subst e
      rw [map₁] at map₂; cases map₂
      split at cu <;> try contradiction
      next g =>
        rw [Bool.and_eq_true] at g
        obtain ⟨a₁, w₁⟩ := weak o₁ map₁ g.1
        obtain ⟨a₂, w₂⟩ := weak o₂ map₁ g.2
        rw [if_pos rfl, w₁, w₂]
        have rep := h.representable _ _ _ o₁ map₁ (weak_nonempty g.1)
        simp only [Bool.and_self, ↓reduceIte]
        have rep' := h.representable _ _ _ o₂ map₁ (weak_nonempty g.2)
        rw [← cu, I32.translate_cmpu]
        · rw [I32.unsigned_repr _ rep.1 (by have := I32.unsigned_range o₁; omega)]
          exact rep.2
        · rw [I32.unsigned_repr _ rep.1 (by have := I32.unsigned_range o₁; omega)]
          exact rep'.2
    next ne =>
      split at cu <;> try contradiction
      next g =>
        rw [Bool.and_eq_true] at g
        obtain ⟨a₁, w₁⟩ := weak o₁ map₁ (strong g.1)
        obtain ⟨a₂, w₂⟩ := weak o₂ map₂ (strong g.2)
        have p₁ := h.valid_pointer map₁ g.1
        have p₂ := h.valid_pointer map₂ g.2
        have q₁ := Mem.perm_cur_max _ _ _ _ ((Mem.valid_pointer_nonempty_perm ..).mp g.1)
        have q₂ := Mem.perm_cur_max _ _ _ _ ((Mem.valid_pointer_nonempty_perm ..).mp g.2)
        split
        next e =>
          rw [w₁, w₂]
          have ns := (h.no_overlap ne map₁ map₂ q₁ q₂).resolve_left (not_not_intro e)
          rw [← a₁, ← a₂] at ns
          have ne' := I32.eq_false _ _ fun x => ns (congrArg I32.unsigned x)
          simp only [Bool.and_self, ↓reduceIte]
          rw [← cu]
          cases c <;> simp only [Val.cmp_different_blocks, reduceCtorEq] at cu ⊢ <;>
            simp only [I32.cmpu, ne', Bool.not_false]
        next => rw [a₁, a₂, p₁, p₂]; exact cu

end Inject
end LCC.ARM
