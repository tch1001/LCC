/-
  x86 string moves in the SysV direction-flag-clear convention. Each MOVS
  transfers the next element, so overlapping ranges would see earlier stores.
  No target operation relies on the abstract memcpy specification.
-/
import LCC.X86.Asmexpand

namespace LCC.AsmexpandProof

open Asm Ireg

/-- A byte or word MOV preserves the other bits in the destination. This
    model requires a defined old integer for the untouched bits. -/
def lowLoad (ge : genv) (rs : regset) (m : Mem) (rd : ireg) (a : addrmode)
    (ch : MemoryChunk) (mask : Int32) : Outcome :=
  match rs (.IR rd), Mem.loadv ch m (eval_addrmode ge a rs) with
  | .Vint old, some (.Vint v) =>
    let n := I32.or (I32.and old mask) v
    .Next (nextinstr (Pregmap.set (.IR rd) (.Vint n) rs)) m
  | _, _ => .Stuck

/-- Explicit forward iteration. The current memory is passed to the next
    load, and both pointers are advanced after every successful store. -/
def moves (width : Nat) : Nat → Val → Val → Mem → Option (Val × Val × Mem)
  | 0, src, dst, m => some (src, dst, m)
  | n+1, .Vptr sb so, .Vptr db d, m =>
    if POfs.unsigned so + width ≤ I64.modulus ∧
        POfs.unsigned d + width ≤ I64.modulus then do
      let bytes ← Mem.loadbytes m sb (POfs.unsigned so) width
      let m' ← Mem.storebytes m db (POfs.unsigned d) bytes
      moves width n (.Vptr sb (POfs.add so (POfs.repr width)))
        (.Vptr db (POfs.add d (POfs.repr width))) m'
    else none
  | _+1, _, _, _ => none

def stringMove (rs : regset) (m : Mem) (width n : Nat) (rep : Bool) : Outcome :=
  match moves width n (rs (.IR RSI)) (rs (.IR RDI)) m with
  | none => .Stuck
  | some (src, dst, m') =>
    let rs' := Pregmap.set (.IR RSI) src (Pregmap.set (.IR RDI) dst rs)
    .Next (nextinstr (if rep then Pregmap.set (.IR RCX) (.Vint I32.zero) rs' else rs')) m'

def repMovsl (rs : regset) (m : Mem) : Outcome :=
  match rs (.IR RCX) with
  | .Vint count => stringMove rs m 4 count.toNat true
  | _ => .Stuck

theorem moves_offsets {n width : Nat} {sb db : Block} {so d : Ptrofs}
    {m m' : Mem} {src dst : Val}
    (h : moves width n (.Vptr sb so) (.Vptr db d) m = some (src, dst, m')) :
    src = .Vptr sb (POfs.add so (POfs.repr (↑(width * n) : Int))) ∧
    dst = .Vptr db (POfs.add d (POfs.repr (↑(width * n) : Int))) := by
  induction n generalizing so d m with
  | zero =>
    cases h
    simp [show POfs.repr 0 = POfs.zero from rfl, POfs.add_zero]
  | succ n ih =>
    rw [moves] at h
    split at h <;> try contradiction
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, _, _, ht⟩ := h
    obtain ⟨hs, hd⟩ := ih ht
    have he : (↑(width * (n+1)) : Int) = width + (↑(width * n) : Int) := by
      rw [Nat.mul_succ]
      omega
    rw [hs, hd, he, POfs.repr_add, POfs.add_assoc, POfs.add_assoc]
    exact ⟨rfl, rfl⟩

theorem repMovsl_effect {rs rs' : regset} {m m' : Mem} {sb db : Block}
    {so d : Ptrofs} {n : Int32}
    (hcount : rs (.IR RCX) = .Vint n) (hsrc : rs (.IR RSI) = .Vptr sb so)
    (hdst : rs (.IR RDI) = .Vptr db d) (h : repMovsl rs m = .Next rs' m') :
    rs' (.IR RCX) = .Vint I32.zero ∧
    rs' (.IR RSI) = .Vptr sb (POfs.add so (POfs.repr (↑(4 * n.toNat) : Int))) ∧
    rs' (.IR RDI) = .Vptr db (POfs.add d (POfs.repr (↑(4 * n.toNat) : Int))) ∧
    rs' .PC = Val.offset_ptr (rs .PC) POfs.one := by
  simp only [repMovsl, hcount, stringMove, hsrc, hdst] at h
  split at h <;> try contradiction
  rename_i _ _ _ hm
  obtain ⟨rfl, rfl⟩ := moves_offsets hm
  cases h
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem advance_offset (o : Ptrofs) (n : Nat)
    (hn : POfs.unsigned o + n ≤ I64.max_unsigned) :
    POfs.unsigned (POfs.add o (POfs.repr n)) = POfs.unsigned o + n := by
  have h : POfs.repr (POfs.unsigned o + n) = POfs.add o (POfs.repr n) := by
    rw [POfs.repr_add, show POfs.repr (POfs.unsigned o) = o from I64.repr_unsigned _]
  rw [← h]
  have hlo : 0 ≤ POfs.unsigned o := (I64.unsigned_range o).1
  exact I64.unsigned_repr _ (by omega) hn

/-- A positive number of forward moves has exactly the bulk-copy memory
    effect when both ranges fit, and are disjoint or identical. This holds
    for arbitrary byte lists, including pointer fragments. -/
theorem moves_copy {n w : Nat} {m m' : Mem} {sb db : Block} {so d : Ptrofs}
    {bytes : List Memval} (hn : 0 < n)
    (hs : POfs.unsigned so + (↑(w * n) : Int) ≤ I64.max_unsigned)
    (hd : POfs.unsigned d + (↑(w * n) : Int) ≤ I64.max_unsigned)
    (hsep : sb ≠ db ∨ POfs.unsigned so = POfs.unsigned d ∨
      POfs.unsigned so + (↑(w * n) : Int) ≤ POfs.unsigned d ∨
      POfs.unsigned d + (↑(w * n) : Int) ≤ POfs.unsigned so)
    (hl : Mem.loadbytes m sb (POfs.unsigned so) (↑(w * n) : Int) = some bytes)
    (hw : Mem.storebytes m db (POfs.unsigned d) bytes = some m') :
    ∃ src dst, moves w n (.Vptr sb so) (.Vptr db d) m = some (src, dst, m') := by
  have hmax : I64.max_unsigned ≤ I64.modulus := by decide
  induction n generalizing m so d bytes with
  | zero => omega
  | succ n ih =>
    have he : (↑(w * (n+1)) : Int) = w + (↑(w * n) : Int) := by
      rw [Nat.mul_succ]
      omega
    rw [he] at hs hd hl hsep
    have hbound : POfs.unsigned so + w ≤ I64.modulus ∧
        POfs.unsigned d + w ≤ I64.modulus := by omega
    rw [moves, if_pos hbound]
    by_cases hz : n = 0
    · subst n
      simp only [Nat.mul_zero, Int.natCast_zero, Int.add_zero] at hl
      simp only [hl, hw, Option.bind_eq_bind, Option.bind, moves]
      exact ⟨_, _, rfl⟩
    obtain ⟨a, rest, h₁, h₂, rfl⟩ :=
      Mem.loadbytes_split _ _ _ _ _ _ hl (by omega) (by omega)
    obtain ⟨t, h₃, h₄⟩ := Mem.storebytes_split _ _ _ _ _ _ hw
    have hlen : (a.length : Int) = w := by
      have := Mem.loadbytes_length _ _ _ _ _ h₁
      omega
    have hload : Mem.loadbytes t sb (POfs.unsigned so + w) (↑(w * n) : Int) = some rest := by
      rw [Mem.loadbytes_storebytes_other _ _ _ _ _ h₃ _ _ _ (by omega)]
      · exact h₂
      · rcases hsep with h | h | h | h
        · exact Or.inl h
        all_goals right; omega
    have aso := advance_offset so w (by omega)
    have ad := advance_offset d w (by omega)
    have hsep' : sb ≠ db ∨ POfs.unsigned so + w = POfs.unsigned d + w ∨
        POfs.unsigned so + w + (↑(w * n) : Int) ≤ POfs.unsigned d + w ∨
        POfs.unsigned d + w + (↑(w * n) : Int) ≤ POfs.unsigned so + w := by
      rcases hsep with h | h | h | h
      · exact Or.inl h
      all_goals right; omega
    rw [hlen] at h₄
    simp only [h₁, h₃, Option.bind_eq_bind, Option.bind]
    exact ih (so := POfs.add so (POfs.repr w)) (d := POfs.add d (POfs.repr w))
      (m := t) (bytes := rest) (by omega) (by rw [aso]; omega) (by rw [ad]; omega)
      (by rw [aso, ad]; exact hsep') (by rw [aso]; exact hload) (by rw [ad]; exact h₄)

/-- Instance for REP MOVSL in the expander's large-copy path. The
    size is a positive multiple of four. No word alignment is needed. -/
theorem repMovsl_copy {rs : regset} {m m' : Mem} {sb db : Block} {so d : Ptrofs}
    {n : Int32} {al : Int} {ge : Senv.T} {v : Val}
    (hcount : rs (.IR RCX) = .Vint n) (hsrc : rs (.IR RSI) = .Vptr sb so)
    (hdst : rs (.IR RDI) = .Vptr db d) (hn : 0 < n.toNat)
    (hs : POfs.unsigned so + (↑(4 * n.toNat) : Int) ≤ I64.max_unsigned)
    (hd : POfs.unsigned d + (↑(4 * n.toNat) : Int) ≤ I64.max_unsigned)
    (h : ExtcallMemcpySem (↑(4 * n.toNat) : Int) al ge [.Vptr db d, .Vptr sb so]
      m E0 v m') : ∃ rs', repMovsl rs m = .Next rs' m' := by
  cases h with
  | intro _ _ _ _ _ _ _ _ _ _ _ _ hsep hl hw =>
    obtain ⟨x, y, hm⟩ := moves_copy hn hs hd hsep hl hw
    simp only [repMovsl, hcount, stringMove, hsrc, hdst, hm]
    exact ⟨_, rfl⟩

end LCC.AsmexpandProof
