/- The loader for programs that write and read.

   It is `Loader.lean` with two differences: the code of `putchar` and
   `getchar` is stored next to that of the other library functions, and
   sixteen bytes before the variables are kept for the byte that the two
   functions pass to the kernel. -/
import LCC.ARM.Machine.Loader
import LCC.ARM.Machine.Hosted

namespace LCC.ARM.A32
open Asm

attribute [local instance] byteOffsets

variable [Caller] {soft : Bool} {cfg : Config} {p : Asm.Program} {lo mid data size : Nat} {t₀ : Table} {r : Loading}
  {lib : Library} {Z : Zones} {s : MState}

/-- Bytes before the variables, of which `putchar` and `getchar` use the first. -/
def cellSize : Nat := 16

/-- The address of that byte. -/
def Loading.cell (r : Loading) : Address := BitVec.ofNat 32 r.data

def storeProvided (soft : Bool) (buffer : Address) (A : Place) (t : Table) (x : Block × ExternalFunction) : Table :=
  match A x.1, provided soft buffer x.2 with
  | some a, some l => storeCode t a l
  | _, _ => t

/-- The code of a library function, if it has code, is at its address. -/
def checkProvided (soft : Bool) (buffer : Address) (r : Loading) (x : Address × ExternalFunction) : Bool :=
  match provided soft buffer x.2 with
  | none => true
  | some l => x.1.toNat % 4 == 0 && holdsCode r.start.mem x.1 l && decide (r.lo ≤ x.1.toNat) &&
    decide (x.1.toNat + 4 * l.length ≤ r.mid) &&
    !(decide (x.1.toNat ≤ (Caller.address).toNat) && decide ((Caller.address).toNat < x.1.toNat + 4 * l.length))

/-- Load `p` from address `lo` on, with `size` bytes of stack. -/
def loadHosted (soft : Bool) (p : Asm.Program) (lo size : Nat) : Option Loading :=
  let ge := Genv.globalenv p
  let mid := after (plan p lo 0).code 0
  let A := placeOf (plan p lo (mid + gap + cellSize))
  let buffer : Address := BitVec.ofNat 32 (mid + gap)
  ((functions ge).foldlM (fun t (b, f) => (A b).bind fun base =>
      (lowerFunction (addresses ge A) base f).map (storeCode t base)) (∅ : Table)).bind fun t =>
    (build soft p lo mid (mid + gap + cellSize) size ((externals ge).foldl (storeProvided soft buffer A) t)).bind fun r =>
      if r.entries.all (checkProvided soft buffer r) then some { r with data := mid + gap } else none

/-! ## Correctness -/

theorem build_facts (h : build soft p lo mid data size t₀ = some r) :
    r.mid = mid ∧ r.data = data ∧ data ≤ r.limit ∧ r.limit + size < 2 ^ 32 ∧ mid ≤ data ∧
    ∀ x ∈ r.entries, ∃ b, (b, x.2) ∈ externals (Genv.globalenv p) := by
  obtain ⟨main, hmain, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · rename_i ok
    cases h
    obtain ⟨-, -, -, le', -, -, room, -, -, -⟩ := ok
    refine ⟨rfl, rfl, ?_, room, le', fun x hx => ?_⟩
    · exact (Cursor.addAll_le p.prog_defs ⟨PTree.empty _, .xH, lo, data⟩).2.1
    · obtain ⟨⟨b, ef⟩, hy, e⟩ := List.mem_filterMap.mp hx
      obtain ⟨q, -, rfl⟩ := Option.map_eq_some_iff.mp e
      exact ⟨b, hy⟩
  · contradiction

/-- The loaded program is one of `build`, with the bytes before its variables. -/
theorem loadHosted_ok (h : loadHosted soft p lo size = some r) :
    ∃ r₀ mid d t₀, build soft p lo mid (d + cellSize) size t₀ = some r₀ ∧ r = { r₀ with data := d } ∧
      r₀.entries.all (checkProvided soft (BitVec.ofNat 32 d) r₀) = true := by
  obtain ⟨t, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r₀, hb, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · cases h
    exact ⟨r₀, _, _, _, hb, rfl, by assumption⟩
  · contradiction

theorem Launch.inner {r₀ : Loading} {d : Nat} (launch : Launch Z { r₀ with data := d } size s) (le : d ≤ r₀.data) : Launch Z r₀ size s :=
  ⟨launch.pc, launch.link, launch.aligned, launch.room, launch.code, fun x h₁ h₂ => launch.data x (Nat.le_trans le h₁) h₂,
    ⟨launch.rights.text, fun x h₁ h₂ => launch.rights.data x (Nat.le_trans le h₁) h₂, launch.rights.stack⟩⟩

theorem loadHosted_launch (little : cfg.big_endian = false) (h : loadHosted soft p lo size = some r) (hl : lib.entry = r.entry)
    (launch : Launch Z r size s) : Loaded cfg size p Z r.address lib s := by
  obtain ⟨r₀, mid, d, t₀, hb, rfl, -⟩ := loadHosted_ok h
  exact build_launch little hb hl (launch.inner (by have := (build_facts hb).2.1; omega))

/-- The byte of `putchar` and `getchar` can be read and written. -/
theorem loadHosted_cell (h : loadHosted soft p lo size = some r) (launch : Launch Z r size s) : ¬ Z.fixed r.cell ∧ Z.readable r.cell := by
  obtain ⟨r₀, mid, d, t₀, hb, rfl, -⟩ := loadHosted_ok h
  obtain ⟨-, hd, le, room, -⟩ := build_facts hb
  unfold cellSize at hd le
  have e : (BitVec.ofNat 32 d).toNat = d := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  refine launch.rights.data _ ?_ ?_
  · exact Nat.le_of_eq e.symm
  · change (BitVec.ofNat 32 d).toNat < r₀.limit
    omega

/-- The code of the library is in memory. -/
theorem loadHosted_supplied (h : loadHosted soft p lo size = some r)
    (all : ∀ x ∈ externals (Genv.globalenv p), provided soft r.cell x.2 ≠ none) (launch : Launch Z r size s) :
    Supplied soft r.cell Z r.entry s.mem := by
  obtain ⟨r₀, mid, d, t₀, hb, rfl, checks⟩ := loadHosted_ok h
  obtain ⟨hmid, hd, le, room, le', from_⟩ := build_facts hb
  have small : r₀.mid < 2 ^ 32 := by omega
  intro a ef he
  obtain ⟨⟨a', ef'⟩, hx, e⟩ := Option.map_eq_some_iff.mp he
  cases e
  have at_ : a' = a := by simpa using List.find?_some hx
  subst at_
  have mem := List.mem_of_find?_eq_some hx
  obtain ⟨b, hb'⟩ := from_ _ mem
  obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp (all _ hb')
  have hl' : provided soft (BitVec.ofNat 32 d) ef' = some l := hl
  have check := List.all_eq_true.mp checks _ mem
  simp only [checkProvided, hl', Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not] at check
  obtain ⟨⟨⟨⟨al, code⟩, lower⟩, upper⟩, out⟩ := check
  have inside : ∀ k < 4 * l.length, r₀.lo ≤ (a' + BitVec.ofNat 32 k).toNat ∧ (a' + BitVec.ofNat 32 k).toNat < r₀.mid := fun k hk => by
    rw [add_toNat upper hk small]; omega
  refine ⟨l, hl, al, fun k x hx => ?_, fun k hk => ⟨launch.rights.text _ (inside k hk).1 (inside k hk).2, fun e => ?_⟩⟩
  · have lt := (List.getElem?_eq_some_iff.mp hx).1
    rw [readBytes_congr (mem := r₀.start.mem) fun j hj => ?_]
    · exact holdsCode_ok code k x hx
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact launch.code _ (inside _ (by omega)).1 (inside _ (by omega)).2
  · have := add_toNat upper hk small
    rw [e] at this
    omega

end LCC.ARM.A32
