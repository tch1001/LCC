/-
  The rights that Linux gives to the process of an executable file.

  `Elf.pages P f N top sp`: the pages of `P` bytes that have a byte of a
  segment get the rights of the segment, and the process may use the stack,
  from `N` bytes below its first stack pointer `sp` to `top`, with the
  arguments of the program and its environment above `sp`. These rights are
  enough for the theorems about processes (`pages_rights`), if there is one
  more page of room between the program and the stack. What else the kernel maps
  does no harm, unless it is just below the stack or at address 0
  (`Rights.union`).
-/
import LCC.AArch64.LinuxProcess

namespace LCC.AArch64.Machine

/-- The page of `P` bytes that has the address `x` meets the segment, which
    gives the right number `bit`. -/
def Elf.Segment.maps (P : Nat) (g : Segment) (bit : Nat) (x : Address) : Prop :=
  g.flags.testBit bit = true ∧ g.address < x.toNat / P * P + P ∧ x.toNat / P * P < g.address + g.size

/-- The rights of a process that Linux makes of `f`, with pages of `P` bytes. -/
def Elf.pages (P : Nat) (f : ByteArray) (N top : Nat) (sp : Address) : Zones where
  readable x := (∃ e, parse f = some e ∧ ∃ g ∈ e.segments, g.maps P 2 x) ∨ sp.toNat ≤ x.toNat + N ∧ x.toNat < top
  writable x := (∃ e, parse f = some e ∧ ∃ g ∈ e.segments, g.maps P 1 x) ∨ sp.toNat ≤ x.toNat + N ∧ x.toNat < top
  executable x := ∃ e, parse f = some e ∧ ∃ g ∈ e.segments, g.maps P 0 x

/-- The sizes of pages that Linux has on AArch64. -/
def PageSize (P : Nat) : Prop := P = 4096 ∨ P = 16384 ∨ P = 65536

def Zones.union (z z' : Zones) : Zones where
  readable x := z.readable x ∨ z'.readable x
  writable x := z.writable x ∨ z'.writable x
  executable x := z.executable x ∨ z'.executable x

namespace Elf

variable {P N G top : Nat} {f : ByteArray} {s : MState} {g : Segment} {bit : Nat} {x : Address}

theorem Segment.permits.maps (h : g.permits bit x) (page : PageSize P) : g.maps P bit x := by
  obtain ⟨flag, low, high⟩ := h
  refine ⟨flag, ?_, ?_⟩ <;> rcases page with rfl | rfl | rfl <;> omega

theorem apart {R : Segment → Segment → Prop} (sym : ∀ a b, R a b → R b a) {l : List Segment} (h : l.Pairwise R) {a b : Segment}
    (ha : a ∈ l) (hb : b ∈ l) : a = b ∨ R a b := by
  induction h with
  | nil => cases ha
  | cons h _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact .inl rfl
    · exact .inr (h _ hb')
    · exact .inr (sym _ _ (h _ ha'))
    · exact ih ha' hb'

/-- A page belongs to one segment only. So it does not matter in which order
    Linux maps them. -/
theorem maps_one (ok : checkPages f = true) (page : PageSize P) {e : Executable} (he : parse f = some e) {a b : Segment} (ha : a ∈ e.segments)
    (hb : b ∈ e.segments) {i j : Nat} (h : a.maps P i x) (h' : b.maps P j x) : a = b := by
  rw [checkPages, he] at ok
  simp only [Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨-, l, u⟩ := h
  obtain ⟨-, l', u'⟩ := h'
  rcases apart (fun _ _ => Or.symm) ok.2 ha hb with same | h
  · exact same
  · rcases page with rfl | rfl | rfl <;> omega

end Elf
end LCC.AArch64.Machine

namespace LCC.AArch64.Executable
open Machine

variable {P N G top : Nat} {f : ByteArray} {s : MState} {zones : Zones}

/-- **What Linux gives to a process is enough.** -/
theorem pages_rights (ok : Elf.checkPages f = true) (page : PageSize P) (started : Elf.Started f (N + G + P) s) (above : s.sp.toNat ≤ top) :
    Rights f N G s.sp (Elf.pages P f N top s.sp) := by
  obtain ⟨⟨e, he, -, segments⟩, -⟩ := started
  rw [Elf.checkPages, he] at ok
  simp only [Option.any_some, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨some_, ok⟩, -⟩ := ok
  have wide : ∀ {bit : Nat} {x : Address}, (∃ e, Elf.parse f = some e ∧ ∃ g ∈ e.segments, g.permits bit x) →
      ∃ e, Elf.parse f = some e ∧ ∃ g ∈ e.segments, g.maps P bit x := fun ⟨e, he, g, hg, h⟩ => ⟨e, he, g, hg, h.maps page⟩
  have free : ∀ {bit : Nat} {x : Address}, s.sp.toNat ≤ x.toNat + (N + G) →
      ¬ ∃ e, Elf.parse f = some e ∧ ∃ g ∈ e.segments, g.maps P bit x := by
    rintro bit x low ⟨e', he', g, hg, -, -, upper⟩
    cases he.symm.trans he'
    have := (segments g hg).1
    rcases page with rfl | rfl | rfl <;> omega
  refine ⟨⟨fun x h => h.imp wide (.imp_right (Nat.lt_of_lt_of_le · above)), fun x h => h.imp wide (.imp_right (Nat.lt_of_lt_of_le · above)), fun x h => wide h⟩,
    fun x low below => ⟨fun h => h.elim (free low) (by omega), fun h => h.elim (free low) (by omega)⟩, ?_⟩
  rintro (⟨e', he', g, hg, -, lower, -⟩ | ⟨low, -⟩)
  · cases he.symm.trans he'
    have := (ok g hg).1
    rw [show (0 : Address).toNat = 0 from rfl] at lower
    rcases page with rfl | rfl | rfl <;> omega
  · cases h : e.segments with
    | nil => rw [h] at some_; contradiction
    | cons g l =>
      have hg : g ∈ e.segments := by rw [h]; exact List.mem_cons_self
      have := (segments g hg).1
      have := (ok g hg).1
      rw [show (0 : Address).toNat = 0 from rfl] at low
      omega

/-- Other parts of the memory do no harm, if they are not just below the stack
    or at address 0. -/
theorem Rights.union (rights : Rights f N G s.sp zones) {other : Zones} (null : ¬ other.writable 0)
    (room : ∀ x : Address, s.sp.toNat ≤ x.toNat + (N + G) → x.toNat + N < s.sp.toNat → ¬ other.readable x ∧ ¬ other.writable x) :
    Rights f N G s.sp (zones.union other) where
  le := ⟨fun x h => .inl (rights.le.readable x h), fun x h => .inl (rights.le.writable x h), fun x h => .inl (rights.le.executable x h)⟩
  room x low below := ⟨fun h => h.elim (rights.room x low below).1 (room x low below).1, fun h => h.elim (rights.room x low below).2 (room x low below).2⟩
  null h := h.elim rights.null null

end LCC.AArch64.Executable
