/-
  Size preservation for initializer writes. Includes the overlapping-write
  path, which can split existing data into target-ordered bytes.
-/
import LCC.Target.InitData
import LCC.Cfrontend.Initializersproof

namespace LCC.Target.Initializers

open LCC.Initializers
variable {t : Target}

theorem size_append (t : Target) (a b : List InitData) :
    t.initListSize (a ++ b) = t.initListSize a + t.initListSize b := by
  induction a <;> simp_all [initListSize, Int.add_assoc]

theorem size_reverse (t : Target) (a : List InitData) :
    t.initListSize a.reverse = t.initListSize a := by
  induction a <;> simp_all [initListSize, size_append, Int.add_comm]

theorem size_bytes (t : Target) (bs : List Byte) (il : List InitData) :
    t.initListSize (add_rev_bytes bs il) = bs.length + t.initListSize il := by
  induction bs generalizing il with
  | nil => simp [add_rev_bytes]
  | cons b bs ih =>
    simp only [add_rev_bytes, ih, initListSize, Init_byte, initSize, List.length_cons]
    omega

theorem size_zeros (t : Target) (n : Int) (il : List InitData) :
    t.initListSize (add_zeros n il) = n.toNat + t.initListSize il := by
  unfold add_zeros
  generalize n.toNat = k
  induction k <;> simp_all [List.replicate_succ, initListSize, initSize] <;> omega

theorem normalize_size {il out : List InitData} {d : Int} (h : normalize t il d = .ok out) :
    t.initListSize out = t.initListSize il := by
  induction il generalizing d out with
  | nil =>
    rw [normalize.eq_def] at h
    dsimp only at h
    split at h <;> cases h
    rfl
  | cons i il ih =>
    rw [normalize.eq_def] at h
    dsimp only at h
    split at h
    · cases h; rfl
    · cases i
      case Init_addrof => cases h
      case Init_space n =>
        simp only at h
        split at h
        · obtain ⟨rest, hr, he⟩ := Res.bind_inversion h
          cases he
          rw [size_zeros, ih hr, initListSize, initSize]
          omega
        · cases h
          rw [size_zeros, initListSize, initListSize, initSize, initSize]
          omega
      all_goals
        obtain ⟨rest, hr, he⟩ := Res.bind_inversion h
        cases he
        simp only [size_bytes, encode_int_length, initListSize, initSize, ih hr]
        <;> rfl

theorem decompose_size (t : Target) {il rest : List InitData} {d : Int} {bs : List Byte}
    (h : decompose il d = .ok (bs,rest)) :
    bs.length = d.toNat ∧ t.initListSize il = d.toNat + t.initListSize rest := by
  obtain ⟨ns, rfl, rfl, hn⟩ := Initializersproof.decompose_spec _ _ _ _ h
  have hx : t.initListSize (ns.map InitData.Init_int8) = ns.length := by
    clear h hn
    induction ns <;> simp_all [initListSize, initSize] <;> omega
  simp [size_append, hx, hn]

theorem trisection_size {il rest : List InitData} {d n : Int} {xs ys : List Byte}
    (h : trisection t il d n = .ok (xs,ys,rest)) :
    xs.length = d.toNat ∧ ys.length = n.toNat ∧
    t.initListSize il = d.toNat + (n.toNat : Int) + t.initListSize rest := by
  obtain ⟨a, ha, h⟩ := Res.bind_inversion h
  obtain ⟨⟨_,b⟩, hb, h⟩ := Res.bind_inversion h
  obtain ⟨⟨_,_⟩, hc, he⟩ := Res.bind_inversion h
  cases he
  obtain ⟨hx,hb⟩ := decompose_size t hb
  obtain ⟨hy,hc⟩ := decompose_size t hc
  refine ⟨hx,hy,?_⟩
  rw [← normalize_size ha, hb, hc]
  omega

/-- The cursor counts exactly the bytes represented so far. -/
def Sized (t : Target) (s : state) : Prop :=
  t.initListSize s.init = s.curr ∧ s.curr ≤ s.total_size

theorem initial_sized (t : Target) {n : Int} (hn : 0 ≤ n) : Sized t (initial_state n) :=
  ⟨rfl, hn⟩

theorem pad_sized {s : state} {pos : Int} (hs : Sized t s) (hp : pos ≤ s.total_size) :
    Sized t (pad_to s pos) := by
  unfold pad_to
  split
  · exact hs
  · refine ⟨?_, hp⟩
    simp only [initListSize, initSize, hs.1]
    omega

theorem store_sized {s s' : state} {pos : Int} {i : InitData}
    (hs : Sized t s) (h : storeData t s pos i = .ok s') : Sized t s' := by
  obtain ⟨lo, hi, _⟩ := storeData_bounds h
  simp only [storeData, lo, hi, decide_true, Bool.and_self, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte] at h
  split at h
  · cases h
    refine ⟨?_,hi⟩
    simp only [initListSize]
    split <;> simp only [initListSize, initSize, hs.1] <;> omega
  · obtain ⟨⟨xs,ys,rest⟩,ht,he⟩ := Res.bind_inversion h
    cases he
    have hp := pad_sized hs hi
    have hn : 0 ≤ t.initSize i := by cases i <;> simp [initSize] <;> omega
    have hcurr := Initializersproof.curr_pad_to s (pos + t.initSize i)
    obtain ⟨hx, _, hsize⟩ := trisection_size ht
    refine ⟨?_,hp.2⟩
    simp only [size_bytes, initListSize, hx]
    have := hp.1
    omega

theorem finish_size {s : state} {il : List InitData}
    (hs : Sized t s) (h : init_data_list_of_state s = .ok il) :
    t.initListSize il = s.total_size := by
  rw [init_data_list_of_state, if_pos hs.2] at h
  cases h
  rw [size_reverse, (pad_sized hs (Int.le_refl _)).1]
  unfold pad_to
  split
  · exact Int.le_antisymm hs.2 (by assumption)
  · rfl

end LCC.Target.Initializers
