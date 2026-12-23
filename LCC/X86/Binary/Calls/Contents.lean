/- Initial contents of a variable, as cells of Asm memory and as bytes of a
   file. Initializers with addresses are not covered. -/
import LCC.X86.Binary.Calls.Memory
import LCC.X86.Binary.Data

namespace LCC.Binary.Calls

open Asm

def content : InitData → Option Bytes
  | .Init_int8 n => some (digits 1 n.toNat)
  | .Init_int16 n => some (digits 2 n.toNat)
  | .Init_int32 n => some (digits 4 n.toNat)
  | .Init_int64 n => some (digits 8 n.toNat)
  | .Init_float32 n => some (digits 4 (Float32'.to_bits n).toNat)
  | .Init_float64 n => some (digits 8 (Float.to_bits n).toNat)
  | .Init_space n => some (List.replicate n.toNat 0)
  | .Init_addrof .. => none

def contents : List InitData → Option Bytes
  | [] => some []
  | d :: ds => match content d, contents ds with
    | some xs, some ys => some (xs ++ ys)
    | _, _ => none

theorem encoded_digits (n x : Nat) :
    encode_int n (x : Int) = (digits n x).map (BitVec.ofNat 8) ∧ ∀ y ∈ digits n x, y < 256 := by
  change bytes_of_int n (x : Int) = _ ∧ _
  induction n generalizing x with
  | zero => exact ⟨rfl,nofun⟩
  | succ n ih =>
    obtain ⟨h1,h2⟩ := ih (x/256)
    constructor
    · rw [bytes_of_int, digits, List.map_cons, ← h1]
      congr 1
      rw [BitVec.ofInt_natCast]
      apply BitVec.eq_of_toNat_eq
      simp
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact Nat.mod_lt _ (by decide)
      · exact h2 y hy

theorem content_cells {F V} {ge : Genv.T F V} {d xs} (h : content d = some xs) :
    Genv.bytes_of_init_data ge d = xs.map (fun x => .Byte (BitVec.ofNat 8 x)) ∧ ∀ x ∈ xs, x < 256 := by
  have num : ∀ n x : Nat, inj_bytes (encode_int n (x : Int)) =
      (digits n x).map (fun x => .Byte (BitVec.ofNat 8 x)) ∧ ∀ y ∈ digits n x, y < 256 := by
    intro n x
    obtain ⟨h1,h2⟩ := encoded_digits n x
    refine ⟨?_,h2⟩
    rw [inj_bytes, h1, List.map_map]
    rfl
  cases d <;> cases h
  case Init_space n =>
    refine ⟨?_,fun x hx => by rw [List.eq_of_mem_replicate hx]; decide⟩
    rw [List.map_replicate]
    rfl
  all_goals exact num _ _

theorem contents_cells {F V} {ge : Genv.T F V} {ds xs} (h : contents ds = some xs) :
    Genv.bytes_of_init_data_list ge ds = xs.map (fun x => .Byte (BitVec.ofNat 8 x)) ∧ ∀ x ∈ xs, x < 256 := by
  induction ds generalizing xs with
  | nil => cases h; exact ⟨rfl,nofun⟩
  | cons d ds ih =>
    rw [contents] at h
    split at h <;> try contradiction
    next xs ys hx hy =>
    cases h
    obtain ⟨h1,h2⟩ := content_cells (ge := ge) hx
    obtain ⟨h3,h4⟩ := ih hy
    refine ⟨by rw [Genv.bytes_of_init_data_list, h1, h3, List.map_append],fun x h => ?_⟩
    rcases List.mem_append.mp h with h | h
    · exact h2 x h
    · exact h4 x h

theorem _root_.LCC.Binary.Initial.contents {ds xs} (h : Initial ds xs) : contents ds = some xs := by
  induction h with
  | nil => rfl
  | _ _ ih => simp only [Calls.contents, content, ih]

/-- The cells of a variable at program start. -/
theorem contents_memory {p : Asm.program} {m : LCC.Mem} {b : LCC.Block} {v : Globvar Unit} {xs : Bytes}
    (hv : Genv.find_var_info (Genv.globalenv p) b = some v) (hm : Genv.init_mem p = some m)
    (plain : v.gvar_volatile = false) (hc : contents v.gvar_init = some xs) :
    (∀ o k q, Mem.perm m b o k q → 0 ≤ o ∧ o < xs.length) ∧
      ∀ i < xs.length, ∃ x, xs[i]? = some x ∧ x < 256 ∧ cell m b i = .Byte (BitVec.ofNat 8 x) := by
  obtain ⟨_,hp,_,hl⟩ := Genv.init_mem_characterization p hv hm
  have hl := hl plain
  obtain ⟨hb,hx⟩ := contents_cells (ge := Genv.globalenv p) hc
  rw [hb] at hl
  have size := Mem.loadbytes_length _ _ _ _ _ hl
  rw [List.length_map] at size
  refine ⟨fun o k q h => ?_,fun i hi => ?_⟩
  · obtain ⟨h1,h2,_⟩ := hp o k q h
    omega
  · unfold Mem.loadbytes at hl
    split at hl <;> try contradiction
    injection hl with hl
    have := getN_get (p := 0) (c := PMap.get b m.mem_contents) (n := (init_data_list_size v.gvar_init).toNat)
      (k := i) (by omega)
    rw [hl, List.getElem?_map, List.getElem?_eq_getElem hi, Int.zero_add] at this
    exact ⟨xs[i],List.getElem?_eq_getElem hi,hx _ (List.getElem_mem _),(Option.some.inj this).symm⟩

end LCC.Binary.Calls
