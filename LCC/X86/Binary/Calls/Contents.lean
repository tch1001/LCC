/- Initial contents of a variable, as cells of Asm memory and as bytes of a
   loaded file. An address in an initializer is that of a symbol of the
   program, and is stored by the loader or already by the linker. -/
import LCC.X86.Binary.Calls.Memory
import LCC.X86.Binary.Calls.Static
import LCC.X86.Binary.Data

namespace LCC.Binary.Calls

open Asm

def plain (xs : Bytes) : List Piece := xs.map .byte

/-- `look` gives the link-time addresses of symbols. -/
def content (look : Ident → Option Nat) : InitData → Option (List Piece)
  | .Init_int8 n => some (plain (digits 1 n.toNat))
  | .Init_int16 n => some (plain (digits 2 n.toNat))
  | .Init_int32 n => some (plain (digits 4 n.toNat))
  | .Init_int64 n => some (plain (digits 8 n.toNat))
  | .Init_float32 n => some (plain (digits 4 (Float32'.to_bits n).toNat))
  | .Init_float64 n => some (plain (digits 8 (Float.to_bits n).toNat))
  | .Init_space n => some (plain (List.replicate n.toNat 0))
  | .Init_addrof id o => (look id).map fun a => [.word ((a + o.toNat) % 2^64)]

def contents (look : Ident → Option Nat) : List InitData → Option (List Piece)
  | [] => some []
  | d :: ds => match content look d, contents look ds with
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

/-- Cells and bytes agree one by one, and hold no address of the stack. -/
def Filled (w : World) (cs : List Memval) (xs : Bytes) : Prop :=
  cs.length = xs.length ∧ ∀ (i : Nat) c x, cs[i]? = some c → xs[i]? = some x → CleanCell w c x

theorem Filled.append {w cs xs cs' xs'} (h : Filled w cs xs) (h' : Filled w cs' xs') :
    Filled w (cs ++ cs') (xs ++ xs') := by
  refine ⟨by rw [List.length_append, List.length_append, h.1, h'.1],fun i c x hc hx => ?_⟩
  by_cases hi : i < cs.length
  · rw [List.getElem?_append_left hi] at hc
    rw [List.getElem?_append_left (h.1 ▸ hi)] at hx
    exact h.2 i c x hc hx
  · rw [List.getElem?_append_right (by omega)] at hc
    rw [List.getElem?_append_right (by have := h.1; omega), ← h.1] at hx
    exact h'.2 _ c x hc hx

theorem Filled.bytes {w : World} {xs : Bytes} (h : ∀ x ∈ xs, x < 256) :
    Filled w (xs.map fun x => .Byte (BitVec.ofNat 8 x)) xs := by
  refine ⟨List.length_map ..,fun i c x hc hx => ?_⟩
  rw [List.getElem?_map, hx] at hc
  cases hc
  refine ⟨trivial,?_⟩
  change x = (BitVec.ofNat 8 x).toNat
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (h x (List.mem_of_getElem? hx))]

theorem plain_load (xs : Bytes) (bias : Nat) : (plain xs).flatMap (Piece.load bias) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change x :: (plain xs).flatMap _ = _
    rw [ih]

/-- The value of each symbol is its loaded address. -/
def Resolves {F V} (w : World) (ge : Genv.T F V) (look : Ident → Option Nat) (bias : Nat) : Prop :=
  ∀ id a o, look id = some a → Clean w (Genv.symbol_address ge id o) (BitVec.ofNat 64 (bias + a) + o)

theorem content_cells {F V} {w : World} {ge : Genv.T F V} {look bias d ps}
    (good : Resolves w ge look bias) (h : content look d = some ps) :
    Filled w (Genv.bytes_of_init_data ge d) (ps.flatMap (Piece.load bias)) := by
  have num : ∀ n x : Nat, Filled w (inj_bytes (encode_int n (x : Int)))
      ((plain (digits n x)).flatMap (Piece.load bias)) := by
    intro n x
    obtain ⟨h1,h2⟩ := encoded_digits n x
    rw [plain_load, inj_bytes, h1, List.map_map]
    exact .bytes h2
  cases d
  case Init_space n =>
    cases h
    rw [plain_load]
    have := Filled.bytes (w := w) (xs := List.replicate n.toNat 0)
      fun x hx => by rw [List.eq_of_mem_replicate hx]; decide
    rw [List.map_replicate] at this
    exact this
  case Init_addrof id o =>
    obtain ⟨a,ha,he⟩ := Option.map_eq_some_iff.mp h
    cases he
    have hc := good id a o ha
    rw [Genv.bytes_of_init_data]
    unfold Genv.symbol_address at hc
    have load : [Piece.word ((a + o.toNat) % 2^64)].flatMap (Piece.load bias) =
        digits 8 (bias + (a + o.toNat) % 2^64) := List.append_nil _
    rw [load]
    have word : ∀ k < 8, byteOf (bias + (a + o.toNat) % 2^64) k =
        byteOf (BitVec.ofNat 64 (bias + a) + o).toNat k := by
      intro k hk
      rw [← byteOf_word 8 hk, BitVec.toNat_add, BitVec.toNat_ofNat, show 256^8 = 2^64 by decide]
      congr 1
      omega
    split
    · next b hb =>
      rw [hb] at hc
      refine ⟨rfl,fun i c x hi hx => ?_⟩
      have hlt : i < 8 := by
        have := (List.getElem?_eq_some_iff.mp hx).1
        rwa [digits_length] at this
      rw [digits_get hlt, word i hlt] at hx
      cases hx
      exact clean_cells (ch := .Mint64) (by simp [Chunk]) hc.rel (.inr hc) hi
    · refine ⟨rfl,fun i c x hi _ => ?_⟩
      obtain ⟨_,he⟩ := List.getElem?_eq_some_iff.mp hi
      rw [List.getElem_replicate] at he
      subst he
      exact ⟨trivial,trivial⟩
  all_goals cases h; exact num _ _

theorem contents_cells {F V} {w : World} {ge : Genv.T F V} {look bias ds ps}
    (good : Resolves w ge look bias) (h : contents look ds = some ps) :
    Filled w (Genv.bytes_of_init_data_list ge ds) (ps.flatMap (Piece.load bias)) := by
  induction ds generalizing ps with
  | nil => cases h; exact ⟨rfl,nofun⟩
  | cons d ds ih =>
    rw [contents] at h
    split at h <;> try contradiction
    next xs ys hx hy =>
    cases h
    rw [Genv.bytes_of_init_data_list, List.flatMap_append]
    exact (content_cells good hx).append (ih hy)

theorem _root_.LCC.Binary.Initial.contents {look ds xs} (h : Initial ds xs) :
    contents look ds = some (plain xs) := by
  induction h with
  | nil => rfl
  | _ _ ih => simp only [Calls.contents, content, ih, plain, List.map_append]

/-- The cells of a variable at program start. -/
theorem contents_memory {p : Asm.program} {w : World} {m : LCC.Mem} {b : LCC.Block} {v : Globvar Unit}
    {look bias ps} (good : Resolves w (Genv.globalenv p) look bias)
    (hv : Genv.find_var_info (Genv.globalenv p) b = some v) (hm : Genv.init_mem p = some m)
    (plain : v.gvar_volatile = false) (hc : contents look v.gvar_init = some ps) :
    (∀ o k q, Mem.perm m b o k q → 0 ≤ o ∧ o < (ps.flatMap (Piece.load bias)).length) ∧
      ∀ (i : Nat) x, (ps.flatMap (Piece.load bias))[i]? = some x → CleanCell w (cell m b i) x := by
  obtain ⟨_,hp,_,hl⟩ := Genv.init_mem_characterization p hv hm
  have hl := hl plain
  obtain ⟨len,hx⟩ := contents_cells good hc
  have size := Mem.loadbytes_length _ _ _ _ _ hl
  rw [len] at size
  refine ⟨fun o k q h => ?_,fun i x hi => ?_⟩
  · obtain ⟨h1,h2,_⟩ := hp o k q h
    omega
  · have hlt := (List.getElem?_eq_some_iff.mp hi).1
    unfold Mem.loadbytes at hl
    split at hl <;> try contradiction
    injection hl with hl
    have := getN_get (p := 0) (c := PMap.get b m.mem_contents) (n := (init_data_list_size v.gvar_init).toNat)
      (k := i) (by omega)
    rw [hl, Int.zero_add] at this
    exact hx i _ x this hi

end LCC.Binary.Calls
