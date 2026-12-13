/- Raw-byte entry points. A successfully decoded scalar sequence has
   exactly the original UTF-8 representation, including non-ASCII inputs. -/
import LCC.Cparser.LexerProof.Position

namespace LCC.Cparser.Lexer
namespace Proof

theorem bytes_data (bs : ByteArray) : bs.toList = bs.data.toList := by
  suffices ∀ i acc, ByteArray.toList.loop bs i acc =
      acc.reverse ++ bs.data.toList.drop i by simpa [ByteArray.toList] using this 0 []
  intro i acc
  induction i, acc using ByteArray.toList.loop.induct bs with
  | case1 i acc h ih =>
    have hget : bs.get! i = bs.data[i] := by
      cases bs; rename_i data; exact getElem!_pos data i h
    have hlen : i < bs.data.toList.length := by simpa using h
    rw [ByteArray.toList.loop, if_pos h, ih, List.drop_eq_getElem_cons hlen, hget]
    simp; rfl
  | case2 i acc h =>
    have hlen : bs.data.toList.length ≤ i := by simpa using Nat.le_of_not_gt h
    rw [ByteArray.toList.loop, if_neg h, List.drop_eq_nil_of_le hlen, List.append_nil]

theorem valid_toNat {n : Nat} (h : n.isValidChar) : (Char.ofNat n).toNat = n := by
  rw [Char.ofNat, dif_pos h]
  rfl

theorem scalar_ok {off line min n c} (h : decodeUtf8Scalar off line min n = .ok c) :
    min ≤ n ∧ c.toNat = n ∧ n < 0x110000 := by
  unfold decodeUtf8Scalar at h
  split at h; case isTrue => cases h
  split at h; case isTrue => cases h
  rename_i hn
  simp at hn
  split at h; case isTrue => cases h
  cases h
  exact ⟨by omega, valid_toNat (by unfold Nat.isValidChar; omega), by omega⟩

theorem continuations_ok {off line n bs vals rest}
    (h : takeUtf8Continuations off line n bs = .ok (vals, rest)) :
    bs = vals.map UInt8.ofNat ++ rest ∧ ∀ v ∈ vals, 128 ≤ v ∧ v ≤ 191 := by
  induction n generalizing off bs vals with
  | zero => rw [takeUtf8Continuations] at h; cases h; simp
  | succ n ih =>
    cases bs with
    | nil => rw [takeUtf8Continuations] at h; cases h
    | cons b bs =>
      rw [takeUtf8Continuations] at h
      split at h; case isFalse => cases h
      rename_i hb
      split at h; case h_2 => cases h
      rename_i ht; cases h
      obtain ⟨rfl, ha⟩ := ih ht
      simp [isUtf8Continuation] at hb
      exact ⟨by simp, by simp [hb]; exact ha⟩

theorem encode_one {b : UInt8} (hb : b.toNat ≤ 127) :
    String.utf8EncodeChar (Char.ofNat b.toNat) = [b] := by
  have he := valid_toNat (n := b.toNat) (by unfold Nat.isValidChar; omega)
  unfold Char.toNat at he
  simp [String.utf8EncodeChar, he, hb]

theorem encode_two {b : UInt8} {x : Nat} {c : Char}
    (lo : 194 ≤ b.toNat) (hi : b.toNat ≤ 223)
    (hv : ∀ v ∈ [x], 128 ≤ v ∧ v ≤ 191)
    (he : c.toNat = (b.toNat - 192) * 64 + (x - 128)) :
    String.utf8EncodeChar c = [b, UInt8.ofNat x] := by
  simp at hv
  unfold Char.toNat at he
  unfold String.utf8EncodeChar
  rw [if_neg (by omega), if_pos (by omega)]
  congr 1
  · exact UInt8.toNat_inj.mp (by rw [UInt8.toNat_ofNat']; omega)
  · congr 2; omega

theorem encode_three {b : UInt8} {x y : Nat} {c : Char}
    (lo : 224 ≤ b.toNat) (hi : b.toNat ≤ 239)
    (hv : ∀ v ∈ [x, y], 128 ≤ v ∧ v ≤ 191)
    (hmin : 2048 ≤ c.toNat)
    (he : c.toNat = (b.toNat - 224) * 4096 + (x - 128) * 64 + (y - 128)) :
    String.utf8EncodeChar c = [b, UInt8.ofNat x, UInt8.ofNat y] := by
  simp at hv
  unfold Char.toNat at he hmin
  unfold String.utf8EncodeChar
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  congr 1
  · exact UInt8.toNat_inj.mp (by rw [UInt8.toNat_ofNat']; omega)
  · simp only [List.cons.injEq, and_true]
    exact ⟨congrArg _ (by omega), congrArg _ (by omega)⟩

theorem encode_four {b : UInt8} {x y z : Nat} {c : Char}
    (lo : 240 ≤ b.toNat) (hi : b.toNat ≤ 244)
    (hv : ∀ v ∈ [x, y, z], 128 ≤ v ∧ v ≤ 191)
    (hmin : 65536 ≤ c.toNat)
    (he : c.toNat = (b.toNat - 240) * 262144 + (x - 128) * 4096 + (y - 128) * 64 + (z - 128)) :
    String.utf8EncodeChar c = [b, UInt8.ofNat x, UInt8.ofNat y, UInt8.ofNat z] := by
  simp at hv
  unfold Char.toNat at he hmin
  unfold String.utf8EncodeChar
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  congr 1
  · exact UInt8.toNat_inj.mp (by rw [UInt8.toNat_ofNat']; omega)
  · simp only [List.cons.injEq, and_true]
    exact ⟨congrArg _ (by omega), congrArg _ (by omega), congrArg _ (by omega)⟩

theorem scalar_bind {off line min n f text}
    (h : (decodeUtf8Scalar off line min n >>= f) = Except.ok (text : String)) :
    ∃ c : Char, min ≤ c.toNat ∧ c.toNat = n ∧ f c = .ok text := by
  cases he : decodeUtf8Scalar off line min n with
  | error _ => rw [he] at h; cases h
  | ok c =>
    rw [he] at h
    obtain ⟨hmin, he, _⟩ := scalar_ok he
    exact ⟨c, by omega, he, h⟩

def encoded (cs : Text) := cs.flatMap String.utf8EncodeChar

theorem encoded_step {out acc bs head c}
    (h : out = encoded (c :: acc).reverse ++ bs)
    (he : String.utf8EncodeChar c = head) :
    out = encoded acc.reverse ++ (head ++ bs) := by
  simp [h, encoded, he]

set_option maxHeartbeats 1000000 in
theorem decode_sound {fuel bs off line acc text}
    (h : decodeUtf8Bytes.go fuel bs off line acc = .ok text) :
    encoded text.toList = encoded acc.reverse ++ bs := by
  induction fuel generalizing bs off line acc with
  | zero => rw [decodeUtf8Bytes.go] at h; cases h
  | succ fuel ih =>
    cases bs with
    | nil => rw [decodeUtf8Bytes.go] at h; cases h; simp
    | cons b rest =>
      rw [decodeUtf8Bytes.go] at h
      split at h
      · rename_i hb
        exact encoded_step (ih h) (encode_one hb)
      split at h; case isTrue => cases h
      split at h
      · split at h <;> cases h
      split at h
      · rename_i hi
        split at h
        · cases h
        · rename_i ht
          obtain ⟨rfl, hv⟩ := continuations_ok ht
          obtain ⟨c, _, he, hh⟩ := scalar_bind h
          exact encoded_step (ih hh) (encode_two (by omega) hi hv he)
        · cases h
      split at h
      · rename_i hi
        split at h
        · cases h
        · rename_i ht
          obtain ⟨rfl, hv⟩ := continuations_ok ht
          obtain ⟨c, hmin, he, hh⟩ := scalar_bind h
          exact encoded_step (ih hh) (encode_three (by omega) hi hv hmin he)
        · cases h
      split at h
      · rename_i hi
        split at h
        · cases h
        · rename_i ht
          obtain ⟨rfl, hv⟩ := continuations_ok ht
          obtain ⟨c, hmin, he, hh⟩ := scalar_bind h
          exact encoded_step (ih hh) (encode_four (by omega) hi hv hmin he)
        · cases h
      cases h

theorem encoded_toList (s : String) : encoded s.toList = s.toUTF8.toList := by
  rw [bytes_data]
  change _ = s.toByteArray.data.toList
  rw [← String.utf8Encode_toList, List.utf8Encode, List.toList_data_toByteArray]
  rfl

end Proof

theorem decodeUtf8Bytes_sound {bytes : ByteArray} {text : String}
    (h : decodeUtf8Bytes bytes.toList = .ok text) : text.toUTF8 = bytes := by
  have he := Proof.decode_sound h
  rw [Proof.encoded_toList, Proof.bytes_data] at he
  change text.toUTF8.data.toList = bytes.toList at he
  rw [Proof.bytes_data] at he
  exact ByteArray.ext (Array.toList_inj.mp he)

theorem tokenizeBytes_sound {filename bytes ts} (h : tokenizeBytes filename bytes = .ok ts) :
    ∃ text, text.toUTF8 = bytes ∧ Lexed filename text ts := by
  unfold tokenizeBytes runBytes at h
  cases hd : decodeUtf8Bytes bytes.toList with
  | error _ =>
    rw [hd] at h
    dsimp only at h
    split at h <;> cases h
  | ok text =>
    rw [hd] at h
    dsimp only at h
    split at h
    · rename_i hr; cases h
      exact ⟨text, decodeUtf8Bytes_sound hd, run_sound hr⟩
    · split at h <;> cases h


namespace Proof

theorem continuations_complete {vals : List Nat} (h : ∀ v ∈ vals, 128 ≤ v ∧ v ≤ 191)
    (off line rest) :
    takeUtf8Continuations off line vals.length (vals.map UInt8.ofNat ++ rest) =
      .ok (vals, rest) := by
  induction vals generalizing off with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have htail := ih (fun y hy => h y (List.mem_cons_of_mem x hy)) (off + 1)
    have hv : (UInt8.ofNat x).toNat = x := by rw [UInt8.toNat_ofNat']; omega
    have hh : isUtf8Continuation (UInt8.ofNat x) := by simp [isUtf8Continuation, hv, hx]
    rw [List.length_cons, List.map_cons, List.cons_append, takeUtf8Continuations,
      if_pos hh, htail, hv]

theorem scalar_complete (c : Char) (off line minimum n : Nat)
    (hmin : minimum ≤ c.toNat) (hn : n = c.toNat) :
    decodeUtf8Scalar off line minimum n = .ok c := by
  have h : c.toNat.isValidChar := c.valid
  unfold Nat.isValidChar at h
  subst n
  unfold decodeUtf8Scalar
  rw [if_neg (by omega), if_neg (by simp; omega), if_neg (by omega), Char.ofNat_toNat]

set_option maxHeartbeats 1200000 in
theorem decode_one (c : Char) (fuel rest off line acc) :
    ∃ off' line', decodeUtf8Bytes.go (fuel + 1) (String.utf8EncodeChar c ++ rest) off line acc =
      decodeUtf8Bytes.go fuel rest off' line' (c :: acc) := by
  have hv : c.toNat.isValidChar := c.valid
  unfold Nat.isValidChar at hv
  unfold String.utf8EncodeChar
  rw [show c.val.toNat = c.toNat by rfl]
  dsimp only
  split
  · rename_i h
    have hx : (UInt8.ofNat c.toNat).toNat = c.toNat := by rw [UInt8.toNat_ofNat']; omega
    rw [List.cons_append, List.nil_append, decodeUtf8Bytes.go, hx,
      if_pos h, Char.ofNat_toNat]
    exact ⟨_, _, rfl⟩
  split
  · let vals := [c.toNat % 64 + 128]
    have hcont := continuations_complete (vals := vals) (by simp [vals]; omega) (off+1) line rest
    simp only [vals, List.map_cons, List.map_nil, List.length_cons, List.length_nil,
      List.cons_append, List.nil_append] at hcont
    rw [List.cons_append, decodeUtf8Bytes.go, UInt8.toNat_ofNat', if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    simp only [List.cons_append, List.nil_append]
    rw [hcont]
    dsimp only
    rw [scalar_complete c _ _ _ _ (by omega) (by omega)]
    exact ⟨_, _, rfl⟩
  split
  · let vals := [c.toNat / 64 % 64 + 128, c.toNat % 64 + 128]
    have hcont := continuations_complete (vals := vals) (by simp [vals]; omega) (off+1) line rest
    simp only [vals, List.map_cons, List.map_nil, List.length_cons, List.length_nil,
      List.cons_append, List.nil_append] at hcont
    rw [List.cons_append, decodeUtf8Bytes.go, UInt8.toNat_ofNat', if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    simp only [List.cons_append, List.nil_append]
    rw [hcont]
    dsimp only
    rw [scalar_complete c _ _ _ _ (by omega) (by omega)]
    exact ⟨_, _, rfl⟩
  · let vals := [c.toNat / 4096 % 64 + 128, c.toNat / 64 % 64 + 128, c.toNat % 64 + 128]
    have hcont := continuations_complete (vals := vals) (by simp [vals]; omega) (off+1) line rest
    simp only [vals, List.map_cons, List.map_nil, List.length_cons, List.length_nil,
      List.cons_append, List.nil_append] at hcont
    rw [List.cons_append, decodeUtf8Bytes.go, UInt8.toNat_ofNat', if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_pos (by omega)]
    simp only [List.cons_append, List.nil_append]
    rw [hcont]
    dsimp only
    rw [scalar_complete c _ _ _ _ (by omega) (by omega)]
    exact ⟨_, _, rfl⟩

end Proof

open Proof in
theorem decodeUtf8Bytes_complete (text : String) :
    decodeUtf8Bytes text.toUTF8.toList = .ok text := by
  have hall : ∀ cs : Text, ∀ fuel off line acc, (encoded cs).length < fuel →
      decodeUtf8Bytes.go fuel (encoded cs) off line acc =
        .ok (String.ofList (acc.reverse ++ cs)) := by
    intro cs
    induction cs with
    | nil =>
      intro fuel off line acc hf
      cases fuel with
      | zero => omega
      | succ => simp [encoded, decodeUtf8Bytes.go]
    | cons c cs ih =>
      intro fuel off line acc hf
      cases fuel with
      | zero => omega
      | succ fuel =>
        have hsplit : encoded (c :: cs) = String.utf8EncodeChar c ++ encoded cs := rfl
        rw [hsplit, List.length_append, String.length_utf8EncodeChar] at hf
        obtain ⟨off', line', he⟩ := decode_one c fuel (encoded cs) off line acc
        have hp := c.utf8Size_pos
        rw [hsplit, he, ih fuel off' line' (c :: acc) (by omega)]
        simp
  unfold decodeUtf8Bytes
  rw [← encoded_toList, hall _ _ _ _ _ (Nat.lt_succ_self _)]
  simp

/-- Exact characterization of accepted raw byte sequences by Lean's UTF-8
    encoder. Both canonicality and completeness cover all Unicode scalars. -/
theorem decodeUtf8Bytes_iff {bytes : ByteArray} {text : String} :
    decodeUtf8Bytes bytes.toList = .ok text ↔ text.toUTF8 = bytes := by
  refine ⟨decodeUtf8Bytes_sound, ?_⟩
  rintro rfl; exact decodeUtf8Bytes_complete _

theorem runBytes_utf8 (cfg filename text) :
    runBytes cfg filename (String.toUTF8 text) = run cfg filename text := by
  rw [runBytes, decodeUtf8Bytes_complete]

theorem runBytesLocated_utf8 (cfg filename text) :
    runBytesLocated cfg filename (String.toUTF8 text) = runLocated cfg filename text := by
  rw [runBytesLocated, decodeUtf8Bytes_complete]

theorem tokenizeBytes_utf8 (filename text) :
    tokenizeBytes filename (String.toUTF8 text) = tokenize filename text := by
  unfold tokenizeBytes tokenize
  rw [runBytes_utf8, runBytesLocated_utf8]

theorem tokenizeBytes_iff {filename bytes ts} :
    tokenizeBytes filename bytes = .ok ts ↔
      ∃ text, text.toUTF8 = bytes ∧ tokenize filename text = .ok ts := by
  constructor
  · intro h
    obtain ⟨text, rfl, _⟩ := tokenizeBytes_sound h
    exact ⟨text, rfl, (tokenizeBytes_utf8 _ _).symm.trans h⟩
  · rintro ⟨text, rfl, h⟩
    exact (tokenizeBytes_utf8 _ _).trans h

end LCC.Cparser.Lexer
