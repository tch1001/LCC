/-
  LCC — Lean C Compiler
  Ordered emulation of OCaml's `Stdlib.Hashtbl` (`stdlib/hashtbl.ml` of
  OCaml 5.4.0, the compiler the reference `ccomp` binary is built with) and
  of its polymorphic hash `Hashtbl.hash` (`caml_hash` in `runtime/hash.c`).

  `cfrontend/C2C.ml` keeps the string literals of a compilation unit in
  `stringTable : (string, ident) Hashtbl.t` and
  `wstringTable : (int64 list * ikind, ident) Hashtbl.t` (both
  `Hashtbl.create 47`) and emits their global definitions with
  `Hashtbl.fold`.  That order is a function of the hash values of the keys,
  of the bucket count and of the insertion order, so a byte-identical
  assembly output needs this structure rather than `Std.HashMap`.

  Semantics reproduced (non-randomized tables, seed 0):
  * `create n`: `power_2_above 16 n` buckets (`create 47` = 64 buckets);
  * `add`: the new cell goes to the head of bucket
    `hash key land (buckets - 1)`; when `size > 2 * buckets` the array
    doubles and `insert_all_buckets` walks the old buckets in order,
    appending each cell at the tail of its new bucket, so the cells keep
    their newest-first order (OCaml >= 4.07);
  * `replace`: in-place update of the first matching cell, else `add`;
  * `find`: the first matching cell of the bucket (`compare = 0`, here
    `BEq`);
  * `fold`: buckets `0 .. buckets - 1`, each from its head;
  * `clear`: no bindings, same number of buckets; `reset`: back to the
    initial number of buckets.
  * `Hashtbl.hash = seeded_hash_param 10 100 0`: a breadth-first traversal
    of the value (at most 10 "meaningful" leaves, a queue of at most 100
    values) with MurmurHash3's 32-bit mixing steps:
    - an immediate integer `n` mixes its tagged word `2n + 1`
      (`caml_hash_mix_intnat`: high half xor sign xor low half);
    - a string mixes its bytes four at a time (little-endian), then the
      1-3 trailing bytes, then xors in its length;
    - a boxed `int64` (a custom block) mixes `hi xor lo` (`int64_hash`);
    - any other block mixes its clean header `(wosize << 10) | tag`
      without counting as meaningful and enqueues its fields while the
      queue has room;
    the accumulated word goes through `FINAL_MIX` and keeps its low 30 bits.

  Validation: the `#guard`s at the end of this file compare against values
  printed by the OCaml 5.4.0 toplevel (`Hashtbl.hash` of strings, integers,
  boxed `int64`s, lists and pairs; the fold orders of tables filled with
  10, 128, 129, 200 and 300 keys, which cross the resize thresholds;
  `replace`, `clear` and `reset`).  See docs/progress/Wave1205-StringLiterals.md.

  UNVERIFIED GLUE (an emulation of the OCaml runtime for the unverified
  front end); there are no proofs here.
-/

namespace LCC

/-- An OCaml value as `caml_hash` sees it. -/
inductive OCamlValue : Type where
  /-- An immediate (unboxed) integer: `int`, `bool`, `char`, a constant
      constructor, `[]`, `None`, `()`. -/
  | int (n : Int)
  /-- A string (`String_tag` block), as its bytes. -/
  | str (bytes : List UInt8)
  /-- A boxed `int64` (a custom block hashed by `int64_hash`). -/
  | int64 (n : Int)
  /-- An ordinary data block: a tuple, a record, a non-constant constructor
      (`Some x` is `block 0 [x]`, a list cell is `block 0 [head, tail]`). -/
  | block (tag : Nat) (fields : List OCamlValue)
deriving Inhabited

namespace OCamlValue

/-- The bytes of a Lean string as an OCaml string.  The C front end stores
    the bytes of a literal one per `Char` (`Elab` builds `CStr` from
    `Char.ofNat (byte % 256)`), so a character below 256 is one byte; any
    other character contributes its UTF-8 encoding. -/
def stringBytes (s : String) : List UInt8 :=
  s.toList.flatMap fun c =>
    if c.toNat < 256 then [c.toNat.toUInt8] else (String.singleton c).toUTF8.toList

/-- A string. -/
def ofString (s : String) : OCamlValue := .str (stringBytes s)

/-- An OCaml list: `[]` is the immediate `0`, a cell is `block 0 [x, tail]`. -/
def ofList (vs : List OCamlValue) : OCamlValue :=
  vs.foldr (fun v tail => .block 0 [v, tail]) (.int 0)

end OCamlValue

/-- How a key is laid out as an OCaml value, for `Hashtbl.hash`. -/
class OCamlHashable (α : Type) where
  toOCamlValue : α → OCamlValue

export OCamlHashable (toOCamlValue)

instance : OCamlHashable String := ⟨OCamlValue.ofString⟩

instance {α : Type} [OCamlHashable α] : OCamlHashable (List α) :=
  ⟨fun l => OCamlValue.ofList (l.map toOCamlValue)⟩

instance {α β : Type} [OCamlHashable α] [OCamlHashable β] : OCamlHashable (α × β) :=
  ⟨fun p => .block 0 [toOCamlValue p.1, toOCamlValue p.2]⟩

namespace OCamlHash

/-- `ROTL32(x, n)`. -/
@[inline] def rotl32 (x n : UInt32) : UInt32 := (x <<< n) ||| (x >>> (32 - n))

/-- `MIX(h, d)` of `runtime/hash.c` (MurmurHash3). -/
def mix (h d : UInt32) : UInt32 :=
  let d := d * 0xcc9e2d51
  let d := rotl32 d 15
  let d := d * 0x1b873593
  let h := h ^^^ d
  let h := rotl32 h 13
  h * 5 + 0xe6546b64

/-- `FINAL_MIX(h)`. -/
def finalMix (h : UInt32) : UInt32 :=
  let h := h ^^^ (h >>> 16)
  let h := h * 0x85ebca6b
  let h := h ^^^ (h >>> 13)
  let h := h * 0xc2b2ae35
  h ^^^ (h >>> 16)

/-- The two's complement 64-bit word of an integer. -/
def word64 (n : Int) : UInt64 := UInt64.ofNat (n % (2 ^ 64 : Int)).toNat

/-- `caml_hash_mix_intnat h v` on a 64-bit platform: mix
    `(v >> 32) ^ (v >> 63) ^ v` truncated to 32 bits, `v` being the native
    word (the tagged representation `2n + 1` of an immediate `n`). -/
def mixIntnat (h : UInt32) (v : Int) : UInt32 :=
  let w := word64 v
  let sign : UInt32 := if v < 0 then 0xFFFFFFFF else 0
  mix h ((w >>> 32).toUInt32 ^^^ sign ^^^ w.toUInt32)

/-- `caml_hash_mix_string`: 32-bit little-endian words, the 1-3 trailing
    bytes, then the length. -/
def mixString (h : UInt32) (bytes : List UInt8) : UInt32 :=
  go h bytes ^^^ UInt32.ofNat bytes.length
where
  go (h : UInt32) : List UInt8 → UInt32
    | b0 :: b1 :: b2 :: b3 :: rest =>
        go (mix h (b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16)
                     ||| (b3.toUInt32 <<< 24))) rest
    | [b0, b1, b2] => mix h (b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16))
    | [b0, b1] => mix h (b0.toUInt32 ||| (b1.toUInt32 <<< 8))
    | [b0] => mix h b0.toUInt32
    | [] => h

/-- `int64_hash` (`runtime/ints.c`): `hi xor lo`. -/
def int64CustomHash (n : Int) : UInt32 :=
  let w := word64 n
  (w >>> 32).toUInt32 ^^^ w.toUInt32

/-- `caml_hash count limit seed obj`: the breadth-first traversal of
    `runtime/hash.c`.  `count` bounds the number of meaningful values
    (immediates, strings, custom blocks), `limit` the size of the queue. -/
def hashParam (count limit : Nat) (seed : UInt32) (obj : OCamlValue) : Nat :=
  let sz := if limit > 256 then 256 else limit
  (finalMix (loop sz (sz + 1) [obj] 1 count seed) &&& 0x3FFFFFFF).toNat
where
  /-- One step per dequeued value.  `fuel` bounds the dequeues (at most `sz`
      values are ever enqueued, except the initial root when `sz = 0`),
      `wr` counts the values enqueued so far
      and `num` the meaningful values still allowed. -/
  loop (sz : Nat) : Nat → List OCamlValue → Nat → Nat → UInt32 → UInt32
    | 0, _, _, _, h => h
    | _ + 1, [], _, _, h => h
    | _ + 1, _, _, 0, h => h
    | fuel + 1, v :: queue, wr, num + 1, h =>
        match v with
        | .int n => loop sz fuel queue wr num (mixIntnat h (2 * n + 1))
        | .str bytes => loop sz fuel queue wr num (mixString h bytes)
        | .int64 n => loop sz fuel queue wr num (mix h (int64CustomHash n))
        | .block tag fields =>
            let h := mix h (UInt32.ofNat ((fields.length <<< 10) ||| tag))
            let taken := fields.take (sz - wr)
            loop sz fuel (queue ++ taken) (wr + taken.length) (num + 1) h

/-- `Hashtbl.hash`. -/
def hash (v : OCamlValue) : Nat := hashParam 10 100 0 v

/-- `Hashtbl.hash` of a string. -/
def hashString (s : String) : Nat := hash (OCamlValue.ofString s)

end OCamlHash

/-- `('a, 'b) Hashtbl.t`: the bucket array (association lists, newest cell
    first), the number of bindings and the bucket count `reset` returns to. -/
structure OCamlHashtbl (α β : Type) : Type where
  initialSize : Nat
  size : Nat
  data : Array (List (α × β))

namespace OCamlHashtbl

variable {α β δ : Type} {m : Type → Type}

/-- `power_2_above x n` (the `Sys.max_array_length` guard can not trigger
    for the sizes in use). -/
def power2Above (x n : Nat) : Nat :=
  go n x
where
  go : Nat → Nat → Nat
    | 0, x => x
    | fuel + 1, x => if x ≥ n then x else go fuel (x * 2)

/-- `Hashtbl.create n` (non-randomized). -/
def create (initialSize : Nat) : OCamlHashtbl α β :=
  let s := power2Above 16 initialSize
  { initialSize := s, size := 0, data := Array.replicate s [] }

instance : Inhabited (OCamlHashtbl α β) := ⟨create 16⟩

/-- `Hashtbl.length`. -/
def length (t : OCamlHashtbl α β) : Nat := t.size

/-- The number of buckets (`Array.length h.data`). -/
def bucketCount (t : OCamlHashtbl α β) : Nat := t.data.size

/-- `key_index`: `hash key land (buckets - 1)`. -/
def keyIndex [OCamlHashable α] (t : OCamlHashtbl α β) (key : α) : Nat :=
  OCamlHash.hash (toOCamlValue key) &&& (t.data.size - 1)

/-- `Hashtbl.clear`: no bindings, the same number of buckets. -/
def clear (t : OCamlHashtbl α β) : OCamlHashtbl α β :=
  if t.size > 0 then { t with size := 0, data := Array.replicate t.data.size [] } else t

/-- `Hashtbl.reset`: back to the initial number of buckets. -/
def reset (t : OCamlHashtbl α β) : OCamlHashtbl α β :=
  if t.data.size = t.initialSize then t.clear
  else { t with size := 0, data := Array.replicate t.initialSize [] }

/-- `resize` with `insert_all_buckets`: double the bucket array; the old
    buckets are walked in order and each cell is appended at the tail of its
    new bucket, which preserves the relative order of the cells. -/
def resize [OCamlHashable α] (t : OCamlHashtbl α β) : OCamlHashtbl α β :=
  let grown : OCamlHashtbl α β := { t with data := Array.replicate (t.data.size * 2) [] }
  t.data.foldl (init := grown) fun acc bucket =>
    bucket.foldl (init := acc) fun acc cell =>
      { acc with data := acc.data.modify (acc.keyIndex cell.1) (· ++ [cell]) }

/-- `Hashtbl.add`: a new cell at the head of its bucket (an older binding of
    the same key is hidden, not replaced), then the resize check
    `size > 2 * buckets`. -/
def add [OCamlHashable α] (t : OCamlHashtbl α β) (key : α) (data : β) :
    OCamlHashtbl α β :=
  let t := { t with data := t.data.modify (t.keyIndex key) ((key, data) :: ·),
                    size := t.size + 1 }
  if t.size > t.data.size * 2 then t.resize else t

/-- `Hashtbl.find_opt`: the first cell of the bucket with this key. -/
def find? [BEq α] [OCamlHashable α] (t : OCamlHashtbl α β) (key : α) : Option β :=
  (t.data.getD (t.keyIndex key) []).lookup key

/-- `Hashtbl.mem`. -/
def mem [BEq α] [OCamlHashable α] (t : OCamlHashtbl α β) (key : α) : Bool :=
  (t.find? key).isSome

private def replaceInBucket [BEq α] (key : α) (data : β) :
    List (α × β) → List (α × β)
  | [] => []
  | cell :: rest =>
      if cell.1 == key then (key, data) :: rest else cell :: replaceInBucket key data rest

/-- `Hashtbl.replace`: update the first cell with this key in place, or
    `add` when there is none. -/
def replace [BEq α] [OCamlHashable α] (t : OCamlHashtbl α β) (key : α) (data : β) :
    OCamlHashtbl α β :=
  let i := t.keyIndex key
  if (t.data.getD i []).any (·.1 == key) then
    { t with data := t.data.modify i (replaceInBucket key data) }
  else t.add key data

private def removeFromBucket [BEq α] (key : α) : List (α × β) → List (α × β)
  | [] => []
  | cell :: rest => if cell.1 == key then rest else cell :: removeFromBucket key rest

/-- `Hashtbl.remove`: drop the first cell with this key (an older binding of
    the same key becomes visible again). -/
def remove [BEq α] [OCamlHashable α] (t : OCamlHashtbl α β) (key : α) :
    OCamlHashtbl α β :=
  let i := t.keyIndex key
  if (t.data.getD i []).any (·.1 == key) then
    { t with data := t.data.modify i (removeFromBucket key), size := t.size - 1 }
  else t

/-- `Hashtbl.fold f t init` in OCaml's order (buckets `0 .. n - 1`, each from
    its head).  `f` takes the accumulator first, as `Std.HashMap.fold` does,
    so that the two folds are interchangeable at call sites. -/
def fold (f : δ → α → β → δ) (init : δ) (t : OCamlHashtbl α β) : δ :=
  t.data.foldl (init := init) fun acc bucket =>
    bucket.foldl (init := acc) fun acc cell => f acc cell.1 cell.2

/-- Monadic `fold`, in the same order. -/
def foldM [Monad m] (f : δ → α → β → m δ) (init : δ) (t : OCamlHashtbl α β) : m δ :=
  t.data.foldlM (init := init) fun acc bucket =>
    bucket.foldlM (init := acc) fun acc cell => f acc cell.1 cell.2

/-- The bindings in `fold` (= `Hashtbl.iter`) order. -/
def toList (t : OCamlHashtbl α β) : List (α × β) :=
  (t.fold (fun acc k v => (k, v) :: acc) []).reverse

/-- `Hashtbl.create initialSize` followed by `Hashtbl.add` of each binding,
    in list order. -/
def ofList [OCamlHashable α] (initialSize : Nat) (bindings : List (α × β)) :
    OCamlHashtbl α β :=
  bindings.foldl (fun t cell => t.add cell.1 cell.2) (create initialSize)

end OCamlHashtbl

/-! ## Ground truth from the OCaml 5.4.0 toplevel

    Every expected value below was printed by `Hashtbl.hash` or by
    `Hashtbl.fold` in the OCaml 5.4.0 toplevel of the switch the reference
    `ccomp` is built with (the independent recheck is recorded in
    docs/progress/Wave1205-StringLiterals.md). -/

#guard OCamlHash.hashString "" = 0
#guard OCamlHash.hashString "a" = 721651713
#guard OCamlHash.hashString "ab" = 856662637
#guard OCamlHash.hashString "abc" = 767105082
#guard OCamlHash.hashString "abcd" = 65890154
#guard OCamlHash.hashString "abcde" = 335633756
#guard OCamlHash.hashString "hello" = 840920576
#guard OCamlHash.hashString "hello, world\n" = 441032603
#guard OCamlHash.hashString "%d\n" = 734951611
#guard OCamlHash.hashString (String.ofList [Char.ofNat 255, Char.ofNat 128]) = 601852519
#guard OCamlHash.hashString "int %d hex %x str %s char %c\n" = 926523602
#guard OCamlHash.hashString "second line\n" = 342719710
#guard OCamlHash.hashString (String.ofList (List.replicate 64 'x')) = 802484173

#guard OCamlHash.hash (.int 0) = 129913994
#guard OCamlHash.hash (.int 1) = 883721435
#guard OCamlHash.hash (.int (-1)) = 911466517
#guard OCamlHash.hash (.int 12345) = 19480355
#guard OCamlHash.hash (.int (2 ^ 30)) = 208076259
#guard OCamlHash.hash (.int (2 ^ 40)) = 268849449
#guard OCamlHash.hash (.int (-(2 ^ 40))) = 190648853
#guard OCamlHash.hash (.int (2 ^ 62 - 1)) = 952257787   -- max_int
#guard OCamlHash.hash (.int (-(2 ^ 62))) = 69827754     -- min_int

#guard OCamlHash.hash (.int64 0) = 1058613066
#guard OCamlHash.hash (.int64 1) = 129913994
#guard OCamlHash.hash (.int64 (-1)) = 1058613066
#guard OCamlHash.hash (.int64 (2 ^ 32)) = 129913994
#guard OCamlHash.hash (.int64 0x123456789abcdef0) = 181395
#guard OCamlHash.hash (.int64 (-(2 ^ 63))) = 952257787  -- Int64.min_int

/-- An `int64 list`. -/
private def i64List (ns : List Int) : OCamlValue := OCamlValue.ofList (ns.map .int64)

private def i64Range (n : Nat) : List Int := (List.range n).map Int.ofNat

#guard OCamlHash.hash (i64List []) = 129913994
#guard OCamlHash.hash (i64List [1]) = 543159235
#guard OCamlHash.hash (i64List [1, 2]) = 910523398
#guard OCamlHash.hash (i64List (i64Range 20)) = 368478124

/- `int64 list * ikind` pairs; `IInt` is the constant constructor 4, `IUShort`
   7 and `ILong` 8.  Lists of nine or more elements saturate the count of
   meaningful values (the pair's constructor plus nine `int64`s). -/
#guard OCamlHash.hash (.block 0 [i64List [], .int 4]) = 423944646
#guard OCamlHash.hash (.block 0 [i64List [72, 105], .int 4]) = 44377031
#guard OCamlHash.hash (.block 0 [i64List [72, 105], .int 7]) = 738498882
#guard OCamlHash.hash (.block 0 [i64List (i64Range 20), .int 8]) = 552450635
#guard OCamlHash.hash (.block 0 [i64List [2 ^ 32, -5, 0x7fffffff], .int 4]) = 174353720
#guard OCamlHash.hash (.block 0 [i64List (i64Range 8), .int 4]) = 343649282
#guard OCamlHash.hash (.block 0 [i64List (i64Range 9), .int 4]) = 160539330
#guard OCamlHash.hash (.block 0 [i64List (i64Range 10), .int 4]) = 160539330
#guard OCamlHash.hash (.block 0 [i64List (i64Range 11), .int 4]) = 160539330
#guard OCamlHash.hash (.block 0 [i64List (i64Range 100), .int 4]) = 160539330

/- The generic instances agree with the explicit layouts. -/
#guard OCamlHash.hash (toOCamlValue ("abc", ["x", "yz"])) =
  OCamlHash.hash (.block 0 [OCamlValue.ofString "abc",
                            OCamlValue.ofList [OCamlValue.ofString "x", OCamlValue.ofString "yz"]])

/-- `Hashtbl.create 47` filled with `"k0" .. "k(n-1)"` (bound to `0 .. n-1`). -/
private def keyTable (n : Nat) : OCamlHashtbl String Nat :=
  (List.range n).foldl (fun t i => t.add s!"k{i}" i) (OCamlHashtbl.create 47)

/-- The values in `Hashtbl.fold` order. -/
private def foldOrder (n : Nat) : List Nat := (keyTable n).toList.map (·.2)

#guard (keyTable 10).bucketCount = 64 ∧ (keyTable 10).length = 10 ∧
  foldOrder 10 = [4,8,5,6,7,2,3,9,1,0]
#guard (keyTable 128).bucketCount = 64 ∧ foldOrder 128 =
  [126,66,114,93,95,55,121,69,63,17,118,117,99,85,44,32,22,12,11,116,53,76,41,115,120,78,62,
   51,50,13,98,97,77,71,40,119,108,103,102,43,96,101,109,18,45,34,113,15,4,91,122,104,52,23,
   20,8,5,68,6,110,74,60,58,27,10,79,94,61,49,25,19,107,54,7,89,39,29,35,33,127,80,106,73,67,
   36,48,2,28,42,56,59,30,81,75,46,123,21,37,3,92,86,57,65,31,9,87,82,24,16,124,1,112,83,105,
   14,125,84,90,72,88,26,70,111,0,100,64,47,38]
#guard (keyTable 129).bucketCount = 128 ∧ foldOrder 129 =
  [66,114,69,17,118,32,22,116,53,76,115,78,50,13,98,97,77,108,103,43,96,101,109,45,113,15,
   104,8,5,68,58,10,79,107,39,29,35,33,67,36,48,2,128,42,56,30,21,3,92,86,57,9,87,24,124,105,
   125,84,72,88,26,70,111,100,64,47,126,93,95,55,121,63,117,99,85,44,12,11,41,120,62,51,71,40,
   119,102,18,34,4,91,122,52,23,20,6,110,74,60,27,94,61,49,25,19,54,7,89,127,80,106,73,28,59,
   81,75,46,123,37,65,31,82,16,1,112,83,14,90,0,38]
#guard (keyTable 200).bucketCount = 128 ∧ foldOrder 200 =
  [66,114,159,69,17,156,118,140,184,163,32,22,116,53,142,76,115,78,50,13,98,97,77,165,108,
   103,43,153,141,96,187,101,195,186,149,109,45,199,129,113,15,174,104,8,5,68,177,154,58,10,
   189,132,79,179,190,167,143,107,39,29,35,33,191,147,67,36,48,2,198,164,128,42,181,138,56,30,
   139,21,3,92,86,57,9,87,24,124,105,182,125,84,72,88,26,70,111,136,169,148,100,64,47,185,170,
   158,126,173,145,93,95,55,121,63,197,117,99,85,44,137,155,12,11,192,41,120,62,51,196,71,40,
   157,119,102,183,188,178,18,34,4,91,171,122,52,23,20,150,6,151,110,74,60,27,168,94,61,49,25,
   194,19,54,7,193,89,127,80,106,73,176,161,135,133,28,162,146,144,59,160,81,75,166,46,175,123,
   152,37,130,65,31,134,82,16,131,1,112,83,14,172,90,180,0,38]
#guard (keyTable 300).bucketCount = 256 ∧ foldOrder 300 =
  [114,249,238,220,69,17,118,211,184,32,22,281,116,290,76,115,207,50,218,252,165,103,43,259,
   153,141,250,96,195,186,113,234,217,174,104,8,5,205,68,264,202,132,79,244,270,213,143,224,2,
   268,181,56,261,139,236,201,257,86,9,87,24,124,291,283,284,182,84,288,88,26,111,169,170,173,
   145,293,95,55,209,121,117,44,155,12,11,192,242,120,51,40,280,157,119,102,183,240,178,200,
   269,299,91,254,171,122,52,23,20,150,292,235,151,110,27,210,232,94,25,286,19,248,54,7,193,
   89,80,106,73,282,176,239,296,274,246,28,162,208,219,81,75,46,123,152,37,297,258,230,130,31,
   260,134,16,112,83,295,14,172,90,180,0,38,287,226,265,66,159,276,156,140,163,273,53,142,78,
   13,98,97,77,285,227,108,203,187,101,149,109,45,199,129,245,15,294,177,154,58,10,189,279,
   278,266,223,179,190,167,107,39,29,35,33,191,147,67,36,267,48,198,164,128,42,138,30,237,21,
   3,92,57,206,222,105,204,125,72,271,233,70,136,148,100,64,47,255,185,253,215,158,126,243,
   275,93,63,197,99,85,137,221,41,62,277,196,71,298,229,216,188,263,251,214,18,228,34,4,247,6,
   74,60,168,231,61,49,194,272,127,161,135,133,146,144,59,160,262,166,175,65,82,131,1,212,289,
   225,241,256]

/-- `add "a" 1; replace "a" 2; replace "b" 3; add "a" 4` (toplevel:
    `[a=4;a=2;b=3] len=3 find_a=4`). -/
private def replaceTable : OCamlHashtbl String Nat :=
  let t : OCamlHashtbl String Nat := OCamlHashtbl.create 47
  (((t.add "a" 1).replace "a" 2).replace "b" 3).add "a" 4

#guard replaceTable.toList = [("a", 4), ("a", 2), ("b", 3)] ∧ replaceTable.length = 3 ∧
  replaceTable.find? "a" = some 4 ∧ replaceTable.find? "b" = some 3 ∧
  replaceTable.find? "c" = none ∧ replaceTable.mem "b"

/- `remove` uncovers the older binding. -/
#guard (replaceTable.remove "a").find? "a" = some 2 ∧ (replaceTable.remove "a").length = 2 ∧
  (replaceTable.remove "c").length = 3

/-- 200 bindings grow the table to 128 buckets; `clear` keeps them, `reset`
    returns to 64 (toplevel: `clear: buckets=128 len=0`, `reset: buckets=64`). -/
private def numberTable : OCamlHashtbl String Nat :=
  (List.range 200).foldl (fun t i => t.add (toString i) i) (OCamlHashtbl.create 47)

#guard numberTable.bucketCount = 128 ∧ numberTable.clear.bucketCount = 128 ∧
  numberTable.clear.length = 0 ∧ numberTable.reset.bucketCount = 64 ∧
  numberTable.reset.length = 0

end LCC
