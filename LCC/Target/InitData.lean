/-
  Construct initializer bytes with the selected endian order and pointer
  size. As in Initializers, the state stores pending data in reverse order.
-/
import LCC.Cfrontend.Initializers
import LCC.Target.Globalenvs

namespace LCC.Target.Initializers

open Ctypes Cop LCC.Initializers

def normalize (t : Target) : List InitData → Int → Res (List InitData)
  | il, depth =>
      if depth ≤ 0 then .ok il
      else
        match il with
        | [] => .error (msg "normalize: empty list")
        | .Init_int8 n :: il => do
            let il' ← normalize t il (depth - 1)
            .ok (.Init_int8 n :: il')
        | .Init_int16 n :: il => do
            let il' ← normalize t il (depth - 2)
            .ok (add_rev_bytes (t.encode_int 2 (I32.unsigned n)) il')
        | .Init_int32 n :: il => do
            let il' ← normalize t il (depth - 4)
            .ok (add_rev_bytes (t.encode_int 4 (I32.unsigned n)) il')
        | .Init_int64 n :: il => do
            let il' ← normalize t il (depth - 8)
            .ok (add_rev_bytes (t.encode_int 8 (I64.unsigned n)) il')
        | .Init_float32 f :: il => do
            let il' ← normalize t il (depth - 4)
            .ok (add_rev_bytes
              (t.encode_int 4 (I32.unsigned (Float32'.to_bits f))) il')
        | .Init_float64 f :: il => do
            let il' ← normalize t il (depth - 8)
            .ok (add_rev_bytes
              (t.encode_int 8 (I64.unsigned (Float.to_bits f))) il')
        | .Init_addrof _ _ :: _ =>
            .error (msg "normalize: Init_addrof")
        | .Init_space n :: il =>
            let n := max 0 n
            if n ≤ depth then do
              let il' ← normalize t il (depth - n)
              .ok (add_zeros n il')
            else
              .ok (add_zeros depth (.Init_space (n - depth) :: il))
termination_by il depth => (il.length, depth.toNat)

def trisection (t : Target) (il : List InitData) (depth sz : Int) :
    Res (List Byte × List Byte × List InitData) := do
  let il₀ ← normalize t il (depth + sz)
  let (bytes₁, il₁) ← decompose il₀ depth
  let (bytes₂, il₂) ← decompose il₁ sz
  .ok (bytes₁, bytes₂, il₂)

def storeData (t : Target) (s : state) (pos : Int) (i : InitData) : Res state := do
  let sz := t.initSize i
  if !(decide (0 ≤ pos) && decide (pos + sz ≤ s.total_size)) then
    Res.assertionFailed
  else if s.curr ≤ pos then
    .ok
      { init := i :: (if s.curr < pos then
          .Init_space (pos - s.curr) :: s.init else s.init)
        curr := pos + sz
        total_size := s.total_size }
  else
    let s' := pad_to s (pos + sz)
    let (bytes₁, _, il₂) ←
      trisection t s'.init (s'.curr - (pos + sz)) sz
    .ok
      { init := add_rev_bytes bytes₁ (i :: il₂)
        curr := s'.curr
        total_size := s'.total_size }

def storeInt (t : Target) (s : state) (pos : Int) (isz : intsize) (n : Int32) :
    Res state :=
  storeData t s pos (init_data_for_carrier isz n)

def loadInt (t : Target) (s : state) (pos : Int) (isz : intsize) : Res Int32 := do
  let chunk := chunk_for_carrier isz
  let sz := size_chunk chunk
  if !(decide (0 ≤ pos) && decide (pos + sz ≤ s.total_size)) then
    Res.assertionFailed
  else
    let s' := pad_to s (pos + sz)
    let (_, bytes₂, _) ← trisection t s'.init (s'.curr - (pos + sz)) sz
    .ok (I32.repr (t.decode_int bytes₂))

def singleData (t : Target) (v : Value t) (ty : Ctypes.type) : Res InitData :=
  match v, ty with
  | .int n, .Tint .I8 _ _
  | .int n, .Tint .IBool _ _ => .ok (.Init_int8 n)
  | .int n, .Tint .I16 _ _ => .ok (.Init_int16 n)
  | .int n, .Tint .I32 _ _ => .ok (.Init_int32 n)
  | .int n, .Tpointer _ _ =>
      if !t.ptr64 then .ok (.Init_int32 n) else Res.assertionFailed
  | .long n, .Tlong _ _ => .ok (.Init_int64 n)
  | .long n, .Tpointer _ _ =>
      if t.ptr64 then .ok (.Init_int64 n) else Res.assertionFailed
  | .single f, .Tfloat .F32 _ => .ok (.Init_float32 f)
  | .float f, .Tfloat .F64 _ => .ok (.Init_float64 f)
  | .ptr id ofs, .Tint .I32 _ _ =>
      if !t.ptr64 then .ok (.Init_addrof id (ofs.setWidth 64)) else Res.assertionFailed
  | .ptr id ofs, .Tlong _ _ =>
      if t.ptr64 then .ok (.Init_addrof id (ofs.setWidth 64)) else Res.assertionFailed
  | .ptr id ofs, .Tpointer _ _ => .ok (.Init_addrof id (ofs.setWidth 64))
  | .undef, _ => .error (msg "undefined operation in initializer")
  | _, _ => .error (msg "type mismatch in initializer")

theorem normalize_built (il : List InitData) (depth : Int) :
    normalize built il depth = LCC.Initializers.normalize il depth := by
  induction il generalizing depth with
  | nil => rw [normalize, LCC.Initializers.normalize]
  | cons i il ih =>
    rw [normalize.eq_def, LCC.Initializers.normalize.eq_def]
    cases i <;> first | rfl | simp only [ih] <;> rfl

theorem trisection_built (il : List InitData) (depth sz : Int) :
    trisection built il depth sz = LCC.Initializers.trisection il depth sz := by
  unfold trisection
  rw [normalize_built]
  rfl

theorem storeData_built (s : state) (pos : Int) (i : InitData) :
    storeData built s pos i = store_data s pos i := by
  simp only [storeData, store_data, initSize_built, trisection_built]

theorem storeInt_built (s : state) (pos : Int) (sz : intsize) (n : Int32) :
    storeInt built s pos sz n = store_int s pos sz n :=
  storeData_built ..

theorem loadInt_built (s : state) (pos : Int) (sz : intsize) :
    loadInt built s pos sz = load_int s pos sz := by
  unfold loadInt
  simp only [trisection_built]
  rfl

theorem singleData_built (v : Value built) (ty : type) :
    singleData built v ty = transl_init_single_data v.toVal ty := by
  cases v <;> cases ty <;> try rfl
  all_goals first | (rename_i sz sg a; cases sz <;> rfl) | (rename_i sz a; cases sz <;> rfl)

theorem singleData_size {t : Target} {v : Value t} {ty : type} {i : InitData}
    (l : Layout t) (h : singleData t v ty = .ok i) : t.initSize i = l.size ty := by
  unfold singleData at h
  split at h <;> first | cases h | split at h <;> cases h
  all_goals first | rfl | simp_all [Layout.size, typeSize, pointerBytes, initSize, Ctypes.sizeof]

theorem storeData_bounds {t : Target} {s s' : state} {pos : Int} {i : InitData}
    (h : storeData t s pos i = .ok s') :
    0 ≤ pos ∧ pos + t.initSize i ≤ s.total_size ∧ s'.total_size = s.total_size := by
  simp only [storeData] at h
  split at h
  · contradiction
  · rename_i hbounds
    simp only [Bool.not_eq_true', Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_false] at hbounds
    split at h
    · cases h
      exact ⟨hbounds.1, hbounds.2, rfl⟩
    · obtain ⟨⟨xs,ys,zs⟩, _, he⟩ := Res.bind_inversion h
      cases he
      refine ⟨hbounds.1, hbounds.2, ?_⟩
      simp only [pad_to]
      split <;> rfl

end LCC.Target.Initializers
