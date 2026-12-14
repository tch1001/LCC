/-
  Target-dependent storage and Ctypes field offsets. The representation
  projection below is private to layout. No projected type is used as a
  value type, for overload resolution, or to generate instructions.
-/
import LCC.Target.Spec
import LCC.Cfrontend.Ctypes

namespace LCC.Target

def Tptr (t : Target) : Typ := if t.ptr64 then .Tlong else .Tint
def Xsize_t (t : Target) : Xtype := if t.ptr64 then .Xlong else .Xint
def Mptr (t : Target) : MemoryChunk := if t.ptr64 then .Mint64 else .Mint32

def proj_xtype (t : Target) : Xtype → Typ
  | .Xptr => t.Tptr
  | x => LCC.proj_xtype x

def proj_sig_args (t : Target) (s : Signature) : List Typ := s.sig_args.map t.proj_xtype
def proj_sig_res (t : Target) (s : Signature) : Typ := t.proj_xtype s.sig_res

def align_chunk (t : Target) : MemoryChunk → Int
  | .Mint64 => t.align_int64
  | .Mfloat64 => t.align_float64
  | .Many64 => max t.align_int64 t.align_float64
  | c => LCC.align_chunk c

theorem pointer_layout (t : Target) :
    typesize t.Tptr = t.pointerBytes ∧ size_chunk t.Mptr = t.pointerBytes ∧
    t.align_chunk t.Mptr = t.pointerBytes ∧ type_of_chunk t.Mptr = t.Tptr ∧
    chunk_of_type t.Tptr = t.Mptr ∧ t.proj_xtype t.Xsize_t = t.Tptr := by
  cases t <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem align_chunk_size (t : Target) (c : MemoryChunk) :
    0 < t.align_chunk c ∧ t.align_chunk c ∣ size_chunk c := by
  cases t <;> cases c <;> constructor <;>
    first | exact ⟨1, by rfl⟩ | exact ⟨2, by rfl⟩ | simp [align_chunk, LCC.align_chunk, align_int64, align_float64]

theorem built_ast : built.Tptr = LCC.Tptr ∧ built.Mptr = LCC.Mptr ∧
    built.Xsize_t = LCC.Xsize_t ∧ built.proj_xtype = LCC.proj_xtype ∧
    built.align_chunk = LCC.align_chunk := by
  refine ⟨rfl,rfl,rfl,?_,?_⟩ <;> funext x <;> cases x <;> rfl

open Ctypes

def access_mode (t : Target) : type → mode
  | .Tpointer .. => .By_value t.Mptr
  | ty => Ctypes.access_mode ty

def typ_of_type (t : Target) (ty : type) : Typ := t.proj_xtype (argtype_of_type ty)

theorem built_access : built.access_mode = Ctypes.access_mode ∧
    built.typ_of_type = Ctypes.typ_of_type := by
  constructor <;> funext ty <;> cases ty with
  | Tint sz sg _ => cases sz <;> cases sg <;> rfl
  | Tfloat sz _ => cases sz <;> rfl
  | _ => rfl

/-- Direct target-specific equations for the architecture-dependent cases. -/
def typeSize (t : Target) (env : composite_env) : type → Int
  | .Tpointer .. => t.pointerBytes
  | .Tarray ty n _ => t.typeSize env ty * max 0 n
  | ty => Ctypes.sizeof env ty

def typeAlign (t : Target) (env : composite_env) : type → Int
  | .Tlong _ a => align_attr a t.align_int64
  | .Tfloat .F64 a => align_attr a t.align_float64
  | .Tpointer _ a => align_attr a t.pointerBytes
  | .Tarray ty _ a => align_attr a (t.typeAlign env ty)
  | ty => Ctypes.alignof env ty

/-- IA32 adjusts the natural alignment of long long and double. Keep any
    explicit alignas, including requests for a smaller alignment. -/
private def natural (al : Int) (a : attr) : attr :=
  if al = 4 ∧ a.attr_alignas = none then {a with attr_alignas := some 2} else a

private theorem natural_align (a : attr) (al : Int) (h : al = 4 ∨ al = 8) :
    align_attr (natural al a) 8 = align_attr a al := by
  rcases h with rfl | rfl <;> cases ha : a.attr_alignas <;>
    simp [natural, align_attr, ha]

/-- Represent the required storage using ordinary Ctypes descriptors. For
    example a 32-bit pointer has the storage of an unsigned 32-bit integer.
    This projection is used only to reuse the verified aggregate layout. -/
private def storage (t : Target) : type → type
  | .Tpointer elt a =>
      if t.ptr64 then .Tpointer elt a else .Tint .I32 .Unsigned a
  | .Tlong sg a => .Tlong sg (natural t.align_int64 a)
  | .Tfloat .F64 a => .Tfloat .F64 (natural t.align_float64 a)
  | .Tarray ty n a => .Tarray (storage t ty) n a
  | ty => ty

private theorem storage_size (t : Target) (env : composite_env) (ty : type) :
    sizeof env (storage t ty) = t.typeSize env ty := by
  cases ty with
  | Tarray elt n a => simp only [storage, sizeof, typeSize, storage_size t env elt]
  | Tpointer elt a => simp [storage, typeSize, pointerBytes]; cases t.ptr64 <;> rfl
  | Tfloat sz _ => cases sz <;> rfl
  | _ => rfl
termination_by ty

private theorem storage_align (t : Target) (env : composite_env) (ty : type) :
    alignof env (storage t ty) = t.typeAlign env ty := by
  have ha : t.align_int64 = 4 ∨ t.align_int64 = 8 := by cases t <;> first | left; rfl | right; rfl
  cases ty with
  | Tarray elt n a =>
    simp only [storage, alignof, typeAlign, attr_of_type, storage_align t env elt]
  | Tpointer elt a =>
    simp only [storage, typeAlign, pointerBytes]
    cases t.ptr64 <;> simp [alignof, attr_of_type, Archi.ptr64]
  | Tlong sg a =>
    simp only [storage, alignof, typeAlign, attr_of_type]
    exact natural_align a _ ha
  | Tfloat sz a =>
    cases sz with
    | F32 => rfl
    | F64 =>
      simp only [storage, alignof, typeAlign, attr_of_type]
      exact natural_align a _ ha
  | _ => rfl
termination_by ty

theorem typeSize_pos (t : Target) (env : composite_env) (ty : type) :
    0 ≤ t.typeSize env ty := (storage_size t env ty) ▸ sizeof_pos env (storage t ty)

theorem typeAlign_two_p (t : Target) (env : composite_env) (ty : type) :
    ∃ n : Nat, t.typeAlign env ty = (2 : Int) ^ n := by
  rw [← storage_align]
  exact alignof_two_p ..

theorem access_size (t : Target) (env : composite_env) (ty : type) (c : MemoryChunk)
    (h : t.access_mode ty = .By_value c) :
    size_chunk c = t.typeSize env ty ∧ type_of_chunk c = t.typ_of_type ty := by
  cases ty with
  | Tint sz sg _ =>
    cases sz <;> cases sg <;> cases h <;> exact ⟨rfl, rfl⟩
  | Tlong => cases h; exact ⟨rfl, rfl⟩
  | Tfloat sz _ => cases sz <;> cases h <;> exact ⟨rfl, rfl⟩
  | Tpointer => cases h; exact ⟨t.pointer_layout.2.1, t.pointer_layout.2.2.2.1⟩
  | _ => cases h

private def storageMember (t : Target) : member → member
  | .Member_plain id ty => .Member_plain id (storage t ty)
  | m => m

private def storageDef (t : Target) : composite_definition → composite_definition
  | .Composite id su ms a => .Composite id su (ms.map (storageMember t)) a

private theorem member_type (t : Target) (m : member) :
    type_member (storageMember t m) = storage t (type_member m) := by cases m <;> rfl

private theorem field_type_storage (t : Target) (id : Ident) (ms : members) (ty : type)
    (h : field_type id ms = .ok ty) :
    field_type id (ms.map (storageMember t)) = .ok (storage t ty) := by
  induction ms with
  | nil => cases h
  | cons m ms ih =>
    have hn : name_member (storageMember t m) = name_member m := by cases m <;> rfl
    simp only [List.map_cons, field_type, hn, member_type] at h ⊢
    split at h <;> rename_i he
    · cases h; rw [if_pos he]
    · rw [if_neg he]; exact ih h

/-- Environments for distinct targets cannot be exchanged accidentally.
    Retain the original definitions and a certificate for the computed
    storage environment. -/
structure Layout (t : Target) where
  private mk ::
  defs : List composite_definition
  private raw : composite_env
  private checked : build_composite_env (defs.map (storageDef t)) = .ok raw

def layout (t : Target) (defs : List composite_definition) : Res (Layout t) :=
  match h : build_composite_env (defs.map (storageDef t)) with
  | .ok raw => .ok ⟨defs, raw, h⟩
  | .error msg => .error msg

namespace Layout
variable {t : Target} (l : Layout t)

def size (ty : type) : Int := t.typeSize l.raw ty
def alignment (ty : type) : Int := t.typeAlign l.raw ty
def offset (id : Ident) (ms : members) : Res (Int × bitfield) :=
  field_offset l.raw id (ms.map (storageMember t))
def unionOffset (id : Ident) (ms : members) : Res (Int × bitfield) :=
  union_field_offset l.raw id (ms.map (storageMember t))
def width (ty : type) : bitfield → Int
  | .Full => l.size ty * 8
  | .Bits _ _ _ n => n

private theorem width_storage (ty : type) (bf : bitfield) :
    layout_width l.raw (storage t ty) bf = l.width ty bf := by
  cases bf <;> simp [layout_width, bitsizeof, storage_size, width, size]

/-- The range extends to the actual size of the padded, named structure. -/
theorem offset_in_range (tag id : Ident) (ms : members) (a : attr) (ty : type) (ofs : Int)
    (hdef : .Composite tag .Struct ms a ∈ l.defs)
    (hoff : l.offset id ms = .ok (ofs, .Full)) (hty : field_type id ms = .ok ty) :
    0 ≤ ofs ∧ ofs + l.size ty ≤ l.size (.Tstruct tag noattr) ∧ l.alignment ty ∣ ofs := by
  have hf := field_type_storage t id ms ty hty
  obtain ⟨hs, he⟩ := field_offset_in_range _ _ _ _ _ hoff hf
  have ha := field_offset_aligned _ _ _ _ _ hoff hf
  obtain ⟨co, hg, hm, _, hu⟩ := build_composite_env_charact tag .Struct
    (ms.map (storageMember t)) a _ _ l.checked (List.mem_map_of_mem hdef)
  have hc := build_composite_env_consistent _ _ l.checked _ _ hg
  have hp := align_le (sizeof_struct l.raw (ms.map (storageMember t))) co.co_alignof
    (hc.co_consistent_alignof ▸ alignof_composite_pos l.raw co.co_members co.co_attr)
  rw [storage_size] at he
  rw [storage_align] at ha
  refine ⟨hs, ?_, ha⟩
  simp only [size, typeSize, sizeof, hg]
  rw [hc.co_consistent_sizeof, hu, hm]
  exact Int.le_trans he hp

theorem offset_no_overlap (ms : members) (i j : Ident) (x y : Int) (a b : bitfield)
    (u v : type) (hi : l.offset i ms = .ok (x, a)) (hj : l.offset j ms = .ok (y, b))
    (hu : field_type i ms = .ok u) (hv : field_type j ms = .ok v) (hne : i ≠ j) :
    layout_start x a + l.width u a ≤ layout_start y b ∨
    layout_start y b + l.width v b ≤ layout_start x a := by
  rw [← l.width_storage, ← l.width_storage]
  exact field_offset_no_overlap _ _ _ _ _ _ _ _ _ _ hi (field_type_storage t i ms u hu)
    hj (field_type_storage t j ms v hv) hne

theorem unionOffset_in_range (tag id : Ident) (ms : members) (a : attr) (ty : type) (ofs : Int)
    (hdef : .Composite tag .Union ms a ∈ l.defs)
    (hoff : l.unionOffset id ms = .ok (ofs, .Full)) (hty : field_type id ms = .ok ty) :
    ofs = 0 ∧ l.size ty ≤ l.size (.Tunion tag noattr) := by
  obtain ⟨hs, he⟩ := union_field_offset_in_range _ _ _ _ _ hoff
    (field_type_storage t id ms ty hty)
  obtain ⟨co, hg, hm, _, hu⟩ := build_composite_env_charact tag .Union
    (ms.map (storageMember t)) a _ _ l.checked (List.mem_map_of_mem hdef)
  have hc := build_composite_env_consistent _ _ l.checked _ _ hg
  have hp := align_le (sizeof_union l.raw (ms.map (storageMember t))) co.co_alignof
    (hc.co_consistent_alignof ▸ alignof_composite_pos l.raw co.co_members co.co_attr)
  rw [storage_size] at he
  refine ⟨hs, ?_⟩
  simp only [size, typeSize, sizeof, hg]
  rw [hc.co_consistent_sizeof, hu, hm]
  exact Int.le_trans he hp

end Layout

/-- Query both size and alignment, propagating composite-building errors. -/
def measure (t : Target) (defs : List composite_definition) (ty : type) : Res (Int × Int) := do
  let l ← t.layout defs
  return (l.size ty, l.alignment ty)

/-- The existing x86-64 layout is preserved on arbitrary composite inputs. -/
private theorem storage_built (ty : type) : storage built ty = ty := by
  cases ty with
  | Tarray x n a => simp only [storage, storage_built x]
  | Tfloat sz a => cases sz <;> rfl
  | _ => rfl
termination_by ty

private theorem storageDefs_built (defs : List composite_definition) :
    defs.map (storageDef built) = defs := by
  have hm : storageMember built = id := by
    funext m
    cases m <;> simp [storageMember, storage_built]
  have hd : storageDef built = id := by
    funext d
    cases d
    simp [storageDef, hm]
  simp [hd]

theorem measure_built (defs : List composite_definition) (ty : type) :
    built.measure defs ty =
    (do let env ← build_composite_env defs
        return (sizeof env ty, alignof env ty)) := by
  unfold measure layout
  split
  · rename_i env he
    rw [storageDefs_built] at he
    simp only [he, Res.bind_def, Res.bind, Res.pure_def, Layout.size, Layout.alignment]
    rw [← storage_size, ← storage_align, storage_built]
  · rename_i err he
    rw [storageDefs_built] at he
    simp [he]

namespace Layout

variable {t : Target}

/-- Query the already-projected environment. The storage-only member
    types are kept private even for nested aggregate accesses. -/
def complete (l : Layout t) (ty : type) : Bool := complete_type l.raw ty

def memberOffset (l : Layout t) (tag field : Ident) (union : Bool) :
    Res (Int × bitfield) :=
  match PTree.get tag l.raw with
  | none => .error [.MSG (if union then "Undefined union " else "Undefined struct "), .CTX tag]
  | some co =>
    if union then union_field_offset l.raw field co.co_members
    else field_offset l.raw field co.co_members

def copyAlign (l : Layout t) : type → Int
  | .Tlong .. => t.align_int64
  | .Tfloat .F64 _ => t.align_float64
  | .Tpointer .. => t.pointerBytes
  | .Tarray ty .. => l.copyAlign ty
  | ty => alignof_blockcopy l.raw ty

theorem copyAlign_allowed (l : Layout t) (ty : type) :
    let a := l.copyAlign ty
    a = 1 ∨ a = 2 ∨ a = 4 ∨ a = 8 := by
  cases ty with
  | Tarray ty n a => exact copyAlign_allowed l ty
  | Tlong | Tpointer => cases t <;> first | exact .inr (.inr (.inl rfl)) | exact .inr (.inr (.inr rfl))
  | Tfloat sz a =>
    cases sz with
    | F32 => exact .inr (.inr (.inl rfl))
    | F64 => cases t <;> first | exact .inr (.inr (.inl rfl)) | exact .inr (.inr (.inr rfl))
  | _ => exact alignof_blockcopy_1248 _ _
termination_by ty

/-- Only a layout checked at the deployed target can be used by an
    unspecialized Ctypes client. -/
def builtEnv (l : Layout built) : composite_env := l.raw

theorem layout_built {defs : List composite_definition} {env : composite_env}
    (h : build_composite_env defs = .ok env) :
    ∃ l, built.layout defs = .ok l ∧ l.builtEnv = env := by
  unfold layout
  split
  · rename_i raw hr
    rw [storageDefs_built, h] at hr
    cases hr
    exact ⟨_, rfl, rfl⟩
  · rename_i err hr
    rw [storageDefs_built, h] at hr
    contradiction

theorem size_built (l : Layout built) (ty : type) : l.size ty = sizeof l.builtEnv ty := by
  rw [size, ← storage_size, storage_built]
  rfl

theorem alignment_built (l : Layout built) (ty : type) :
    l.alignment ty = alignof l.builtEnv ty := by
  rw [alignment, ← storage_align, storage_built]
  rfl

theorem copyAlign_built (l : Layout built) (ty : type) :
    l.copyAlign ty = alignof_blockcopy l.builtEnv ty := by
  cases ty with
  | Tarray ty n a => exact copyAlign_built l ty
  | Tfloat sz a => cases sz <;> rfl
  | _ => rfl
termination_by ty

/-- Aggregate initialization must use the declared types to cast members
    and the projected layout to place them. Recover the declared members
    by tag, retaining the checked target sizes and alignments. -/
private def tagged (id : Ident) : composite_definition → Bool
  | .Composite key _ _ _ => decide (key = id)

def lookup (l : Layout t) (id : Ident) : Option composite := do
  let co ← PTree.get id l.raw
  let .Composite _ _ ms _ ← l.defs.find? (tagged id)
  return { co with co_members := ms }

theorem lookup_declared (l : Layout t) (id : Ident) (co : composite)
    (h : l.lookup id = some co) :
    .Composite id co.co_su co.co_members co.co_attr ∈ l.defs := by
  unfold lookup at h
  cases hg : PTree.get id l.raw with
  | none => simp [hg] at h
  | some raw =>
    cases hf : l.defs.find? (tagged id) with
    | none => simp [hg,hf] at h
    | some d =>
      obtain ⟨key,su,ms,a⟩ := d
      have he := List.find?_some hf
      simp only [tagged, decide_eq_true_eq] at he
      subst key
      have hd := List.mem_of_find?_eq_some hf
      obtain ⟨c, hc, _, ha, hu⟩ := build_composite_env_charact id su
        (ms.map (storageMember t)) a _ _ l.checked (List.mem_map_of_mem hd)
      rw [hg] at hc
      cases hc
      simp only [hg,hf,Option.bind_eq_bind,Option.bind_some,Option.pure_def] at h
      cases h
      simp only [ha,hu,hd]

theorem lookup_built (l : Layout built) (id : Ident) :
    l.lookup id = PTree.get id l.builtEnv := by
  have hb := l.checked
  rw [storageDefs_built] at hb
  unfold lookup builtEnv
  cases hg : PTree.get id l.raw with
  | none => rfl
  | some co =>
    cases hf : l.defs.find? (tagged id) with
    | none =>
      have hd := build_composite_env_domain _ _ _ _ hb hg
      exact False.elim ((List.find?_eq_none.mp hf _ hd) (by simp [tagged]))
    | some d =>
      obtain ⟨key,su,ms,a⟩ := d
      have he := List.find?_some hf
      simp only [tagged, decide_eq_true_eq] at he
      subst key
      obtain ⟨c,hc,hm,_⟩ := build_composite_env_charact _ _ _ _ _ _ hb
        (List.mem_of_find?_eq_some hf)
      rw [hg] at hc
      cases hc
      rw [← hm]
      rfl

def nextField (l : Layout t) (pos : Int) (m : member) : Int :=
  next_field l.raw pos (storageMember t m)

def layoutField (l : Layout t) (pos : Int) (m : member) : Res (Int × bitfield) :=
  layout_field l.raw pos (storageMember t m)

private theorem storageMember_built (m : member) : storageMember built m = m := by
  cases m <;> simp [storageMember, storage_built]

theorem nextField_built (l : Layout built) (pos : Int) (m : member) :
    l.nextField pos m = next_field l.builtEnv pos m := by
  rw [nextField, storageMember_built]
  rfl

theorem layoutField_built (l : Layout built) (pos : Int) (m : member) :
    l.layoutField pos m = layout_field l.builtEnv pos m := by
  rw [layoutField, storageMember_built]
  rfl

theorem unionOffset_built (l : Layout built) (id : Ident) (ms : members) :
    l.unionOffset id ms = union_field_offset l.builtEnv id ms := by
  have he : storageMember built = _root_.id := funext storageMember_built
  rw [unionOffset, he, List.map_id]
  rfl

theorem nonnegative (l : Layout t) (ty : type) : 0 ≤ l.size ty :=
  typeSize_pos t l.raw ty

end Layout

end LCC.Target
