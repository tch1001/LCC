/- Result types of the ARM operations and of memory loads. -/
import LCC.ARM.OpEval
import LCC.ARM.Memory

namespace LCC.ARM

namespace Val

theorem has_subtype {t t' : Typ} {v : Val} (s : subtype t t' = true) (h : v.has_type t) :
    v.has_type t' := by
  cases t <;> cases t' <;> first
    | exact h
    | contradiction
    | (cases v <;> first | trivial | contradiction)

theorem load_result_type (c : MemoryChunk) (v : Val) :
    has_type (load_result c v) (type_of_chunk c) := by
  cases c <;> cases v <;> try trivial
  simp only [load_result, norm_bool]
  split <;> trivial

end Val

theorem Memory.load_type {cfg : Config} {c : MemoryChunk} {m : Mem} {b : Block} {ofs : Int}
    {v : Val} (h : Memory.load cfg c m b ofs = some v) : v.has_type (type_of_chunk c) := by
  unfold Memory.load at h
  split at h <;> try contradiction
  obtain ⟨l, _, rfl⟩ := Option.map_eq_some_iff.mp h
  have frag : ∀ q, Val.has_type (Val.fromTarget cfg (cfg.target.load_result c
      (Target.Value.ofVal _ (proj_value q l)))) (type_of_chunk c) := by
    intro q
    rw [← Val.to_from cfg (Target.Value.ofVal _ _), Val.from_load_result]
    exact Val.load_result_type _ _
  unfold Target.decode_val
  cases proj_bytes l with
  | some bs =>
    cases c <;> try trivial
    simp only [LCC.Val.norm_bool]
    split <;> trivial
  | none => cases c <;> first | trivial | exact frag _

theorem Memory.loadv_type {cfg : Config} {c : MemoryChunk} {m : Mem} {a v : Val}
    (h : Memory.loadv cfg c m a = some v) : v.has_type (type_of_chunk c) := by
  cases a <;> try contradiction
  exact Memory.load_type h

section
open Val
variable {a b : Val}

private theorem shift_type (s : Shift) : (eval_shift s a).has_type .Tint := by
  cases s <;> cases a <;> simp only [eval_shift, shl, shr, shru, Val.ror] <;>
    first | trivial | (split <;> trivial)

private theorem add_type : (add a b).has_type .Tint := by cases a <;> cases b <;> trivial
private theorem sub_type : (sub a b).has_type .Tint := by
  cases a <;> cases b <;> try trivial
  simp only [sub]; split <;> trivial
private theorem mul_type : (mul a b).has_type .Tint := by cases a <;> cases b <;> trivial
private theorem mulhs_type : (mulhs a b).has_type .Tint := by cases a <;> cases b <;> trivial
private theorem mulhu_type : (mulhu a b).has_type .Tint := by cases a <;> cases b <;> trivial
private theorem and_type : (Val.and a b).has_type .Tint := by cases a <;> cases b <;> trivial
private theorem or_type : (Val.or a b).has_type .Tint := by cases a <;> cases b <;> trivial
private theorem xor_type : (Val.xor a b).has_type .Tint := by cases a <;> cases b <;> trivial
private theorem notint_type : (notint a).has_type .Tint := by cases a <;> trivial
private theorem shl_type : (shl a b).has_type .Tint := by
  cases a <;> cases b <;> try trivial
  simp only [shl]; split <;> trivial
private theorem shr_type : (shr a b).has_type .Tint := by
  cases a <;> cases b <;> try trivial
  simp only [shr]; split <;> trivial
private theorem shru_type : (shru a b).has_type .Tint := by
  cases a <;> cases b <;> try trivial
  simp only [shru]; split <;> trivial
private theorem ptr_type {o : Ptrofs} : (a.offset_ptr o).has_type .Tint := by cases a <;> trivial
private theorem sym_type {ge : Symbols} {s : Ident} {o : Ptrofs} :
    (symbol_address ge s o).has_type .Tint := by unfold symbol_address; split <;> trivial

private theorem map_type {A : Type} {o : Option A} {g : A → Val} {t : Typ} {v : Val}
    (h : o.map g = some v) (ty : ∀ a, (g a).has_type t) : v.has_type t := by
  obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp h; exact ty a

theorem type_of_operation_sound (cfg : Config) (ge : Symbols) (sp : Val) (op : Operation)
    (vl : List Val) (vp : ValidPtr) (v : Val) (ne : op ≠ .Omove)
    (h : eval_operation cfg ge sp op vl vp = some v) : v.has_type (type_of_operation op).2 := by
  cases op <;> simp only [type_of_operation, eval_operation] at h ⊢
  case Omove => exact absurd rfl ne
  case Ocmp => cases h; unfold of_optbool; split <;> trivial
  case Osel =>
    split at h <;> cases h
    unfold select; split
    · exact normalize_type _ _
    · trivial
  all_goals
    split at h <;> try contradiction
    first
    | (cases h; first
        | trivial
        | exact add_type | exact sub_type | exact mul_type | exact mulhs_type | exact mulhu_type
        | exact and_type | exact or_type | exact xor_type | exact notint_type
        | exact shl_type | exact shr_type | exact shru_type | exact shift_type _
        | exact ptr_type | exact sym_type)
    | (next x y => cases h; cases x <;> cases y <;> trivial)
    | (next x => cases h; cases x <;> trivial)
    | (next x y =>
        cases x <;> cases y <;> simp only [divs, divu] at h <;> try contradiction
        split at h <;> cases h; trivial)
    | (next x =>
        cases x <;> simp only [shrx] at h <;> try contradiction
        split at h <;> cases h; trivial)
    | (next x => cases x <;> first | contradiction | exact map_type h fun _ => trivial)
    | (next x => cases x <;> first | contradiction | (cases h; trivial))

end
end LCC.ARM
