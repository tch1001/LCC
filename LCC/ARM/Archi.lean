/- CompCert arm/Archi.v, arm/extractionMachdep.v and driver/Clflags.ml.
   Float policies are supplied separately by the shared target layer. -/
import LCC.Target.Spec

namespace LCC.ARM

def encodingSupported (m : Target.ArmModel) (thumb : Bool) : Bool :=
  match m with
  | .armv6 => !thumb
  | .armv7m => thumb
  | _ => true

/-- Restrict instruction emission to valid combinations of model and mode.
    In particular v6 lacks Thumb2 and v7-M lacks classic ARM instructions. -/
structure Config where
  model : Target.ArmModel
  big_endian : Bool
  abi : Target.ArmAbi
  thumb : Bool
  supported : encodingSupported model thumb = true
  deriving DecidableEq, Repr

namespace Config

def target (c : Config) : Target := .arm c.model c.big_endian c.abi

def ofTarget (t : Target) (mode : Option Bool := none) : Option Config :=
  match t with
  | .arm m b abi =>
    let thumb := mode.getD (m == .armv7m)
    if h : encodingSupported m thumb then some ⟨m, b, abi, thumb, h⟩ else none
  | _ => none

theorem ofTarget_sound {t : Target} {mode : Option Bool} {c : Config}
    (h : ofTarget t mode = some c) :
    c.target = t ∧ c.thumb = mode.getD (c.model == .armv7m) := by
  cases t <;> simp [ofTarget] at h
  obtain ⟨_, rfl⟩ := h
  exact ⟨rfl, rfl⟩

theorem ofTarget_roundtrip (c : Config) : ofTarget c.target (some c.thumb) = some c := by
  simp [ofTarget, target, c.supported]

theorem ofTarget_default (m : Target.ArmModel) (b : Bool) (a : Target.ArmAbi) :
    (ofTarget (.arm m b a)).isSome = true := by cases m <;> rfl

def thumb2_support (c : Config) : Bool := c.model != .armv6

def hardware_idiv (c : Config) : Bool :=
  match c.model with
  | .armv7r | .armv7m => c.thumb
  | _ => false

theorem thumb_requires_thumb2 (c : Config) (h : c.thumb = true) : c.thumb2_support = true := by
  have hs := c.supported
  cases e : c.model <;> simp_all [encodingSupported, thumb2_support]

@[simp] theorem ptr64 (c : Config) : c.target.ptr64 = false := rfl
@[simp] theorem splitlong (c : Config) : c.target.splitlong = true := rfl
@[simp] theorem endian (c : Config) : c.target.big_endian = c.big_endian := rfl
@[simp] theorem align_int64 (c : Config) : c.target.align_int64 = 8 := rfl
@[simp] theorem align_float64 (c : Config) : c.target.align_float64 = 8 := rfl
@[simp] theorem pointerBits (c : Config) : c.target.pointerBits = 32 := rfl

end Config
end LCC.ARM
