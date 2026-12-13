/-
  Resolve the machine fields in CompCert configuration files and check the
  effective -target after response-file expansion. Separate from the verified
  compiler and independent of filesystem search order.
-/
import LCC.Target.Selection
import LCC.Driver.Configuration

namespace LCC

namespace Configuration

def Config.targetKey (c : Config) : Target.Key :=
  ⟨c.arch, c.model, c.abi, c.system, c.isBigEndian⟩

def Config.target? (c : Config) : Option Target := Target.ofKey? c.targetKey

theorem target_iff {c : Config} {t : Target} : c.target? = some t ↔ c.targetKey = t.key :=
  Target.ofKey_iff.trans eq_comm

/-- The existing driver guard recognizes exactly the built-in specialization.
    This statement makes no assumptions on the other fields, such as host
    command vectors or paths. -/
theorem validateTarget_iff (c : Config) :
    validateTarget c = .ok () ↔ c.target? = some Target.built := by
  rw [target_iff]
  simp [validateTarget, Config.targetKey, Target.built, Target.key, and_assoc]

/-- Reject both an unsupported configuration and an overridden target request.
    The original configuration lookup allows -conf or COMPCERT_CONFIG to take
    precedence over -target. The selected file still has to agree with the
    user's effective name. Custom configuration paths can use -conf directly. -/
def validateRequest (c : Config) (requested : Option String) : Except String Unit :=
  match requested with
  | none => validateTarget c
  | some s =>
    match Target.parse? s with
    | none => .error s!"unknown target '{s}' (use -conf for a custom configuration)"
    | some t =>
      if c.target? = some t then validateTarget c
      else .error s!"target '{s}' does not match the selected configuration"

/-- Successful validation requires both the deployed architecture and
    agreement with any given spelling. This also proves completeness for
    the deployed target and all its aliases. -/
theorem validateRequest_iff (c : Config) (requested : Option String) :
    validateRequest c requested = .ok () ↔
      c.target? = some Target.built ∧ ∀ s ∈ requested, s ∈ Target.built.names := by
  cases requested with
  | none => simp [validateRequest, validateTarget_iff]
  | some s =>
    simp only [validateRequest, Option.mem_def, Option.some.injEq, forall_eq',
      ← Target.parse_iff]
    cases h : Target.parse? s with
    | none => simp
    | some t =>
      by_cases h' : c.target? = some t
      · simp [h', validateTarget_iff]
      · simp only [if_neg h', reduceCtorEq, Option.some.injEq, false_iff]
        rintro ⟨hc, rfl⟩
        contradiction

end Configuration

namespace Target

/-- Text for the standalone capability query. The same built constant
    occurs in the validation theorem. -/
def describe (t : Target) : String :=
  let order := if t.big_endian then "big" else "little"
  let status := if t = built then "compiler enabled" else "model only"
  s!"{t.name}  {t.pointerBits}-bit {order}-endian  ABI {t.key.abi}  {status}"

def listing : String := String.intercalate "\n" (all.map describe)

end Target
end LCC
