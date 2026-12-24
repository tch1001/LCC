/- Translation validation of whole programs down to expanded assembly.

   The source and the expanded program are run on their own semantics. If
   both return the same exit code, that termination is the only behavior of
   each of them. This says nothing about programs that do not terminate
   within the fuel, or that perform external calls. -/
import LCC.ARM.ExpandedRun
import LCC.ARM.LtlBackend

namespace LCC.ARM.ExpandCheck
open LCC.Smallstep

def compile (cfg : Config) (p : LTL.Program) : Res Asm.Program := do
  Asmexpand.expand_program cfg (← LtlBackend.compile cfg p)

/-- `size` is the number of bytes of stack given to the expanded program. -/
def check (cfg : Config) (size : Int) (p : LTL.Program) (fuel : Nat) : Option (Asm.Program × Int32) :=
  match compile cfg p with
  | .error _ => none
  | .ok xp =>
    match LTL.run cfg p fuel, Expanded.run cfg size fuel xp with
    | some n, some n' => if n = n' then some (xp,n) else none
    | _, _ => none

theorem check_correct {cfg : Config} {size : Int} {p : LTL.Program} {fuel : Nat} {xp : Asm.Program}
    {n : Int32} (ext : ExternalCall) (ok : check cfg size p fuel = some (xp,n)) :
    compile cfg p = .ok xp ∧
    (∀ b, ProgramBehaves (LTL.semantics cfg ext p) b ↔ b = .Terminates E0 n) ∧
    (∀ b, ProgramBehaves (Expanded.semantics cfg ext size xp) b ↔ b = .Terminates E0 n) := by
  unfold check at ok
  split at ok <;> try contradiction
  next tr =>
  split at ok <;> try contradiction
  next source target =>
  split at ok <;> try contradiction
  next eq =>
  cases eq
  cases ok
  exact ⟨tr,LTL.run_correct source ext,Expanded.run_correct target⟩

end LCC.ARM.ExpandCheck
