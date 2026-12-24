/-
  From C text to the printed assembly for programs that use `malloc`.
  CompCert has `malloc` and `free` as functions on its memory. The typed
  semantics gives them the same meaning, and so does `Heap.semantics` for
  the expanded code. A block from `malloc` stays when the function returns
  that asked for it, so the order proof of the conversion does not ask for
  calls that leave nothing behind.

  `malloc` always succeeds here, as in CompCert. The theorems are about
  the calls of `malloc`, not about the code of the C library.
-/
import LCC.Driver.Integration.ObjectStatic

namespace LCC.Integration

open Cparser Cfrontend Driver.FrontendHook Diagnostics
open Cparser.CSemantics (Objects.allocator)
open C2CProof.Objects (Honest Plain baseAtom AgreesAs Agrees)
open AsmexpandProof (Heap.semantics Heap.Overflows)
open AsmexpandProof.Static (marks staticCheck codeCheck)

variable {opts : Pipeline.Options} {name text : String} {c : Capture}

/-- `compileStaticRaw` for units with `malloc`. The external functions need
    not be local for the transformations, so `a[i] = f()` with a structure
    is not accepted. -/
def compileStaticHeap (opts : Pipeline.Options) (name : String) (c : Capture) (temps : Bool := false) :
    Option (Asm.program × Asm.program × Asm.program) :=
  compileMarked (staticCheck · true) opts name c temps (late := false)

/-- Without a bound on the stack. -/
def compileCodeHeap (opts : Pipeline.Options) (name : String) (c : Capture) (temps : Bool := false) :
    Option (Asm.program × Asm.program × Asm.program) :=
  compileMarked (codeCheck · true) opts name c temps (late := false)

section
variable {temps : Bool} {p' q' q : Asm.program} {L : CSemantics.Objects.Library} {t : Trace} {r : Int32}

/-- `malloc` next to the functions of a library agrees with the external calls
    of the compiler. -/
theorem agrees_allocator (hL : Honest L) : @AgreesAs L.calls (Objects.allocator L.model) ⟨true, false⟩ :=
  letI := L.calls
  AgreesAs.allocator (Agrees.library L hL)

/-- **From the source to the printed Asm, for programs with `malloc`.** `q` is
    the driver's Asm after the expansion, and `q'` the same code with an
    import for each kind of call like `printf("%d", x)`. If the typed
    semantics gives the unit events and a result, these are the only
    behaviour of `q'`, on a stack of fixed size. -/
theorem compileStaticHeap_behaviors (compiled : compileStaticHeap opts name c temps = some (p', q', q))
    (h : Execution opts name text c) (hL : Honest L) (hP : Plain L.model)
    (run : UnitBehaves temps (Objects.allocator L.model) c.typed t r) :
    ∃ p, traceResult opts c.tr = .ok p ∧ expand opts c.tr p = .ok q ∧
      restore (baseAtom c.tr.c2cState c.tr.cAst) (importsOf c.tr) q' = q ∧
      ∀ b, ProgramBehaves (Heap.semantics (AsmexpandProof.Open.meaning L) (marks p') q') b ↔ b = .Terminates t r := by
  letI := L.calls
  obtain ⟨quiet, p, hc, hs', hs, hq, check⟩ := compileMarked_inv compiled
  obtain ⟨hp, _, csem, _⟩ := compileWide_runs h (agrees_allocator hL) (plain_allocator hP) (fun h => by cases h) run hc
  obtain ⟨_, _, hp', _⟩ := compileWide_iff.mp hc
  exact ⟨p, hp, hs, hq, heap_expanded_behaviors quiet hp' check hs' csem⟩

/-- **The same without a bound on the stack**: the typed events and result are
    the only behaviour, or the execution runs out of stack after a part of
    the events. -/
theorem compileCodeHeap_behaviors (compiled : compileCodeHeap opts name c temps = some (p', q', q))
    (h : Execution opts name text c) (hL : Honest L) (hP : Plain L.model)
    (run : UnitBehaves temps (Objects.allocator L.model) c.typed t r) :
    ∃ p, traceResult opts c.tr = .ok p ∧ expand opts c.tr p = .ok q ∧
      restore (baseAtom c.tr.c2cState c.tr.cAst) (importsOf c.tr) q' = q ∧
      ((∀ b, ProgramBehaves (Heap.semantics (AsmexpandProof.Open.meaning L) (marks p') q') b ↔ b = .Terminates t r) ∨
        ∃ t₁ t₂, t = t₁ ++ t₂ ∧ Heap.Overflows (AsmexpandProof.Open.meaning L) (marks p') q' t₁) := by
  letI := L.calls
  obtain ⟨quiet, p, hc, hs', hs, hq, check⟩ := compileMarked_inv compiled
  obtain ⟨hp, _, csem, _⟩ := compileWide_runs h (agrees_allocator hL) (plain_allocator hP) (fun h => by cases h) run hc
  obtain ⟨_, _, hp', _⟩ := compileWide_iff.mp hc
  exact ⟨p, hp, hs, hq, heap_expanded_or_overflows quiet hp' check hs' csem⟩

end

end LCC.Integration
