/-
  Variadic retrieval from mixed GP, SIMD and overflow slots. The checked
  executor consumes only the types, images, pointer and evolving memory.
-/
import LCC.Runtime.VarargBytes

namespace LCC.Runtime.X86.Vararg

open Asm

/-- At entry each actual value is supplied in its assigned location.
    All locations are interpreted in one incoming register and memory map. -/
inductive Inputs (a : Areas) (r : regset) (m : Mem) : Position → List Kind → List Val → Prop
  | nil (p : Position) : Inputs a r m p [] []
  | cons {p : Position} {k : Kind} {v : Val} {ks : List Kind} {vs : List Val}
      (head : Incoming a p k r m v) (tail : Inputs a r m (p.advance k.ty) ks vs) :
      Inputs a r m p (k::ks) (v::vs)

/-- Execute retrievals in order. No assumption on the resulting values or
    success is made by this function. A failed retrieval stops the run. -/
def runMany (images : Kind → Image) (i64 : Image) (ap : Val) :
    List Kind → Mem → Option (List Val × Mem)
  | [], m => some ([],m)
  | k::ks, m => do
    let (v,m₁) ← runFetch k (images k) i64 ap m
    let (vs,m₂) ← runMany images i64 ap ks m₁
    return (v::vs,m₂)

theorem runMany_singleton (images : Kind → Image) (i64 : Image) (ap : Val)
    (k : Kind) (v : Val) (m m' : Mem) :
    runMany images i64 ap [k] m = some ([v],m') ↔
      runFetch k (images k) i64 ap m = some (v,m') := by
  simp only [runMany,Option.bind_eq_bind]
  cases runFetch k (images k) i64 ap m with
  | none => simp
  | some x => rcases x with ⟨v',m''⟩; simp

/-- The unknown suffix of the call still contributes to AL. All requested
    arguments are read from the original locations, even after earlier
    retrievals mutate the cursor. Only the 24-byte cursor can change. -/
theorem sequence_correct (images : Kind → Image) (i64 : Image) (rest : List Typ)
    {a : Areas} {r : regset} {m₁ m₂ : Mem} {p : Position} {ks : List Kind} {vs : List Val}
    (hi : Inputs a r m₁ p ks vs) (hc : ∀ k ∈ ks, checkFetch k (images k) i64 = true)
    (hp : p.Valid) (hd : Apart a.ap 24 a.save 176) (hs : a.save.fits 176)
    (hr : ∀ t ∈ slots ((p.consume (ks.map Kind.ty ++ rest)).fp != 0), t.recorded a.save r m₁)
    (hu : Updated a p m₁ m₂) :
    ∃ m₃, runMany images i64 (a.ap.ptr 0) ks m₂ = some (vs,m₃) ∧
      Updated a (p.consume (ks.map Kind.ty)) m₂ m₃ := by
  induction hi generalizing m₂ with
  | nil p => exact ⟨m₂,rfl,hu.1,Mem.unchanged_on_refl _ _⟩
  | @cons p k v ks vs head _ ih =>
    have ha := argument_after_start hp (ks.map Kind.ty ++ rest) head hd hs hr
      (Mem.unchanged_on_refl _ _) hu.2
    obtain ⟨m',hex,hup⟩ := checked_fetch_correct k (images k) i64 (hc _ (.head _)) hp hu.1 v ha
    obtain ⟨m₃,hex',hup'⟩ := ih (fun t h => hc t (.tail _ h)) (hp.advance k.ty) hr
      ⟨hup.1,Mem.unchanged_on_trans hu.2 hup.2⟩
    refine ⟨m₃,?_,hup'.1,Mem.unchanged_on_trans hup.2 hup'.2⟩
    simp only [runMany,hex,Option.bind_eq_bind,Option.bind_some,hex',Option.pure_def]

end LCC.Runtime.X86.Vararg
