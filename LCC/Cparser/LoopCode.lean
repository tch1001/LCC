/-
  Block flattening and a common computation tree for finite loop executions.
  Only a block's list spine drops neutral skips. Explicit sequences keep
  their original grouping, as in Unblock.
-/
import LCC.Cparser.LoopEffects

namespace LCC.Cparser.LoopProof
open CSemantics CSemantics.Loops

inductive Code where
  | bad
  | atom (a : Act)
  | stop
  | cont
  | ret (a : Term)
  | seq (x y : Code)
  | branch (a : Term) (t f : Code)
  | wh (a : Term) (b : Code)
  | post (b : Code) (a : Term)
  | loop (i : Act) (a : Term) (j : Act) (b : Code)
  deriving DecidableEq, Repr

def cons (x y : Code) : Code :=
  match x, y with
  | .atom .skip, _ => y
  | _, .atom .skip => x
  | _, _ => .seq x y

mutual

def lower : C.stmt → Code
  | ⟨.Sskip, _⟩ => .atom .skip
  | ⟨.Sdo e, _⟩ => .atom (effect e)
  | ⟨.Sdecl d, _⟩ => .atom (initializer d)
  | ⟨.Sbreak, _⟩ => .stop
  | ⟨.Scontinue, _⟩ => .cont
  | ⟨.Sreturn (some a), _⟩ => .ret (term a)
  | ⟨.Sseq s t, _⟩ => .seq (lower s) (lower t)
  | ⟨.Sblock ss, _⟩ => lowerBlock ss
  | ⟨.Sif a t f, _⟩ => .branch (term a) (lower t) (lower f)
  | ⟨.Swhile a b, _⟩ => .wh (term a) (lower b)
  | ⟨.Sdowhile b a, _⟩ => .post (lower b) (term a)
  | ⟨.Sfor i a j b, _⟩ => .loop (clause i) (term a) (clause j) (lower b)
  | _ => .bad

def lowerBlock : List C.stmt → Code
  | [] => .atom .skip
  | s :: ss => cons (lower s) (lowerBlock ss)

end

/- Reject unsupported control constructs even in untaken branches.
    In particular switches need a separate label-aware normalization. -/
mutual
def source : C.stmt → Bool
  | ⟨.Sskip, _⟩ | ⟨.Sdo _, _⟩ | ⟨.Sdecl _, _⟩ | ⟨.Sbreak, _⟩
  | ⟨.Scontinue, _⟩ | ⟨.Sreturn (some _), _⟩ => true
  | ⟨.Sseq s t, _⟩ | ⟨.Sif _ s t, _⟩ => source s && source t
  | ⟨.Sblock ss, _⟩ => sourceBlock ss
  | ⟨.Swhile _ b, _⟩ | ⟨.Sdowhile b _, _⟩ => source b
  | ⟨.Sfor i _ j b, _⟩ => simple i && simple j && source b
  | _ => false

def sourceBlock : List C.stmt → Bool
  | [] => true
  | s :: ss => source s && sourceBlock ss
end

/-- The target has no blocks or declarations, and each written identifier
    must have a slot already allocated in the function prologue. -/
def target (ids : List Nat) : C.stmt → Bool
  | ⟨.Sskip, _⟩ | ⟨.Sbreak, _⟩ | ⟨.Scontinue, _⟩ | ⟨.Sreturn (some _), _⟩ => true
  | ⟨.Sdo e, _⟩ => (effect e).valid ids
  | ⟨.Sseq s t, _⟩ | ⟨.Sif _ s t, _⟩ => target ids s && target ids t
  | ⟨.Swhile _ b, _⟩ | ⟨.Sdowhile b _, _⟩ => target ids b
  | ⟨.Sfor i _ j b, _⟩ => (clause i).valid ids && (clause j).valid ids && target ids b
  | _ => false

inductive Exit where
  | normal (σ : State)
  | broken (σ : State)
  | continued (σ : State)
  | returned (v : Int32)

def project : Flow → Exit
  | .normal ρ => .normal (read ρ)
  | .broken ρ => .broken (read ρ)
  | .continued ρ => .continued (read ρ)
  | .returned v => .returned v

def Exit.next (o : Exit) (k : State → Option Exit) : Option Exit :=
  match o with
  | .normal σ => k σ
  | x => some x

def Exit.again (o : Exit) (k : State → Option Exit) : Option Exit :=
  match o with
  | .normal σ | .continued σ => k σ
  | .broken σ => some (.normal σ)
  | .returned v => some (.returned v)

/-- Fuel here runs the symbolic tree. Its depth may differ from the
    original block-based execution, so the source proof gives a threshold. -/
def run : Nat → State → Code → Option Exit
  | 0, _, _ => none
  | n + 1, σ, c =>
    match c with
    | .bad => none
    | .atom a => Exit.normal <$> a.exec σ
    | .stop => some (.broken σ)
    | .cont => some (.continued σ)
    | .ret a => Exit.returned <$> a.eval σ
    | .seq x y => do (← run n σ x).next (fun τ => run n τ y)
    | .branch a t f => do if ← a.truth σ then run n σ t else run n σ f
    | .wh a b => do
      if ← a.truth σ then (← run n σ b).again (fun τ => run n τ c)
      else return .normal σ
    | .post b a => do
      (← run n σ b).again fun τ => do
        if ← a.truth τ then run n τ c else return .normal τ
    | .loop i a j b => do
      let τ ← i.exec σ
      if ← a.truth τ then
        (← run n τ b).again fun μ => do
          run n (← j.exec μ) (.loop .skip a j b)
      else return .normal τ

/-- Eventual success at every larger fuel, never success by timeout. -/
def Converges (σ : State) (c : Code) (o : Exit) : Prop :=
  ∃ k, ∀ n ≥ k, run n σ c = some o

namespace Converges
variable {σ : State} {o p : Exit} {x y : Code}

theorem step {k : Nat} (h : ∀ n ≥ k, run (n+1) σ x = some o) : Converges σ x o := by
  refine ⟨k+1, ?_⟩
  rintro (_ | n) hn
  · omega
  exact h n (by omega)

theorem seq (h : Converges σ x o)
    (hy : ∀ τ, o = .normal τ → Converges τ y p)
    (hx : (∀ τ, o ≠ .normal τ) → p = o) : Converges σ (.seq x y) p := by
  obtain ⟨k, hk⟩ := h
  cases o with
  | normal τ =>
    obtain ⟨j, hj⟩ := hy τ rfl
    apply step (k := max k j)
    intro n hn
    rw [run, hk n (by omega)]
    exact hj n (by omega)
  | _ =>
    rw [hx (by simp)]
    apply step (k := k)
    intro n hn
    rw [run, hk n hn]
    rfl

theorem skip (h : Converges σ (.atom .skip) o) : o = .normal σ := by
  obtain ⟨k, hk⟩ := h
  have hs := hk (k+1) (by omega)
  exact (Option.some.inj hs).symm

theorem join (h : Converges σ x o)
    (hy : ∀ τ, o = .normal τ → Converges τ y p)
    (hx : (∀ τ, o ≠ .normal τ) → p = o) : Converges σ (cons x y) p := by
  unfold cons
  split
  · exact hy _ h.skip
  · suffices p = o by rwa [this]
    cases o with
    | normal τ => exact (hy τ rfl).skip
    | _ => exact hx (by simp)
  · exact h.seq hy hx

end Converges
end LCC.Cparser.LoopProof
