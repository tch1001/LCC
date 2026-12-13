/-
  Partial correctness in Lean's state-passing model of IO. We need no
  representation of the world, and make no assumptions about primitives
  that acquire an external input or perform an observable effect.
-/

namespace LCC.Driver

/-- Every normal return of the given IO action satisfies `post`. Both
    worlds are arbitrary. An exception makes no promise of a value. -/
def Returns (action : IO α) (post : α → Prop) : Prop :=
  ∀ w x w', action w = .ok x w' → post x

namespace Returns

variable {α β : Type} {x : α} {y : β} {action : IO α} {next : α → IO β}
  {p q : α → Prop} {r : β → Prop}

theorem mono (h : Returns action p) (f : ∀ a, p a → q a) :
    Returns action q := fun w a t hr => f a (h w a t hr)

theorem pure (h : p x) : Returns (Pure.pure x) p := by
  intro w a t hr
  cases hr
  exact h

theorem fails (e : IO.Error) : Returns (throw e) p := by
  intro w a t hr
  contradiction

theorem bind (h : Returns action p) (k : ∀ a, p a → Returns (next a) r) :
    Returns (action >>= next) r := by
  intro w b t hr
  change EST.bind action next w = _ at hr
  unfold EST.bind at hr
  cases he : action w with
  | error e s => rw [he] at hr; contradiction
  | ok a s =>
    rw [he] at hr
    exact k a (h w a s he) s b t hr

/-- Useful when the value returned by a clock, logger or file handle is
    unconstrained. The continuation must work for every possible value. -/
theorem after (k : ∀ a, Returns (next a) r) :
    Returns (action >>= next) r :=
  bind (p := fun _ => True) (fun _ _ _ _ => trivial) (fun a _ => k a)

theorem recover {handler : IO.Error → IO α} (h : Returns action p)
    (k : ∀ e, Returns (handler e) p) : Returns (tryCatch action handler) p := by
  intro w a t hr
  change EST.tryCatch action handler w = _ at hr
  unfold EST.tryCatch at hr
  cases he : action w with
  | error e s =>
    rw [he] at hr
    exact k e _ a t hr
  | ok b s =>
    rw [he] at hr
    cases hr
    exact h w _ _ he

end Returns

/-- Exact agreement on normal returns, including any compiler-level
    failure carried as an ordinary value. -/
abbrev Yields (action : IO α) (x : α) : Prop := Returns action (· = x)

namespace Yields

theorem pure (x : α) : Yields (Pure.pure x) x := Returns.pure rfl

theorem bind {action : IO α} {next : α → IO β} {x : α} {y : β}
    (h : Yields action x) (k : Yields (next x) y) :
    Yields (action >>= next) y :=
  Returns.bind h (by rintro _ rfl; exact k)

end Yields
end LCC.Driver
