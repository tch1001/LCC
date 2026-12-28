/-
  `exit` and `abort` as functions that leave a mark among the events and
  return. This is how CompCert's semantics sees every external function: it
  has no state from which a program does not go on. A real `exit` does not
  return, so of a run under this model only the part up to the first mark is
  about a real run: the events before it, and the status that the mark holds.
  `Trace.ended` cuts a trace there.
-/
import LCC.Cparser.ObjectString

namespace LCC.Cparser.CSemantics.Objects.Exit

/-- `exit` and `abort` in front of the functions of `W`. The mark of `exit`
    holds its argument. Both have no result. -/
def writer (W : Writer) : Writer := fun name sg args =>
  if name = "exit" then
    match args with
    | [.int n] => .done { value := .number .Vundef, output := some (name, [.EVint n]) }
    | _ => .fail
  else if name = "abort" then
    match args with
    | [] => .done { value := .number .Vundef, output := some (name, []) }
    | _ => .fail
  else W name sg args

/-- The functions of `Strings.console` with `exit` and `abort`. -/
def console : Writer := writer Strings.console

theorem natural : console.model.Natural := console.natural

/-- The same in front of functions that do not write, as a `Library`. -/
def library (L : Library) : Library := fun name sg args =>
  if name = "exit" then
    match args with
    | [.int n] => .done { value := .Vundef, output := some (name, [.EVint n]) }
    | _ => .fail
  else if name = "abort" then
    match args with
    | [] => .done { value := .Vundef, output := some (name, []) }
    | _ => .fail
  else L name sg args

/-- `write`, `strlen`, `puts`, `putchar` and `printf` with `exit` and `abort`. -/
def reads : Library := library Console.library

/-- How a run ends: by a return from `main`, by `exit` with a status, or by
    `abort`. -/
inductive End where
  | returned (r : Int32)
  | exited (n : Int32)
  | aborted
  deriving DecidableEq, Repr

/-- What an event says about the end of the run, if it is a mark. -/
def mark : Event → Option End
  | .Event_annot name args =>
      if name = "exit" then
        match args with
        | [.EVint n] => some (.exited n)
        | _ => none
      else if name = "abort" ∧ args = [] then some .aborted
      else none
  | _ => none

/-- The events before the first mark, and the mark. Without one the run ends
    with the result `r` of `main`. -/
def ended (r : Int32) : Trace → Trace × End
  | [] => ([], .returned r)
  | e :: t =>
      match mark e with
      | some x => ([], x)
      | none => (e :: (ended r t).1, (ended r t).2)

/-- The events before the mark are the first events of the run. -/
theorem ended_prefix (r : Int32) (t : Trace) : ∃ u, t = (ended r t).1 ++ u := by
  induction t with
  | nil => exact ⟨[], rfl⟩
  | cons e t ih =>
    obtain ⟨u, hu⟩ := ih
    unfold ended
    split
    · exact ⟨_, rfl⟩
    · exact ⟨u, congrArg _ hu⟩

end LCC.Cparser.CSemantics.Objects.Exit
