/-
  LCC — Lean C Compiler
  Port of CompCert `driver/Timing.ml` (OCaml, unverified in CompCert too).

  Timers are kept in an explicit, safely encapsulated reference.  This mirrors
  the lifetime and exception behaviour of OCaml's global `timers` reference
  while letting a driver choose the scope of one timing run.
-/
import Std.Internal.UV.System
import LCC.Driver.Clflags

namespace LCC.Timing

open LCC

structure TimingState : Type where
  timers : List (String × Nat) := []
deriving Repr, Inhabited

abbrev TimingM := ReaderT (IO.Ref TimingState) IO

/-- Read the accumulated timer list, corresponding to dereferencing OCaml's
    module-level `timers` reference. -/
def timers : TimingM (List (String × Nat)) := do
  pure (← (← read).get).timers

private def addToTimers (name : String) (timeMs : Nat) (timers : List (String × Nat)) :
    List (String × Nat) :=
  match timers with
  | [] => [(name, timeMs)]
  | (name1, time1) :: rest =>
      if name1 == name then (name1, time1 + timeMs) :: rest
      else (name1, time1) :: addToTimers name timeMs rest

/-- `Timing.add_to_timer`: accumulate at the first occurrence of `name`, or
    append a new timer so first-use order is retained. -/
def add_to_timer (name : String) (timeMs : Nat) : TimingM Unit := do
  let stateRef ← read
  stateRef.modify fun s => { s with timers := addToTimers name timeMs s.timers }

def add_timer (name : String) (timeMs : Nat) : TimingM Unit :=
  add_to_timer name timeMs

/-- Process CPU time in milliseconds.  Adding user and system time is the
    direct analogue of OCaml's `Sys.time`, unlike a monotonic wall clock. -/
private def cpuTimeMs : IO Nat := do
  let usage ← Std.Internal.UV.System.getrusage
  pure (usage.userTime.toNat + usage.systemTime.toNat)

/-- Time an action already in `TimingM`.  Keeping the timer store in an
    `IO.Ref` is significant here: if `action` throws and a surrounding
    `TimingM` handler catches the exception, the elapsed time remains recorded
    just as mutation of OCaml's global `timers` reference does. -/
def timeM (flags : Clflags) (name : String) (action : TimingM α) : TimingM α := do
  if !flags.option_timings then
    return ← action
  let start ← cpuTimeMs
  try
    let result ← action
    let stop ← cpuTimeMs
    add_to_timer name (stop - start)
    pure result
  catch e =>
    let stop ← cpuTimeMs
    add_to_timer name (stop - start)
    throw e

/-- `Timing.time`: time an ordinary function when `option_timings` is enabled. -/
def time (flags : Clflags) (name : String) (fn : α → β) (arg : α) : TimingM β :=
  timeM flags name (fun _ => pure (fn arg))

def time2 (flags : Clflags) (name : String) (fn : α → β → γ)
    (arg1 : α) (arg2 : β) : TimingM γ :=
  time flags name (fun () => fn arg1 arg2) ()

def time3 (flags : Clflags) (name : String) (fn : α → β → γ → δ)
    (arg1 : α) (arg2 : β) (arg3 : γ) : TimingM δ :=
  time flags name (fun () => fn arg1 arg2 arg3) ()

/-- Effectful counterpart of `time` for Lean functions returning `IO`. -/
def timeIO (flags : Clflags) (name : String) (fn : α → IO β) (arg : α) : TimingM β :=
  timeM flags name (fun _ => fn arg)

def time2IO (flags : Clflags) (name : String) (fn : α → β → IO γ)
    (arg1 : α) (arg2 : β) : TimingM γ :=
  timeIO flags name (fun () => fn arg1 arg2) ()

def time3IO (flags : Clflags) (name : String) (fn : α → β → γ → IO δ)
    (arg1 : α) (arg2 : β) (arg3 : γ) : TimingM δ :=
  timeIO flags name (fun () => fn arg1 arg2 arg3) ()

/-- CompCert's `time_coq`, whose argument is an extracted pure function. -/
def time_coq (flags : Clflags) (name : String) (fn : α → β) (arg : α) : TimingM β :=
  time flags name fn arg

private def pad2 (n : Nat) : String :=
  if n < 10 then "0" ++ toString n
  else toString n

private def formatSeconds (milliseconds : Nat) : String :=
  -- OCaml `Printf`'s `%.2f` uses nearest-even rounding.  Apply that rule to
  -- the exact integral-millisecond reading before splitting off two digits.
  let whole := milliseconds / 10
  let remainder := milliseconds % 10
  let centiseconds :=
    if remainder > 5 || (remainder = 5 && whole % 2 = 1) then whole + 1 else whole
  let number := s!"{centiseconds / 100}.{pad2 (centiseconds % 100)}"
  String.ofList (List.replicate (7 - number.length) ' ') ++ number ++ "s"

/-- Render the lines that `print_timers` writes.  This pure boundary makes the
    `%7.2fs  %s` layout and option gating directly checkable. -/
def render_timers (flags : Clflags) (state : TimingState) : List String :=
  if flags.option_timings then
    state.timers.map fun (name, elapsed) => s!"{formatSeconds elapsed}  {name}"
  else
    []

/-- `Timing.print_timers`: print in OCaml's `%7.2fs  %s\n` format. -/
def print_timers (flags : Clflags) : TimingM Unit := do
  let state ← (← read).get
  for line in render_timers flags state do
    IO.println line

def run (action : TimingM α) (state : TimingState := {}) : IO (α × TimingState) := do
  let stateRef ← IO.mkRef state
  let result ← action.run stateRef
  pure (result, ← stateRef.get)

/-- Run one top-level timing scope and print its timers on both success and
    exceptional exit.  This is the explicit-state counterpart of OCaml's
    `at_exit print_timers` registration. -/
def runAndPrint (flags : Clflags) (action : TimingM α)
    (state : TimingState := {}) : IO (α × TimingState) := do
  let stateRef ← IO.mkRef state
  try
    let result ← action.run stateRef
    pure (result, ← stateRef.get)
  finally
    (print_timers flags).run stateRef

/-! ## Focused executable parity guards -/

#guard addToTimers "Parsing" 6 [("Lexing", 10), ("Parsing", 14)] =
  [("Lexing", 10), ("Parsing", 20)]
#guard addToTimers "Elaboration" 7 [("Lexing", 10), ("Parsing", 20)] =
  [("Lexing", 10), ("Parsing", 20), ("Elaboration", 7)]

#guard formatSeconds 0 = "   0.00s"
#guard formatSeconds 1234 = "   1.23s"
#guard formatSeconds 1235 = "   1.24s"
#guard formatSeconds 1245 = "   1.24s"
#guard formatSeconds 9999995 = "10000.00s"

private def parityState : TimingState :=
  { timers := [("Parsing", 1235), ("Elaboration", 7)] }

#guard render_timers {} parityState = []
#guard render_timers { option_timings := true } parityState =
  ["   1.24s  Parsing", "   0.01s  Elaboration"]

end LCC.Timing
