/-
  LCC — Lean C Compiler
  Port of CompCert `driver/Timing.ml` (OCaml, unverified in CompCert too).

  CPU-time measurement is represented by Lean's monotonic millisecond clock.
  Timers are explicit state so nested compiler stages can be composed without
  mutable global references.
-/
import LCC.Driver.Clflags

namespace LCC.Timing

open LCC

structure TimingState : Type where
  timers : List (String × Nat) := []
deriving Repr, Inhabited

abbrev TimingM := StateT TimingState IO

private def add_to_timer (name : String) (timeMs : Nat) (timers : List (String × Nat)) :
    List (String × Nat) :=
  match timers with
  | [] => [(name, timeMs)]
  | (name1, time1) :: rest =>
      if name1 == name then (name1, time1 + timeMs) :: rest
      else (name1, time1) :: add_to_timer name timeMs rest

def add_timer (name : String) (timeMs : Nat) : TimingM Unit :=
  modify fun s => { s with timers := add_to_timer name timeMs s.timers }

/-- Time a computation when `option_timings` is enabled. -/
def time (flags : Clflags) (name : String) (fn : α → IO β) (arg : α) : TimingM β := do
  if !flags.option_timings then
    return ← fn arg
  let start ← IO.monoMsNow
  try
    let result ← fn arg
    let stop ← IO.monoMsNow
    add_timer name (stop - start)
    pure result
  catch e =>
    let stop ← IO.monoMsNow
    add_timer name (stop - start)
    throw e

def time2 (flags : Clflags) (name : String) (fn : α → β → IO γ)
    (arg1 : α) (arg2 : β) : TimingM γ :=
  time flags name (fun () => fn arg1 arg2) ()

def time3 (flags : Clflags) (name : String) (fn : α → β → γ → IO δ)
    (arg1 : α) (arg2 : β) (arg3 : γ) : TimingM δ :=
  time flags name (fun () => fn arg1 arg2 arg3) ()

/-- CompCert's `time_coq`; Lean uses the same explicit timer state. -/
def time_coq (flags : Clflags) (name : String) (fn : α → IO β) (arg : α) : TimingM β :=
  time flags name fn arg

private def pad3 (n : Nat) : String :=
  if n < 10 then "00" ++ toString n
  else if n < 100 then "0" ++ toString n
  else toString n

private def formatSeconds (milliseconds : Nat) : String :=
  s!"{milliseconds / 1000}.{pad3 (milliseconds % 1000)}s"

/-- Print accumulated timings in the source-compatible `seconds name` format. -/
def print_timers (flags : Clflags) : TimingM Unit := do
  if flags.option_timings then
    for (name, elapsed) in (← get).timers do
      IO.println s!"{formatSeconds elapsed}  {name}"

def run (action : TimingM α) (state : TimingState := {}) : IO (α × TimingState) :=
  action.run state

end LCC.Timing
