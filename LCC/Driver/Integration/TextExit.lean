/-
  Texts that call `exit` or `abort`.

  The model `Exit.console` gives the two functions a mark among the events and
  lets them return, so that such a text has a value and the theorems of
  `ObjectWriter.lean` and `WriterImage.lean` hold for it as for every `Writer`.
  They are then about C libraries whose `exit` returns, as CompCert's
  semantics is. `Answers.until` is the part that holds with a real one: the
  bytes follow the same addresses and events up to their first entry of the
  function, whatever it does there.

  Not shown here: which status the function gets at that entry, and that the
  events up to it are exactly those before the mark. Both need the relation
  between the Asm and the machine at a call, which `Answers` does not show.
-/
import LCC.Driver.Integration.WriterImage
import LCC.Cparser.ObjectExit

namespace LCC.Integration

open Cparser Cparser.CSemantics.Objects Cfrontend.C2CProof.Objects

theorem strings_fail (name : String) (sg : Signature) (as : List Arg) (h : special name) :
    Strings.console name sg as = .fail := by
  unfold Strings.console Strings.writer
  split <;> first | exact absurd h (by decide) | skip
  unfold Library.writer Console.library
  split <;> first | rfl | exact absurd h (by decide)

theorem exits_types (name : String) (sg sg' : Signature) (as : List Arg)
    (hn : special name = false) (hr : sg.sig_res = sg'.sig_res) :
    Exit.console name sg as = Exit.console name sg' as := by
  unfold Exit.console Exit.writer
  split
  · rfl
  · split
    · rfl
    · exact strings_types name sg sg' as hn hr

theorem plain_exits : Plain Exit.console.model := plain_writer exits_types

theorem honest_exits : HonestModel Exit.console.model := by
  refine honest_of_fail fun name sg as h => ?_
  unfold Exit.console Exit.writer
  split
  · rename_i hn
    subst hn
    exact absurd h (by decide)
  · split
    · rename_i hn
      subst hn
      exact absurd h (by decide)
    · exact strings_fail name sg as h

theorem reads_types (name : String) (sg sg' : Signature) (as : List Arg)
    (hn : special name = false) (hr : sg.sig_res = sg'.sig_res) :
    Exit.reads name sg as = Exit.reads name sg' as := by
  unfold Exit.reads Exit.library
  split
  · rfl
  · split
    · rfl
    · exact console_types name sg sg' as hn hr

theorem plain_reads : Plain Exit.reads.model := plain_library reads_types

theorem honest_reads : Honest Exit.reads := by
  refine .of_fail fun name sg as h => ?_
  unfold Exit.reads Exit.library
  split
  · rename_i hn
    subst hn
    exact absurd h (by decide)
  · split
    · rename_i hn
      subst hn
      exact absurd h (by decide)
    · unfold Console.library
      split <;> first | rfl | exact absurd h (by decide)

end LCC.Integration

namespace LCC.Binary.Calls

open Asm

/-- The machine is at the entry of the external function `name`. -/
def Parts.Entry (L : Parts) (bias : Nat) (name : String) (s : State) : Prop :=
  ∃ a sg, L.gate a name sg ∧ s.rip = BitVec.ofNat 64 (bias + a)

/-- A run up to a state where `P` holds at the entry of an external function:
    a first part of the addresses and of the events. -/
def Reaches (gate : Word → Prop) (stop P : State → Prop) (choices : Nat → Choice) (s : State)
    (pcs : List Word) (tr : Trace) : Prop :=
  ∃ xs ys t₁ t₂ u, pcs = xs ++ ys ∧ tr = t₁ ** t₂ ∧ Moves gate stop choices s xs t₁ u ∧ ¬ stop u ∧ gate u.rip ∧ P u

variable {gate : Word → Prop} {stop P : State → Prop}

/-- Two environments that differ only in what a function does when it is
    entered in a state of `P`. -/
def Akin (P : State → Prop) (choices choices' : Nat → Choice) : Prop :=
  ∀ i, (choices i).flags = (choices' i).flags ∧ ∀ s, ¬ P s → (choices i).call s = (choices' i).call s

theorem Akin.next {choices choices' : Nat → Choice} (h : Akin P choices choices') :
    Akin P (fun i => choices (i+1)) (fun i => choices' (i+1)) := fun i => h (i+1)

theorem Reaches.step {choices : Nat → Choice} {s t : State} {pcs tr} (go : ¬ stop s) (here : ¬ gate s.rip)
    (one : step (choices 0).flags s = some t) (h : Reaches gate stop P (fun i => choices (i+1)) t pcs tr) :
    Reaches gate stop P choices s (s.rip :: pcs) tr := by
  obtain ⟨xs, ys, t₁, t₂, u, rfl, rfl, moves, on, at_, p⟩ := h
  exact ⟨s.rip :: xs, ys, t₁, t₂, u, rfl, rfl, .step go here one moves, on, at_, p⟩

theorem Reaches.call {choices : Nat → Choice} {s : State} {pcs tr} (go : ¬ stop s) (here : gate s.rip)
    (h : Reaches gate stop P (fun i => choices (i+1)) ((choices 0).call s).1 pcs tr) :
    Reaches gate stop P choices s (s.rip :: pcs) (((choices 0).call s).2 ** tr) := by
  obtain ⟨xs, ys, t₁, t₂, u, rfl, rfl, moves, on, at_, p⟩ := h
  exact ⟨s.rip :: xs, ys, _, t₂, u, rfl, (Eapp_assoc ..).symm, .call go here moves, on, at_, p⟩

/-- A run to the end in one environment is one in the other, or the other
    one reaches a state of `P` at an entry on the same way. -/
theorem Exec.until {choices choices' : Nat → Choice} {s pcs tr t} (h : Exec gate stop choices' s pcs tr t) :
    Akin P choices choices' → Exec gate stop choices s pcs tr t ∨ Reaches gate stop P choices s pcs tr := by
  induction h generalizing choices with
  | done h => exact fun _ => .inl (.done h)
  | step go here one _ ih =>
    intro same
    rw [← (same 0).1] at one
    rcases ih same.next with all | part
    · exact .inl (.step go here one all)
    · exact .inr (part.step go here one)
  | @call choices' s pcs tr u go here _ ih =>
    intro same
    by_cases p : P s
    · exact .inr ⟨[], _, E0, _, s, rfl, rfl, .nil, go, here, p⟩
    · rw [← (same 0).2 s p]
      have rest := ih (choices := fun i => choices (i+1)) same.next
      rw [← (same 0).2 s p] at rest
      rcases rest with all | part
      · exact .inl (.call go here all)
      · exact .inr (part.call go here)

/-- The same for a run that has not ended. -/
theorem Moves.until {choices choices' : Nat → Choice} {s pcs tr t} (h : Moves gate stop choices' s pcs tr t) :
    Akin P choices choices' → Moves gate stop choices s pcs tr t ∨ Reaches gate stop P choices s pcs tr := by
  induction h generalizing choices with
  | nil => exact fun _ => .inl .nil
  | step go here one _ ih =>
    intro same
    rw [← (same 0).1] at one
    rcases ih same.next with all | part
    · exact .inl (.step go here one all)
    · exact .inr (part.step go here one)
  | @call choices' s pcs tr u go here _ ih =>
    intro same
    by_cases p : P s
    · exact .inr ⟨[], _, E0, _, s, rfl, rfl, .nil, go, here, p⟩
    · rw [← (same 0).2 s p]
      have rest := ih (choices := fun i => choices (i+1)) same.next
      rw [← (same 0).2 s p] at rest
      rcases rest with all | part
      · exact .inl (.call go here all)
      · exact .inr (part.call go here)

theorem Reaches.append {choices : Nat → Choice} {s xs tr t ys tr'} (a : Moves gate stop choices s xs tr t)
    (b : Reaches gate stop P (fun i => choices (i + xs.length)) t ys tr') :
    Reaches gate stop P choices s (xs ++ ys) (tr ** tr') := by
  obtain ⟨us, vs, t₁, t₂, u, rfl, rfl, moves, on, at_, p⟩ := b
  exact ⟨xs ++ us, vs, tr ** t₁, t₂, u, (List.append_assoc ..).symm, (Eapp_assoc ..).symm, a.append moves, on, at_, p⟩

/-- **With a function that does not return.** Let every external function
    obey the contract except `name`: at every state that is not an entry of
    `name`, the environment does what some functions that obey do. Then the
    bytes return the result with the events, as `Answers` says, or `malloc`
    gave a null pointer, or they run along a first part of the addresses, with
    a first part of the events, to an entry of `name`. Nothing is asked of the
    environment there, and nothing is said of what follows. -/
theorem Answers.until {F : Service} {L : Parts} {depth : Nat} {pcs : List Nat} {tr : Trace} {n : Int32}
    (h : Answers F L depth pcs tr n) (name : String) {bias : Nat} {s : State} (caller : Caller L bias depth s)
    {D : Domain} (fits : D.Fits L bias depth s) {choices : Nat → Choice}
    (obeys : ∀ i, ∃ call, Obeys F L D bias depth s call ∧ ∀ u, ¬ L.Entry bias name u → (choices i).call u = call u) :
    (∃ t, Exec (L.Gate bias) (Popped s) choices s (loaded bias pcs) tr t ∧
        Returned (fun a => L.Owned bias a ∨ D.owns a) n depth s t) ∨
      Starved L bias (Popped s) choices s (loaded bias pcs) tr ∨
      Reaches (L.Gate bias) (Popped s) (L.Entry bias name) choices s (loaded bias pcs) tr := by
  let choices' : Nat → Choice := fun i => ⟨(choices i).flags, Classical.choose (obeys i)⟩
  have same : Akin (L.Entry bias name) choices choices' :=
    fun i => ⟨rfl, (Classical.choose_spec (obeys i)).2⟩
  rcases h bias s caller D fits choices' fun i => (Classical.choose_spec (obeys i)).1 with ⟨t, run, back⟩ | starved
  · rcases run.until same with all | part
    · exact .inl ⟨t, all, back⟩
    · exact .inr (.inr part)
  · obtain ⟨xs, ys, t₁, t₂, u, eq, rfl, moves, on, entry, null⟩ := starved
    rcases moves.until same with all | part
    · by_cases p : L.Entry bias name u
      · obtain ⟨a, sg, hg, hr⟩ := entry
        exact .inr (.inr ⟨xs, ys, t₁, t₂, u, eq, rfl, all, on, ⟨a, "malloc", sg, hg, hr⟩, p⟩)
      · refine .inr (.inl ⟨xs, ys, t₁, t₂, u, eq, rfl, all, on, entry, ?_⟩)
        rw [(same xs.length).2 u p]
        exact null
    · rw [eq]
      have more : Reaches (L.Gate bias) (Popped s) (L.Entry bias name) choices s (xs ++ ys) (t₁ ** t₂) := by
        obtain ⟨us, vs, a₁, a₂, v, rfl, rfl, mv, on', at_, p⟩ := part
        exact ⟨us, vs ++ ys, a₁, a₂ ** t₂, v, List.append_assoc .., Eapp_assoc .., mv, on', at_, p⟩
      exact .inr (.inr more)

end LCC.Binary.Calls

namespace LCC.Integration.Source

open Cparser
open CSemantics.Objects (Exit.console Exit.reads)
open Binary.Calls (Image Image.parts Answers)
open AsmexpandProof.Open (meaning)

variable {opts : Pipeline.Options} {env : Preprocess.Env} {name source candidate : String} {exe : ByteArray}
  {i : Image} {t : Trace} {r : Int32} {temps : Bool}

/-- From the raw text to the bytes of a linked image without a run, for a
    text that has a value when `exit` and `abort` make a mark and return and
    that calls no function which writes. As the next theorem. -/
theorem translateImageRaw_exits
    (h : translateImageRaw opts env name source candidate exe temps = some i)
    (run : Returns (linked Exit.reads.model temps) env name source (r, t)) :
    i.exe = exe ∧ ∃ pcs, Answers (meaning Exit.reads) i.parts stackDepth pcs t r :=
  translateImageRaw_correct h honest_reads plain_reads run

/-- From the raw text to the bytes of a linked image, for a text that has a
    value when `exit` and `abort` make a mark and return. The conclusion is
    about all C libraries that obey the contract of this model. Together with
    `Answers.until` for `exit` and for `abort` it says what the bytes do with
    a library in which these do not return. -/
theorem translateWriterImage_exits {fuel depth : Nat}
    (h : translateWriterImage Exit.console opts env name source candidate exe fuel temps = some (i, depth))
    (run : Returns (linked (Cparser.CSemantics.Objects.heap Exit.console.model) temps) env name source (r, t)) :
    i.exe = exe ∧ ∃ pcs, Answers (.writes Exit.console) i.parts depth pcs t r :=
  translateWriterImage_correct h honest_exits plain_exits run

end LCC.Integration.Source
