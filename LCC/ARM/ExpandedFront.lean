/- Any verified translation to RTL on the 32-bit instance, in front of the
   verified lowering from RTL to expanded ARM assembly. -/
import LCC.ARM.ExpandedRtl
import LCC.ARM.Upper.BridgeLink

namespace LCC.ARM.ExpandedFront

open LCC.Smallstep
open Upper (Conf)
open Upper.Bridge (Agree lift)
open Upper.Allocation (RegallocOracle)
open Upper.Pass (SoundTranslation)
open LCC (NList)

variable [Conf] [Expanded.Offsets] [Caller] [RegallocOracle] {S : Type} [Upper.Linker S] {sem : S → Upper.Smallstep.Semantics}
  [Upper.ExternalCalls] {calls : Calls} {f : S → Res ExpandedRtl.Program} {oracle : Linearize.Oracle}
  {size : Int} {p : S} {q : ExpandedRtl.Program} {tp : Asm.Program}

omit [RegallocOracle] in
/-- The translation to RTL, in the common framework. -/
theorem lift_forward (sim : Upper.Smallstep.ForwardSimulation (sem p) (Upper.RTL.semantics q)) :
    ForwardSimulation (lift (sem p)) (ExpandedRtl.semantics q) := by
  refine Upper.Bridge.adapt_forward sim fun id => ?_
  obtain ⟨_, _, _, F⟩ := sim
  refine Eq.trans ?_ (F.fsim_public_preserved id)
  rw [Adapter.public_lookup, ← Upper.Bridge.globalenv_eq]
  exact (Upper.Bridge.same_symbols (Upper.Genv.globalenv q)).pub id

theorem forward (A : Agree calls) (C : calls.Ok)
    (sim : Upper.Smallstep.ForwardSimulation (sem p) (Upper.RTL.semantics q))
    (h : ExpandedRtl.compileWith oracle q = .ok tp)
    (r : ExpandedRtl.Runnable oracle (Events.external_call Conf.cfg calls) q size) :
    ForwardSimulation (lift (sem p))
      (Expanded.semantics Conf.cfg (Events.external_call Conf.cfg calls) size tp) :=
  compose_forward_simulations (lift_forward sim) (ExpandedRtl.compile_forward A C h r)

omit [RegallocOracle] [Upper.ExternalCalls] in
/-- Competing traces are compared by the public symbols, which a forward
    simulation preserves. -/
theorem receptive_target {ext : ExternalCall} (R : Upper.Smallstep.Receptive (sem p))
    (sim : ForwardSimulation (lift (sem p)) (Expanded.semantics Conf.cfg ext size tp)) :
    Backward.Receptive (Adapter.Match (Genv.globalenv tp).toSenv) (lift (sem p)) := by
  refine Upper.Bridge.adapt_receptive R fun id => ?_
  obtain ⟨_, _, _, F⟩ := sim
  exact (Adapter.public_lookup tp id).symm.trans (F.fsim_public_preserved id)

theorem backward (A : Agree calls) (C : calls.Ok) (R : Upper.Smallstep.Receptive (sem p))
    (sim : Upper.Smallstep.ForwardSimulation (sem p) (Upper.RTL.semantics q))
    (h : ExpandedRtl.compileWith oracle q = .ok tp)
    (r : ExpandedRtl.Runnable oracle (Events.external_call Conf.cfg calls) q size) :
    BackwardSimulation (lift (sem p))
      (Expanded.semantics Conf.cfg (Events.external_call Conf.cfg calls) size tp) :=
  have F := forward A C sim h r
  Backward.forward_to_backward_simulation _ _ F (receptive_target R F)
    (Expanded.semantics_determinate (Events.external_ok Conf.cfg C) tp)

/-- A front end followed by the lowering of RTL. The stack is a premise. -/
def compileWith (f : S → Res ExpandedRtl.Program) (oracle : Linearize.Oracle) (p : S) : Res Asm.Program :=
  (f p).bind (ExpandedRtl.compileWith oracle)

/-- The same for complete programs without recursion on a stack of `size`
    bytes. -/
def buildWith (f : S → Res ExpandedRtl.Program) (oracle : Linearize.Oracle) (size : Int) (p : S) :
    Res Asm.Program :=
  (f p).bind (ExpandedRtl.buildWith oracle size)

/-- The conditions on complete programs. -/
def Runnable (f : S → Res ExpandedRtl.Program) (oracle : Linearize.Oracle) (ext : ExternalCall) (p : S)
    (size : Int) : Prop :=
  ∀ q, f p = .ok q → ExpandedRtl.Runnable oracle ext q size

section
variable (sound : SoundTranslation sem Upper.RTL.semantics f)
include sound

theorem compile_forward (A : Agree calls) (C : calls.Ok) (h : compileWith f oracle p = .ok tp)
    (r : Runnable f oracle (Events.external_call Conf.cfg calls) p size) :
    ForwardSimulation (lift (sem p))
      (Expanded.semantics Conf.cfg (Events.external_call Conf.cfg calls) size tp) := by
  obtain ⟨q, hq, h⟩ := Res.bind_inversion h
  exact forward A C (sound.forward hq) h (r q hq)

theorem compile_backward (A : Agree calls) (C : calls.Ok) (R : Upper.Smallstep.Receptive (sem p))
    (h : compileWith f oracle p = .ok tp)
    (r : Runnable f oracle (Events.external_call Conf.cfg calls) p size) :
    BackwardSimulation (lift (sem p))
      (Expanded.semantics Conf.cfg (Events.external_call Conf.cfg calls) size tp) := by
  obtain ⟨q, hq, h⟩ := Res.bind_inversion h
  exact backward A C R (sound.forward hq) h (r q hq)

omit [Upper.ExternalCalls] sound [Upper.Linker S] in
theorem build_inv {ext : ExternalCall} (h : buildWith f oracle size p = .ok tp) :
    compileWith f oracle p = .ok tp ∧ Runnable f oracle ext p size := by
  obtain ⟨q, hq, h⟩ := Res.bind_inversion h
  obtain ⟨a, b⟩ := ExpandedRtl.build_inv (ext := ext) h
  refine ⟨by simp only [compileWith, hq, Res.bind, a], fun q' hq' => ?_⟩
  cases hq.symm.trans hq'
  exact b

theorem build_forward (A : Agree calls) (C : calls.Ok) (h : buildWith f oracle size p = .ok tp) :
    ForwardSimulation (lift (sem p))
      (Expanded.semantics Conf.cfg (Events.external_call Conf.cfg calls) size tp) :=
  compile_forward sound A C (build_inv (ext := Events.external_call Conf.cfg calls) h).1 (build_inv h).2

theorem build_backward (A : Agree calls) (C : calls.Ok) (R : Upper.Smallstep.Receptive (sem p))
    (h : buildWith f oracle size p = .ok tp) :
    BackwardSimulation (lift (sem p))
      (Expanded.semantics Conf.cfg (Events.external_call Conf.cfg calls) size tp) :=
  compile_backward sound A C R (build_inv (ext := Events.external_call Conf.cfg calls) h).1 (build_inv h).2

/-- Safe source programs have exactly the behaviours of their assembly. -/
theorem build_same_behaviors (A : Agree calls) (C : calls.Ok) (R : Upper.Smallstep.Receptive (sem p))
    (h : buildWith f oracle size p = .ok tp)
    (safe : ∀ b, ProgramBehaves (lift (sem p)) b → not_wrong b) (b : ProgramBehavior) :
    ProgramBehaves (lift (sem p)) b ↔
      ProgramBehaves (Expanded.semantics Conf.cfg (Events.external_call Conf.cfg calls) size tp) b :=
  ⟨fun s => forward_simulation_same_safe_behavior (build_forward sound A C h) s (safe b s),
   backward_simulation_same_safe_behavior (build_backward sound A C R h) safe⟩

end

/-! ## Separate compilation -/

theorem compile_units_cons {X Y : Type} {f : X → Res Y} {p : X} {ps : NList X} {ts : NList Y} :
    compile_units f (.ncons p ps) = .ok ts ↔
      ∃ t rest, f p = .ok t ∧ compile_units f ps = .ok rest ∧ ts = .ncons t rest := by
  simp only [compile_units, Res.bind_def, Res.pure_def]
  constructor
  · intro h
    obtain ⟨t, ht, h⟩ := Res.bind_inversion h
    obtain ⟨rest, hr, h⟩ := Res.bind_inversion h
    cases h
    exact ⟨t, rest, ht, hr, rfl⟩
  · rintro ⟨t, rest, ht, hr, rfl⟩
    simp only [ht, hr, Res.bind]

theorem compile_units_base {X Y : Type} {f : X → Res Y} {p : X} {ts : NList Y} :
    compile_units f (.nbase p) = .ok ts ↔ ∃ t, f p = .ok t ∧ ts = .nbase t := by
  simp only [compile_units, Res.bind_def, Res.pure_def]
  constructor
  · intro h
    obtain ⟨t, ht, h⟩ := Res.bind_inversion h
    cases h
    exact ⟨t, ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    simp only [ht, Res.bind]

/-- Units compiled in two phases, with all results of the first at hand. -/
theorem units_bind {X Y Z : Type} {f : X → Res Y} {g : Y → Res Z} {ps : NList X} {ts : NList Z} :
    compile_units (fun p => (f p).bind g) ps = .ok ts ↔
      ∃ ms, compile_units f ps = .ok ms ∧ compile_units g ms = .ok ts := by
  induction ps generalizing ts with
  | nbase p =>
    rw [compile_units_base]
    constructor
    · rintro ⟨t, h, rfl⟩
      obtain ⟨m, hm, ht⟩ := Res.bind_inversion h
      exact ⟨.nbase m, compile_units_base.mpr ⟨m, hm, rfl⟩, compile_units_base.mpr ⟨t, ht, rfl⟩⟩
    · rintro ⟨ms, um, ut⟩
      obtain ⟨m, hm, rfl⟩ := compile_units_base.mp um
      obtain ⟨t, ht, rfl⟩ := compile_units_base.mp ut
      exact ⟨t, (congrArg (Res.bind · g) hm).trans ht, rfl⟩
  | ncons p ps ih =>
    rw [compile_units_cons]
    constructor
    · rintro ⟨t, rest, h, hr, rfl⟩
      obtain ⟨m, hm, ht⟩ := Res.bind_inversion h
      obtain ⟨ms, hms, hts⟩ := ih.mp hr
      exact ⟨.ncons m ms, compile_units_cons.mpr ⟨m, ms, hm, hms, rfl⟩,
        compile_units_cons.mpr ⟨t, rest, ht, hts, rfl⟩⟩
    · rintro ⟨ms, um, ut⟩
      obtain ⟨m, ms, hm, hms, rfl⟩ := compile_units_cons.mp um
      obtain ⟨t, rest, ht, hts, rfl⟩ := compile_units_cons.mp ut
      exact ⟨t, rest, (congrArg (Res.bind · g) hm).trans ht, ih.mpr ⟨ms, hms, hts⟩, rfl⟩

/-- Units translated one by one link to a program that simulates the linked
    source. It need not be the translation of the linked source, because
    Inlining and Unusedglob see one unit only. -/
theorem units_forward (sound : SoundTranslation sem Upper.RTL.semantics f) {ps : NList S}
    {qs : NList ExpandedRtl.Program} (units : compile_units f ps = .ok qs)
    (linked : Upper.link_list ps = some p) :
    ∃ q, LCC.link_list qs = some q ∧
      Upper.Smallstep.ForwardSimulation (sem p) (Upper.RTL.semantics q) := by
  obtain ⟨_, pass, ok⟩ := sound.exists_pass
  obtain ⟨q, lq, h⟩ := pass.link_units ((compile_units_match units).imply fun p q _ _ => ok p q) linked
  exact ⟨q, Upper.Bridge.link_list_eq lq, pass.forward h⟩

/-- Separate compilation. The conditions on complete programs concern the
    linked RTL program. -/
theorem separate_correct (sound : SoundTranslation sem Upper.RTL.semantics f) (A : Agree calls)
    (C : calls.Ok) (R : Upper.Smallstep.Receptive (sem p)) {ps : NList S} {ts : NList Asm.Program}
    (units : compile_units (compileWith f oracle) ps = .ok ts) (linked : Upper.link_list ps = some p)
    (r : ∀ qs q, compile_units f ps = .ok qs → LCC.link_list qs = some q →
      ExpandedRtl.Runnable oracle (Events.external_call Conf.cfg calls) q size) :
    ∃ tp, LCC.link_list ts = some tp ∧
      ForwardSimulation (lift (sem p))
        (Expanded.semantics Conf.cfg (Events.external_call Conf.cfg calls) size tp) ∧
      BackwardSimulation (lift (sem p))
        (Expanded.semantics Conf.cfg (Events.external_call Conf.cfg calls) size tp) := by
  obtain ⟨qs, hqs, hts⟩ := units_bind.mp units
  obtain ⟨q, lq, sim⟩ := units_forward sound hqs linked
  haveI := ExpandedRtl.compile_translation oracle
  obtain ⟨tp, lt, tr⟩ := LCC.link_list_match _ (compile_units_match hts) lq
  exact ⟨tp, lt, forward A C sim tr (r qs q hqs lq), backward A C R sim tr (r qs q hqs lq)⟩

/-- Compile units one by one, link them, and check that the linked program
    is complete and that `size` bytes of stack are enough for it. -/
def buildUnits (f : S → Res ExpandedRtl.Program) (oracle : Linearize.Oracle) (size : Int) (ps : NList S) :
    Res Asm.Program :=
  (compile_units f ps).bind fun qs =>
    match LCC.link_list qs with
    | none => .error [.MSG "The units do not link"]
    | some q => ExpandedRtl.buildWith oracle size q

/-- The checked program is the one the separately compiled units link to. -/
theorem buildUnits_correct (sound : SoundTranslation sem Upper.RTL.semantics f) (A : Agree calls)
    (C : calls.Ok) (R : Upper.Smallstep.Receptive (sem p)) {ps : NList S} {tp : Asm.Program}
    (ok : buildUnits f oracle size ps = .ok tp) (linked : Upper.link_list ps = some p) :
    (∀ ts, compile_units (compileWith f oracle) ps = .ok ts → LCC.link_list ts = some tp) ∧
      ForwardSimulation (lift (sem p))
        (Expanded.semantics Conf.cfg (Events.external_call Conf.cfg calls) size tp) ∧
      BackwardSimulation (lift (sem p))
        (Expanded.semantics Conf.cfg (Events.external_call Conf.cfg calls) size tp) := by
  obtain ⟨qs, hqs, h⟩ := Res.bind_inversion ok
  obtain ⟨q, lq, sim⟩ := units_forward sound hqs linked
  simp only [lq] at h
  obtain ⟨c, r⟩ := ExpandedRtl.build_inv (ext := Events.external_call Conf.cfg calls) h
  refine ⟨fun ts units => ?_, forward A C sim c r, backward A C R sim c r⟩
  obtain ⟨qs', hqs', hts⟩ := units_bind.mp units
  cases hqs.symm.trans hqs'
  haveI := ExpandedRtl.compile_translation oracle
  obtain ⟨tp', lt, tr⟩ := LCC.link_list_match _ (compile_units_match hts) lq
  cases tr.symm.trans c
  exact lt

end LCC.ARM.ExpandedFront
