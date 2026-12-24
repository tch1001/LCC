/-
  Translation validation of expanded code with external calls. Before the
  expansion the program runs in CompCert's Asm semantics. Its external calls
  must have the effect that the meaning gives them. The expanded program runs
  in `Open.semantics`. The check runs both and compares results and events.
-/
import LCC.X86.AsmexpandProof.Library
import LCC.X86.AsmexpandProof.Fast
import LCC.Common.Determinism

namespace LCC.AsmexpandProof.Open

open Asm Smallstep

/-- Where the meaning is defined, the external calls of the program do what
    it says and do not change the memory. -/
def Meets [ExternalCalls] (F : Meaning) : Prop :=
  ∀ {name : String} {sg : Signature} {vs : List Val} {m : Mem} {v : Val} {t : Trace},
    F name sg vs m = some (v,t) → ∀ ge : Senv.T, external_call (.EF_external name sg) ge vs m t v m

/-- The arguments of a signature, in registers or on the stack. -/
def arguments (rs : regset) (m : Mem) (sg : Signature) : Option (List Val) :=
  (loc_arguments sg).mapM fun
    | .One (.R r) => some (rs (preg_of r))
    | .One (.S .Outgoing ofs ty) =>
        Mem.loadv (chunk_of_type ty) m (Val.offset_ptr (rs (.IR .RSP)) (POfs.repr (Stacklayout.fe_ofs_arg + 4 * ofs)))
    | _ => none

/-- A step before the expansion. -/
def sourceTick (F : Meaning) (ge : genv) : Asm.State → Option (Asm.State × Trace)
  | .State rs m =>
    match entered ge rs with
    | some (name,sg) =>
      match arguments rs m sg with
      | some vs =>
        (F name sg vs m).map fun (v,t) =>
          (.State (Pregmap.set .PC (rs .RA)
            (set_pair (loc_external_result sg) v (undef_caller_save_regs rs))) m,t)
      | none => none
    | none => (AsmexpandProof.tick sourceExec ge (.State rs m)).map fun s => (s,E0)

theorem arguments_sound {rs : regset} {m : Mem} {sg : Signature} {vs : List Val}
    (h : arguments rs m sg = some vs) : extcall_arguments rs m sg vs := by
  unfold arguments at h
  unfold extcall_arguments
  revert h
  generalize loc_arguments sg = ls
  induction ls generalizing vs with
  | nil => intro h; cases h; exact .nil
  | cons l ls ih =>
    intro h
    rw [List.mapM_cons] at h
    obtain ⟨v,hv,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨vs',hvs,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    refine .cons ?_ (ih hvs)
    split at hv
    · cases hv; exact .extcall_arg_one _ _ (.extcall_arg_reg _)
    · exact .extcall_arg_one _ _ (.extcall_arg_stack _ _ _ _ rfl hv)
    · contradiction

theorem sourceTick_sound [ExternalCalls] {F : Meaning} (hF : Meets F) {ge : genv} {s s' : Asm.State}
    {t : Trace} (h : sourceTick F ge s = some (s',t)) : Asm.Step ge s t s' := by
  cases s with
  | State rs m =>
  unfold sourceTick at h
  dsimp only at h
  split at h
  · next name sg he =>
    obtain ⟨b,hp,hf⟩ := entered_iff.mp he
    split at h <;> try contradiction
    next vs hr =>
    obtain ⟨⟨v,t'⟩,hv,h⟩ := Option.map_eq_some_iff.mp h
    cases h
    exact .exec_step_external b _ _ v rs m _ _ m hp hf (arguments_sound hr) (hF hv _) rfl
  · obtain ⟨u,hu,h⟩ := Option.map_eq_some_iff.mp h
    cases h
    exact sourceStep_sound hu

/-! ## Runs -/

/-- The result and the events of a run, after the events of `O` in reverse. -/
def openRun (next : Asm.State → Option (Asm.State × Trace)) (finish : Asm.State → Option Int32) :
    Nat → Trace → Asm.State → Option (Int32 × Trace)
  | 0,O,s => (finish s).map (·,O.reverse)
  | n+1,O,s =>
    match finish s with
    | some r => some (r,O.reverse)
    | none =>
      match next s with
      | some (s',t) => openRun next finish n (t.reverseAux O) (freezeState s')
      | none => none

theorem openRun_sound {next : Asm.State → Option (Asm.State × Trace)} {finish : Asm.State → Option Int32}
    {ge : genv} {R : genv → Asm.State → Trace → Asm.State → Prop}
    (sound : ∀ {s s' t}, next s = some (s',t) → R ge s t s') {r : Int32} {T : Trace} :
    ∀ {n : Nat} {O : Trace} {s : Asm.State}, openRun next finish n O s = some (r,T) →
      ∃ sf t, Star R ge s t sf ∧ finish sf = some r ∧ T = O.reverse ++ t := by
  intro n
  have stop : ∀ {O : Trace} {s : Asm.State} {x : Int32}, finish s = some x → (x,O.reverse) = (r,T) →
      ∃ sf t, Star R ge s t sf ∧ finish sf = some r ∧ T = O.reverse ++ t := by
    intro O s x hx he
    cases he
    exact ⟨s,E0,.refl _,hx,(List.append_nil _).symm⟩
  induction n with
  | zero =>
    intro O s h
    obtain ⟨x,hx,h⟩ := Option.map_eq_some_iff.mp h
    exact stop hx h
  | succ n ih =>
    intro O s h
    rw [openRun] at h
    split at h
    · next x hx => exact stop hx (Option.some.inj h)
    · split at h
      · next s' t hs =>
        rw [freezeState_eq] at h
        obtain ⟨sf,t',hstar,hf,rfl⟩ := ih h
        refine ⟨sf,t ++ t',.step (sound hs) hstar rfl,hf,?_⟩
        rw [List.reverseAux_eq,List.reverse_append,List.reverse_reverse,List.append_assoc]
      · contradiction

/-- Both programs finish within the fuel, with the same result and events. -/
def openCheck (F : Meaning) (fuel : Nat) (p tp : Asm.program) : Bool :=
  match sourceStart p, start tp with
  | some s, some t =>
    match openRun (sourceTick F (Genv.globalenv p)) result fuel [] s,
        openRun (tick F (Genv.globalenv tp)) exitResult fuel [] t with
    | some r, some r' => decide (r = r')
    | _, _ => false
  | _, _ => false

theorem exit_stops {F : Meaning} {ge : genv} {s : Asm.State} {r : Int32}
    (h : exitResult s = some r) : tick F ge s = none := by
  have closed := AsmexpandProof.exit_stops (ge := ge) h
  cases s with
  | State rs m =>
    have hp : rs .PC = Vnullptr := by
      simp only [exitResult] at h
      split at h <;> try contradiction
      split at h <;> try contradiction
      cases result_sound h with
      | final_state_intro _ _ _ hpc _ => exact hpc
    have : entered ge rs = none := by
      unfold entered
      rw [hp]
      simp [Vnullptr,Archi.ptr64]
    unfold tick
    dsimp only
    rw [this]
    dsimp only
    rw [closed]
    rfl

theorem deterministic (F : Meaning) (tp : Asm.program) : SemDeterministic (semantics F tp) := by
  constructor
  · intro _ _ _ _ _ h h'
    have := Option.some.inj ((show tick F _ _ = some _ from h).symm.trans h')
    cases this
    exact ⟨rfl,rfl⟩
  · intro _ _ h h'
    exact Option.some.inj ((show start tp = some _ from h).symm.trans h')
  · intro s _ _ h h'
    exact Option.some.inj ((show exitResult s = some _ from h).symm.trans h')
  · intro _ _ h _ _ hn
    have := (exit_stops h).symm.trans (show tick F _ _ = some _ from hn)
    contradiction

/-- **An accepted pair.** The program before the expansion can terminate
    with some events and a result, and this is the only behaviour of the
    expanded program. -/
theorem openCheck_behaviors [ExternalCalls] {F : Meaning} (hF : Meets F) {fuel : Nat} {p tp : Asm.program}
    (hc : openCheck F fuel p tp) : ∃ t r, ProgramBehaves (Asm.semantics p) (.Terminates t r) ∧
      ∀ b, ProgramBehaves (semantics F tp) b ↔ b = .Terminates t r := by
  unfold openCheck at hc
  split at hc <;> try contradiction
  next s s' hs hs' =>
  split at hc <;> try contradiction
  next x y hx hy =>
  have hxy : x = y := of_decide_eq_true hc
  subst hxy
  obtain ⟨r,T⟩ := x
  obtain ⟨sf,t,hstar,hf,ht⟩ := openRun_sound (R := Asm.Step) (sourceTick_sound hF) hx
  obtain ⟨sf',t',hstar',hf',ht'⟩ := openRun_sound (R := Step F) (fun h => h) hy
  rw [List.reverse_nil,List.nil_append] at ht ht'
  subst ht ht'
  have source : ProgramBehaves (Asm.semantics p) (.Terminates T r) :=
    .program_runs (L := Asm.semantics p) s _ (sourceStart_sound hs)
      (.state_terminates (L := Asm.semantics p) _ sf _ hstar (result_sound hf))
  refine ⟨T,r,source,fun b => ?_⟩
  have target : ProgramBehaves (semantics F tp) (.Terminates T r) :=
    .program_runs (L := semantics F tp) s' _ hs'
      (.state_terminates (L := semantics F tp) _ sf' _ hstar' hf')
  constructor
  · intro hb
    have := program_behaves_deterministic (deterministic F tp) hb target
    cases b <;> first | contradiction | (obtain ⟨rfl,rfl⟩ := this; rfl)
  · rintro rfl
    exact target

/-- The external calls of a library do what its meaning says. -/
theorem meets_library (X : Cparser.CSemantics.Objects.Library) : @Meets X.calls (meaning X) :=
  fun h ge => (meaning_iff (ge := ge)).mpr ⟨h,rfl⟩

end LCC.AsmexpandProof.Open
