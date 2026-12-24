/-
  Static stack bounds, and proper calls of external functions.

  The check reads the Asm program before the expansion. `need` assigns to
  each function the stack bytes that it and its callees use. `checkStack`
  accepts an assignment without trusting how it was computed. Recursion and
  calls through pointers have no such assignment.
-/
import LCC.X86.AsmexpandProof.Static.Correct

namespace LCC.AsmexpandProof.Static
open Asm Asmgen Smallstep

attribute [local instance] origin

/-! ## The check -/

/-- If `id` is an external function, its arguments and result are in integer
    registers, and a variadic one is called as such. -/
def properCall (ge : Asm.genv) (sg : Signature) (id : Ident) : Bool :=
  match Genv.find_symbol ge id with
  | some b => match Genv.find_funct_ptr ge b with
    | some (.External ef) => okExternal ef && (!(ef_sig ef).sig_cc.cc_vararg.isSome || sg.sig_cc.cc_vararg.isSome)
    | _ => true
  | none => true

/-- The calls in `code` fit in `total` bytes, of which the frame takes `frame`. -/
def callsFit (ge : Asm.genv) (need : Ident → Int) (frame total : Int) (code : Asm.code) : Bool :=
  code.all fun
    | .Pcall_s id sg => decide (frame + need id ≤ total) && properCall ge sg id
    | .Pjmp_s id sg => decide (need id ≤ total) && properCall ge sg id
    | .Pcall_r .. | .Pjmp_r .. => false
    | _ => true

def frameOf (f : Asm.Function) : Int :=
  match f.fn_code with
  | .Pallocframe size _ _ :: _ => extent size
  | _ => 0

def checkStack (p : Asm.program) (need : Ident → Int) (N : Int) : Bool :=
  let ge := Genv.globalenv p
  need p.prog_main ≤ N && (0 ≤ N : Bool) && (prog_defs_names p).all fun id => decide (0 ≤ need id) &&
    match Genv.find_symbol ge id with
    | some b => match Genv.find_funct_ptr ge b with
      | some (.Internal f) => decide (frameOf f ≤ need id) && callsFit ge need (frameOf f) (need id) f.fn_code
      | _ => true
    | none => true

/-- `main` has code. -/
def internalMain (p : Asm.program) : Bool :=
  match Genv.find_symbol (Genv.globalenv p) p.prog_main with
  | some b => match Genv.find_funct_ptr (Genv.globalenv p) b with
    | some (.External _) => false
    | _ => true
  | none => true

/-! ## A candidate assignment -/

/-- Frame size, callees, tail callees. -/
private def summary (f : Asm.Function) : Int × List Ident × List Ident :=
  (frameOf f, (f.fn_code.filterMap fun | .Pcall_s id _ => some id | _ => none).eraseDups,
    (f.fn_code.filterMap fun | .Pjmp_s id _ => some id | _ => none).eraseDups)

private def improve (fns : List (Ident × Int × List Ident × List Ident)) (t : PTree.t Int) : PTree.t Int :=
  let need id := (PTree.get id t).getD 0
  fns.foldl (init := t) fun acc (id, frame, calls, tails) =>
    PTree.set id (tails.foldl (fun n g => max n (need g))
      (calls.foldl (fun n g => max n (frame + need g)) frame)) acc

/-- One round for each level of the call graph. -/
def stackNeed (p : Asm.program) : PTree.t Int :=
  let fns := p.prog_defs.filterMap fun
    | (id, .Gfun (.Internal f)) => some (id, summary f)
    | _ => none
  fns.foldl (fun t _ => improve fns t) (PTree.empty Int)

/-- `N` bytes of stack are enough for every execution of `p`. -/
def boundedStack (p : Asm.program) (N : Int) : Bool :=
  let need := stackNeed p
  checkStack p (fun id => (PTree.get id need).getD 0) N

/-- Everything that the general proof asks of a program before its expansion. -/
def staticCheck (p : Asm.program) : Bool :=
  coveredProgram p && internalMain p && boundedStack p stackLimit

/-! ## Correctness -/

section
variable (p : Mach.program) (need : Ident → Int) (N : Int)

/-- The function at `fb` and its callees fit above the frames `s`. -/
def Room (s : List Mach.Stackframe) (fb : Block) : Prop :=
  ∃ id, Genv.find_symbol (Genv.globalenv p) id = some fb ∧ stackBytes p s + need id ≤ N

def Callers : List Mach.Stackframe → Prop
  | [] => True
  | .Stackframe fb _ _ _ :: s => Room p need N s fb ∧ Callers s

/-- What the check gives for the Mach program. -/
structure Bounded : Prop where
  main : need p.prog_main ≤ N ∧ 0 ≤ N
  function : ∀ {id : Ident} {b : Block}, Genv.find_symbol (Genv.globalenv p) id = some b →
    0 ≤ need id ∧ ∀ f, Genv.find_funct_ptr (Genv.globalenv p) b = some (.Internal f) →
      frameBytes p b ≤ need id ∧
      (∀ sg ros, .Mcall sg ros ∈ f.fn_code → ∃ g, ros = .inr g ∧ frameBytes p b + need g ≤ need id ∧
        ∀ fb, Genv.find_symbol (Genv.globalenv p) g = some fb → FitCall p sg fb) ∧
      ∀ sg ros, .Mtailcall sg ros ∈ f.fn_code → ∃ g, ros = .inr g ∧ need g ≤ need id ∧
        ∀ fb, Genv.find_symbol (Genv.globalenv p) g = some fb → FitCall p sg fb

def Safe : Mach.State → Prop
  | .State s fb _ _ _ _ | .Callstate s fb _ _ => Room p need N s fb ∧ Callers p need N s
  | .Returnstate s _ _ => Callers p need N s
end

variable {p : Mach.program} {need : Ident → Int} {N : Int}

theorem Room.frame (check : Bounded p need N) {s : List Mach.Stackframe} {fb : Block}
    (h : Room p need N s fb) : frameBytes p fb + stackBytes p s ≤ N := by
  obtain ⟨id, sym, le⟩ := h
  obtain ⟨low, fits⟩ := check.function sym
  cases fn : Genv.find_funct_ptr (Genv.globalenv p) fb with
  | none => simp only [frameBytes, fn]; omega
  | some fd =>
    cases fd with
    | Internal f => have := (fits f fn).1; omega
    | External ef => simp only [frameBytes, fn]; omega

theorem Callers.fit (check : Bounded p need N) {s : List Mach.Stackframe}
    (h : Callers p need N s) : stackBytes p s ≤ N := by
  match s with
  | [] => exact (check.main).2
  | .Stackframe .. :: _ => exact h.1.frame check

theorem Safe.fit (check : Bounded p need N) {s : Mach.State} (h : Safe p need N s) :
    usage p s ≤ N := by
  match s with
  | .State .. => exact h.1.frame check
  | .Callstate .. | .Returnstate .. => exact Callers.fit check (by first | exact h.2 | exact h)

theorem Safe.step [ExternalCalls] {rao : Mach.Function → Mach.code → Ptrofs → Prop} {s s' : Mach.State}
    {t : Trace} (check : Bounded p need N) (wf : Mach.WfState (Genv.globalenv p) s)
    (h : Safe p need N s) (st : Mach.Step rao (Genv.globalenv p) s t s') :
    Safe p need N s' ∧ Proper p s s' := by
  have member : ∀ {i : Mach.Instruction} {k c : Mach.code}, i :: k <:+ c → i ∈ c :=
    fun h => h.subset (.head _)
  cases st with
  | exec_Mcall s fb sp sig ros c ms m f f' ra find fn hra =>
    obtain ⟨⟨id, sym, le⟩, below⟩ := h
    cases wf with
    | wf_normal_state _ _ _ _ _ _ _ stack code tail =>
      cases fn.symm.trans code
      obtain ⟨g, rfl, fits, proper⟩ := ((check.function sym).2 f fn).2.1 _ _ (member tail)
      exact ⟨⟨⟨g, find, by simp only [stackBytes]; omega⟩, ⟨id, sym, le⟩, below⟩, proper _ find⟩
  | exec_Mtailcall s fb b o sig ros c ms m f f' m' find fn =>
    obtain ⟨⟨id, sym, le⟩, below⟩ := h
    cases wf with
    | wf_normal_state _ _ _ _ _ _ _ stack code tail =>
      cases fn.symm.trans code
      obtain ⟨g, rfl, fits, proper⟩ := ((check.function sym).2 f fn).2.2 _ _ (member tail)
      exact ⟨⟨⟨g, find, by omega⟩, below⟩, proper _ find⟩
  | exec_Mreturn => exact ⟨h.2, trivial⟩
  | exec_function_external => exact ⟨h.2, trivial⟩
  | _ => exact ⟨h, by first | trivial | (unfold Proper; split <;> first | trivial | contradiction)⟩

theorem fits_of_check [ExternalCalls] (check : Bounded p need stackLimit) : Fits p := by
  intro s₀ t s t' s' init run last
  suffices ∀ {s t s'}, Star (Mach.Step returns) (Genv.globalenv p) s t s' →
      Mach.WfState (Genv.globalenv p) s → Safe p need stackLimit s →
      Mach.WfState (Genv.globalenv p) s' ∧ Safe p need stackLimit s' by
    obtain ⟨wf, safe⟩ := this run (Mach.wf_initial p init) (by
      cases init with
      | initial_state_intro fb m _ sym =>
        exact ⟨⟨_, sym, by have := (check.main).1; simpa [stackBytes] using this⟩, trivial⟩)
    obtain ⟨safe', proper⟩ := safe.step check wf last
    exact ⟨safe'.fit check, proper⟩
  intro s t s' run
  induction run with
  | refl => exact fun wf h => ⟨wf, h⟩
  | step st _ _ ih => exact fun wf h => ih (Mach.wf_step _ _ st wf) (h.step check wf st).1

/-! ## From Asm to Mach -/

/-- Calls keep their callee and signature. -/
theorem calls_kept {f : Mach.Function} : ∀ {c : Mach.code} {before : Bool} {tc : Asm.code},
    transl_code f c before = .ok tc →
    (∀ sg ros, .Mcall sg ros ∈ c → (∃ g, ros = .inr g ∧ .Pcall_s g sg ∈ tc) ∨ ∃ r, .Pcall_r r sg ∈ tc) ∧
    ∀ sg ros, .Mtailcall sg ros ∈ c → (∃ g, ros = .inr g ∧ .Pjmp_s g sg ∈ tc) ∨ ∃ r, .Pjmp_r r sg ∈ tc
  | [], _, _, _ => ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
  | i :: c, before, tc, h => by
    obtain ⟨k, hk, hi⟩ := transl_cons h
    have sub := (transl_instr_tail hi).subset
    obtain ⟨call, tail⟩ := calls_kept hk
    constructor
    · intro sg ros hm
      cases hm with
      | tail _ hm => exact (call sg ros hm).imp (fun ⟨g, e, h⟩ => ⟨g, e, sub h⟩) fun ⟨r, h⟩ => ⟨r, sub h⟩
      | head =>
        cases ros with
        | inr g =>
          cases hi
          exact .inl ⟨g, rfl, .head _⟩
        | inl r =>
          obtain ⟨r', _, hi⟩ := Res.bind_inversion (show (ireg_of r >>= fun r => .ok (.Pcall_r r sg :: k)) = .ok _ from hi)
          cases hi
          exact .inr ⟨r', .head _⟩
    · intro sg ros hm
      cases hm with
      | tail _ hm => exact (tail sg ros hm).imp (fun ⟨g, e, h⟩ => ⟨g, e, sub h⟩) fun ⟨r, h⟩ => ⟨r, sub h⟩
      | head =>
        cases ros with
        | inr g =>
          cases hi
          exact .inl ⟨g, rfl, .tail _ (.head _)⟩
        | inl r =>
          obtain ⟨r', _, hi⟩ := Res.bind_inversion (show (ireg_of r >>= fun r =>
            .ok (.Pfreeframe f.fn_stacksize f.fn_retaddr_ofs f.fn_link_ofs :: .Pjmp_r r sg :: k)) = .ok _ from hi)
          cases hi
          exact .inr ⟨r', .tail _ (.head _)⟩

variable {tp : Asm.program}

theorem external_kept (gen : Asmgenproof.match_prog p tp) {b : Block} {ef : ExternalFunction}
    (h : Genv.find_funct_ptr (Genv.globalenv p) b = some (.External ef)) :
    Genv.find_funct_ptr (Genv.globalenv tp) b = some (.External ef) := by
  obtain ⟨_, ht, e⟩ := Asmgenproof.functions_translated p tp gen h
  cases e
  exact ht

theorem internal_kept (gen : Asmgenproof.match_prog p tp) {b : Block} {f : Mach.Function}
    (h : Genv.find_funct_ptr (Genv.globalenv p) b = some (.Internal f)) :
    ∃ tf, transf_function f = .ok tf ∧ Genv.find_funct_ptr (Genv.globalenv tp) b = some (.Internal tf) := by
  obtain ⟨_, ht, e⟩ := Asmgenproof.functions_translated p tp gen h
  cases htf : transf_function f with
  | error err => simp [Asmgen.transf_fundef, transf_partial_fundef, htf] at e
  | ok tf =>
    simp only [Asmgen.transf_fundef, transf_partial_fundef, htf] at e
    cases e
    exact ⟨tf, rfl, ht⟩

theorem properCall_fits (gen : Asmgenproof.match_prog p tp) {sg : Signature} {id : Ident} {fb : Block}
    (h : properCall (Genv.globalenv tp) sg id = true)
    (sym : Genv.find_symbol (Genv.globalenv p) id = some fb) : FitCall p sg fb := by
  intro ef fn
  have sym := (Asmgenproof.symbols_preserved p tp gen id).trans sym
  simp only [properCall, sym, external_kept gen fn, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  refine ⟨h.1, fun v => ?_⟩
  rcases h.2 with h | h
  · rw [v] at h
    contradiction
  · exact h

theorem internalMain_spec (gen : Asmgenproof.match_prog p tp) (h : internalMain tp = true) : InternalMain p := by
  intro b ef sym fn
  rw [← match_program_main gen] at sym
  have sym := (Asmgenproof.symbols_preserved p tp gen _).trans sym
  simp [internalMain, sym, external_kept gen fn] at h

theorem bounded_of_check (gen : Asmgenproof.match_prog p tp) (h : checkStack tp need N = true) : Bounded p need N := by
  simp only [checkStack, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨by rw [← match_program_main gen]; simpa using h.1, fun {id b} sym => ?_⟩
  have sym' := (Asmgenproof.symbols_preserved p tp gen id).trans sym
  obtain ⟨low, fits⟩ := h.2 id (Genv.find_symbol_inversion tp sym')
  refine ⟨of_decide_eq_true low, fun f fn => ?_⟩
  obtain ⟨tf, trf, fn'⟩ := internal_kept gen fn
  obtain ⟨tc, tr, _, code⟩ := transf_shape trf
  have frame : frameOf tf = frameBytes p b := by
    rw [frameBytes_eq fn, frameOf, code]
  simp only [sym', fn', Bool.and_eq_true, decide_eq_true_eq, frame] at fits
  obtain ⟨le, calls⟩ := fits
  have calls := List.all_eq_true.mp calls
  have sub : ∀ i ∈ tc, i ∈ tf.fn_code := fun i hi => by rw [code]; exact .tail _ hi
  obtain ⟨call, tail⟩ := calls_kept tr
  refine ⟨le, fun sg ros hm => ?_, fun sg ros hm => ?_⟩
  · rcases call sg ros hm with ⟨g, rfl, hc⟩ | ⟨r, hc⟩
    · have := calls _ (sub _ hc)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      exact ⟨g, rfl, this.1, fun fb hs => properCall_fits gen this.2 hs⟩
    · exact absurd (calls _ (sub _ hc)) (by simp)
  · rcases tail sg ros hm with ⟨g, rfl, hc⟩ | ⟨r, hc⟩
    · have := calls _ (sub _ hc)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      exact ⟨g, rfl, this.1, fun fb hs => properCall_fits gen this.2 hs⟩
    · exact absurd (calls _ (sub _ hc)) (by simp)

/-- **A static bound.** -/
theorem boundedStack_fits [ExternalCalls] (gen : Asmgenproof.match_prog p tp)
    (h : boundedStack tp stackLimit = true) : Fits p :=
  fits_of_check (need := fun id => (PTree.get id (stackNeed tp)).getD 0) (bounded_of_check gen h)

/-- **The expansion of a program that passes the check is correct**, from
    Mach to the expanded assembly on its stack of fixed size. -/
theorem static_forward [ExternalCalls] [CompilerOptions] [Asmexpandaux.InternStringOracle] {F : Open.Meaning}
    (allowed : Allowed F) (quiet : debug () = false) {hooks : Asmexpandaux.DebugHooks} {xp : Asm.program}
    (gen : Asmgenproof.match_prog p tp) (check : staticCheck tp = true)
    (exp : Asmexpand.expand_program hooks tp = .ok xp) : ForwardSimulation (mach p) (Open.semantics F xp) := by
  simp only [staticCheck, Bool.and_eq_true] at check
  exact expand_forward allowed (linked quiet gen check.1.1 exp) (internalMain_spec gen check.1.2)
    (boundedStack_fits gen check.2)

end LCC.AsmexpandProof.Static
