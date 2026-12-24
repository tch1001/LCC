/-
  Static stack bounds, and the external functions that calls may reach.

  The check reads the Asm program before the expansion. `need` assigns to
  each function the stack bytes that it and its callees use. A call through
  a pointer may reach any function whose signature is that of the call.
  `checkStack` accepts an assignment without trusting how it was computed.
  Recursion has no such assignment.
-/
import LCC.X86.AsmexpandProof.Static.Correct

namespace LCC.AsmexpandProof.Static
open Asm Asmgen Smallstep

attribute [local instance] origin

/-! ## The check -/

def signatureOf : Asm.fundef → Signature
  | .Internal f => f.fn_sig
  | .External ef => ef_sig ef

/-- Functions with their blocks. -/
abbrev Defs := List (Block × Globdef Asm.fundef Unit)

/-- The function `id` needs at most `n` bytes. -/
def callFits (ge : Asm.genv) (need : Block → Nat) (id : Ident) (n : Int) : Bool :=
  match Genv.find_symbol ge id with
  | some b => decide ((need b : Int) ≤ n)
  | none => true

/-- Every function with the signature `sg` needs at most `n` bytes. -/
def pointerFits (defs : Defs) (need : Block → Nat) (sg : Signature) (n : Int) : Bool :=
  defs.all fun
    | (b, .Gfun fd) => !decide (signatureOf fd = sg) || decide ((need b : Int) ≤ n)
    | _ => true

/-- The calls in `code` fit in `total` bytes, of which the frame takes `frame`. -/
def callsFit (ge : Asm.genv) (defs : Defs) (need : Block → Nat) (frame total : Int) (code : Asm.code) : Bool :=
  code.all fun
    | .Pcall_s id _ => callFits ge need id (total - frame)
    | .Pjmp_s id _ => callFits ge need id total
    | .Pcall_r _ sg => pointerFits defs need sg (total - frame)
    | .Pjmp_r _ sg => pointerFits defs need sg total
    | _ => true

def frameOf (f : Asm.Function) : Int :=
  match f.fn_code with
  | .Pallocframe size _ _ :: _ => extent size
  | _ => 0

def checkStack (p : Asm.program) (need : Block → Nat) (N : Int) : Bool :=
  let ge := Genv.globalenv p
  let defs := PTree.elements ge.genv_defs
  decide (0 ≤ N) && callFits ge need p.prog_main N && defs.all fun
    | (b, .Gfun (.Internal f)) =>
      decide (frameOf f ≤ need b) && callsFit ge defs need (frameOf f) (need b) f.fn_code
    | _ => true

/-! ### Calls -/

/-- If the function at `b` is external, the expanded program may call it. -/
def blockOk (ge : Asm.genv) (b : Block) : Bool :=
  match Genv.find_funct_ptr ge b with
  | some (.External ef) => okExternal ef
  | _ => true

def calleeOk (ge : Asm.genv) (id : Ident) : Bool :=
  match Genv.find_symbol ge id with
  | some b => blockOk ge b
  | none => true

def pointerOk (defs : Defs) (sg : Signature) : Bool :=
  defs.all fun
    | (_, .Gfun (.External ef)) => !decide (ef_sig ef = sg) || okExternal ef
    | _ => true

/-- The expanded program may call every external function that a call of
    this program can reach. -/
def properProgram (p : Asm.program) : Bool :=
  let ge := Genv.globalenv p
  let defs := PTree.elements ge.genv_defs
  defs.all fun
    | (_, .Gfun (.Internal f)) => f.fn_code.all fun
      | .Pcall_s id _ | .Pjmp_s id _ => calleeOk ge id
      | .Pcall_r _ sg | .Pjmp_r _ sg => pointerOk defs sg
      | _ => true
    | _ => true

/-- The program has no declaration of `free`. -/
def freeless (p : Asm.program) : Bool :=
  (PTree.elements (Genv.globalenv p).genv_defs).all fun
    | (_, .Gfun (.External .EF_free)) => false
    | _ => true

/-- `main` has code. -/
def internalMain (p : Asm.program) : Bool :=
  match Genv.find_symbol (Genv.globalenv p) p.prog_main with
  | some b => match Genv.find_funct_ptr (Genv.globalenv p) b with
    | some (.External _) => false
    | _ => true
  | none => true

/-! ## A candidate assignment -/

private def named (ge : Asm.genv) (id : Ident) : List Block := (Genv.find_symbol ge id).toList

private def pointed (defs : Defs) (sg : Signature) : List Block := defs.filterMap fun
  | (b, .Gfun fd) => if signatureOf fd = sg then some b else none
  | _ => none

/-- Frame size, callees, tail callees. -/
private def summary (ge : Asm.genv) (defs : Defs) (f : Asm.Function) : Nat × List Block × List Block :=
  ((frameOf f).toNat, (f.fn_code.flatMap fun
      | .Pcall_s id _ => named ge id
      | .Pcall_r _ sg => pointed defs sg
      | _ => []).eraseDups,
    (f.fn_code.flatMap fun
      | .Pjmp_s id _ => named ge id
      | .Pjmp_r _ sg => pointed defs sg
      | _ => []).eraseDups)

private def improve (fns : List (Block × Nat × List Block × List Block)) (t : PTree.t Nat) : PTree.t Nat :=
  fns.foldl (init := t) fun acc (b, frame, calls, tails) =>
    let need b := (PTree.get b acc).getD 0
    PTree.set b (tails.foldl (fun n g => max n (need g)) (calls.foldl (fun n g => max n (frame + need g)) frame)) acc

/-- One round for each level of the call graph. -/
def stackNeed (p : Asm.program) : PTree.t Nat :=
  let ge := Genv.globalenv p
  let defs := PTree.elements ge.genv_defs
  let fns := defs.filterMap fun
    | (b, .Gfun (.Internal f)) => some (b, summary ge defs f)
    | _ => none
  fns.foldl (fun t _ => improve fns t) (PTree.empty Nat)

/-- `N` bytes of stack are enough for every execution of `p`. -/
def boundedStack (p : Asm.program) (N : Int) : Bool :=
  let need := stackNeed p
  checkStack p (fun b => (PTree.get b need).getD 0) N

/-- Everything that the general proof asks of a program before its expansion. -/
def staticCheck (p : Asm.program) : Bool :=
  coveredProgram p && internalMain p && properProgram p && freeless p && boundedStack p stackLimit

/-! ## Correctness -/

section
variable (p : Mach.program) (need : Block → Nat) (N : Int)

/-- The function at `fb` and its callees fit above the frames `s`. -/
def Room (s : List Mach.Stackframe) (fb : Block) : Prop := stackBytes p s + need fb ≤ N

def Callers : List Mach.Stackframe → Prop
  | [] => True
  | .Stackframe fb _ _ _ :: s => Room p need N s fb ∧ Callers s

/-- What the check gives for the Mach program. -/
structure Bounded : Prop where
  low : 0 ≤ N
  main : ∀ b, Genv.find_symbol (Genv.globalenv p) p.prog_main = some b → (need b : Int) ≤ N
  function : ∀ {b f}, Genv.find_funct_ptr (Genv.globalenv p) b = some (.Internal f) →
    frameBytes p b ≤ need b ∧
    (∀ sg ros, .Mcall sg ros ∈ f.fn_code → ∀ ms fb, Mach.find_function_ptr (Genv.globalenv p) ros ms = some fb →
      Mach.has_signature (Genv.globalenv p) fb sg → frameBytes p b + need fb ≤ need b) ∧
    ∀ sg ros, .Mtailcall sg ros ∈ f.fn_code → ∀ ms fb, Mach.find_function_ptr (Genv.globalenv p) ros ms = some fb →
      Mach.has_signature (Genv.globalenv p) fb sg → need fb ≤ need b

def Safe : Mach.State → Prop
  | .State s fb _ _ _ _ | .Callstate s fb _ _ => Room p need N s fb ∧ Callers p need N s
  | .Returnstate s _ _ => Callers p need N s
end

variable {p : Mach.program} {need : Block → Nat} {N : Int}

theorem Room.frame (check : Bounded p need N) {s : List Mach.Stackframe} {fb : Block}
    (h : Room p need N s fb) : frameBytes p fb + stackBytes p s ≤ N := by
  unfold Room at h
  cases fn : Genv.find_funct_ptr (Genv.globalenv p) fb with
  | none => simp only [frameBytes, fn]; omega
  | some fd =>
    cases fd with
    | Internal f => have := (check.function fn).1; omega
    | External ef => simp only [frameBytes, fn]; omega

theorem Callers.fit (check : Bounded p need N) {s : List Mach.Stackframe}
    (h : Callers p need N s) : stackBytes p s ≤ N := by
  match s with
  | [] => exact check.low
  | .Stackframe .. :: _ => exact h.1.frame check

theorem Safe.fit (check : Bounded p need N) {s : Mach.State} (h : Safe p need N s) :
    usage p s ≤ N := by
  match s with
  | .State .. => exact h.1.frame check
  | .Callstate .. | .Returnstate .. => exact Callers.fit check (by first | exact h.2 | exact h)

theorem Safe.step [ExternalCalls] {rao : Mach.Function → Mach.code → Ptrofs → Prop} {s s' : Mach.State}
    {t : Trace} (check : Bounded p need N) (wf : Mach.WfState (Genv.globalenv p) s)
    (h : Safe p need N s) (st : Mach.Step rao (Genv.globalenv p) s t s') : Safe p need N s' := by
  have member : ∀ {i : Mach.Instruction} {k c : Mach.code}, i :: k <:+ c → i ∈ c :=
    fun h => h.subset (.head _)
  cases st with
  | exec_Mcall s fb sp sig ros c ms m f f' ra find fn hra sg =>
    obtain ⟨room, below⟩ := h
    cases wf with
    | wf_normal_state _ _ _ _ _ _ _ stack code tail =>
      cases fn.symm.trans code
      have fits := (check.function fn).2.1 _ _ (member tail) _ _ find (sg trivial)
      refine ⟨?_, room, below⟩
      unfold Room at room ⊢
      simp only [stackBytes]
      omega
  | exec_Mtailcall s fb b o sig ros c ms m f f' m' find fn _ _ _ _ sg =>
    obtain ⟨room, below⟩ := h
    cases wf with
    | wf_normal_state _ _ _ _ _ _ _ stack code tail =>
      cases fn.symm.trans code
      have fits := (check.function fn).2.2 _ _ (member tail) _ _ find (sg trivial)
      refine ⟨?_, below⟩
      unfold Room at room ⊢
      omega
  | exec_Mreturn => exact h.2
  | exec_function_external => exact h.2
  | _ => exact h

theorem fits_of_check [ExternalCalls] (check : Bounded p need stackLimit) : Fits p := by
  intro s₀ t s t' s' init run last
  suffices ∀ {s t s'}, Star (Mach.Step returns) (Genv.globalenv p) s t s' →
      Mach.WfState (Genv.globalenv p) s → Safe p need stackLimit s →
      Mach.WfState (Genv.globalenv p) s' ∧ Safe p need stackLimit s' by
    obtain ⟨wf, safe⟩ := this run (Mach.wf_initial p init) (by
      cases init with
      | initial_state_intro fb m _ sym =>
        exact ⟨by have := check.main _ sym; unfold Room; simpa [stackBytes] using this, trivial⟩)
    exact (safe.step check wf last).fit check
  intro s t s' run
  induction run with
  | refl => exact fun wf h => ⟨wf, h⟩
  | step st _ _ ih => exact fun wf h => ih (Mach.wf_step _ _ st wf) (h.step check wf st)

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

theorem internalMain_spec (gen : Asmgenproof.match_prog p tp) (h : internalMain tp = true) : InternalMain p := by
  intro b ef sym fn
  rw [← match_program_main gen] at sym
  have sym := (Asmgenproof.symbols_preserved p tp gen _).trans sym
  simp [internalMain, sym, external_kept gen fn] at h

/-- Functions keep their signatures. -/
theorem signature_kept (gen : Asmgenproof.match_prog p tp) {b : Block} {sg : Signature}
    (h : Mach.has_signature (Genv.globalenv p) b sg) :
    ∃ fd, (b, .Gfun fd) ∈ PTree.elements (Genv.globalenv tp).genv_defs ∧ signatureOf fd = sg := by
  obtain ⟨fd, fn, rfl⟩ := h
  cases fd with
  | External ef =>
    exact ⟨_, PTree.elements_correct _ _ _ (Genv.find_funct_ptr_iff.mp (external_kept gen fn)), rfl⟩
  | Internal f =>
    obtain ⟨tf, trf, fn'⟩ := internal_kept gen fn
    obtain ⟨_, _, sig, _⟩ := transf_shape trf
    exact ⟨_, PTree.elements_correct _ _ _ (Genv.find_funct_ptr_iff.mp fn'), sig⟩

theorem callFits_spec (gen : Asmgenproof.match_prog p tp) {id : Ident} {n : Int} {b : Block}
    (h : callFits (Genv.globalenv tp) need id n = true)
    (sym : Genv.find_symbol (Genv.globalenv p) id = some b) : (need b : Int) ≤ n := by
  simpa [callFits, (Asmgenproof.symbols_preserved p tp gen id).trans sym] using h

theorem pointerFits_spec (gen : Asmgenproof.match_prog p tp) {sg : Signature} {n : Int} {b : Block}
    (h : pointerFits (PTree.elements (Genv.globalenv tp).genv_defs) need sg n = true)
    (sig : Mach.has_signature (Genv.globalenv p) b sg) : (need b : Int) ≤ n := by
  obtain ⟨fd, mem, e⟩ := signature_kept gen sig
  simpa [e] using List.all_eq_true.mp h _ mem

theorem bounded_of_check (gen : Asmgenproof.match_prog p tp) (h : checkStack tp need N = true) : Bounded p need N := by
  simp only [checkStack, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1.1, fun b sym => callFits_spec gen h.1.2 (by rwa [match_program_main gen]), fun {b f} fn => ?_⟩
  obtain ⟨tf, trf, fn'⟩ := internal_kept gen fn
  obtain ⟨tc, tr, _, code⟩ := transf_shape trf
  have frame : frameOf tf = frameBytes p b := by
    rw [frameBytes_eq fn, frameOf, code]
  have fits := h.2 _ (PTree.elements_correct _ _ _ (Genv.find_funct_ptr_iff.mp fn'))
  simp only [Bool.and_eq_true, decide_eq_true_eq, frame] at fits
  obtain ⟨le, calls⟩ := fits
  have calls := List.all_eq_true.mp calls
  have sub : ∀ i ∈ tc, i ∈ tf.fn_code := fun i hi => by rw [code]; exact .tail _ hi
  obtain ⟨call, tail⟩ := calls_kept tr
  refine ⟨le, fun sg ros hm ms fb find sig => ?_, fun sg ros hm ms fb find sig => ?_⟩
  · rcases call sg ros hm with ⟨g, rfl, hc⟩ | ⟨r, hc⟩
    · have := callFits_spec gen (calls _ (sub _ hc)) find
      omega
    · have := pointerFits_spec gen (calls _ (sub _ hc)) sig
      omega
  · rcases tail sg ros hm with ⟨g, rfl, hc⟩ | ⟨r, hc⟩
    · exact Int.ofNat_le.mp (callFits_spec gen (calls _ (sub _ hc)) find)
    · exact Int.ofNat_le.mp (pointerFits_spec gen (calls _ (sub _ hc)) sig)

/-! ## Proper calls -/

theorem calleeOk_spec (gen : Asmgenproof.match_prog p tp) {id : Ident} {b : Block} {ef : ExternalFunction}
    (h : calleeOk (Genv.globalenv tp) id = true) (sym : Genv.find_symbol (Genv.globalenv p) id = some b)
    (fn : Genv.find_funct_ptr (Genv.globalenv p) b = some (.External ef)) : okExternal ef = true := by
  simpa [calleeOk, blockOk, (Asmgenproof.symbols_preserved p tp gen id).trans sym, external_kept gen fn] using h

theorem pointerOk_spec (gen : Asmgenproof.match_prog p tp) {sg : Signature} {b : Block} {ef : ExternalFunction}
    (h : pointerOk (PTree.elements (Genv.globalenv tp).genv_defs) sg = true)
    (sig : Mach.has_signature (Genv.globalenv p) b sg)
    (fn : Genv.find_funct_ptr (Genv.globalenv p) b = some (.External ef)) : okExternal ef = true := by
  simpa [sig.external fn] using List.all_eq_true.mp h _
    (PTree.elements_correct _ _ _ (Genv.find_funct_ptr_iff.mp (external_kept gen fn)))

theorem freeless_spec (gen : Asmgenproof.match_prog p tp) (h : freeless tp = true) : ¬ Frees p := by
  rintro ⟨fb, fn⟩
  exact Bool.noConfusion (List.all_eq_true.mp h _
    (PTree.elements_correct _ _ _ (Genv.find_funct_ptr_iff.mp (external_kept gen fn))))

theorem proper_step [ExternalCalls] (gen : Asmgenproof.match_prog p tp) (h : properProgram tp = true)
    {rao : Mach.Function → Mach.code → Ptrofs → Prop} {s s' : Mach.State} {t : Trace}
    (wf : Mach.WfState (Genv.globalenv p) s) (st : Mach.Step rao (Genv.globalenv p) s t s') : Proper p s' := by
  have member : ∀ {i : Mach.Instruction} {k c : Mach.code}, i :: k <:+ c → i ∈ c :=
    fun h => h.subset (.head _)
  have code : ∀ {b f}, Genv.find_funct_ptr (Genv.globalenv p) b = some (.Internal f) →
      ∃ tc, transl_code f f.fn_code true = .ok tc ∧ ∀ i ∈ tc, (match i with
        | .Pcall_s id _ | .Pjmp_s id _ => calleeOk (Genv.globalenv tp) id
        | .Pcall_r _ sg | .Pjmp_r _ sg => pointerOk (PTree.elements (Genv.globalenv tp).genv_defs) sg
        | _ => true) = true := by
    intro b f fn
    obtain ⟨tf, trf, fn'⟩ := internal_kept gen fn
    obtain ⟨tc, tr, _, code⟩ := transf_shape trf
    have all := List.all_eq_true.mp h _ (PTree.elements_correct _ _ _ (Genv.find_funct_ptr_iff.mp fn'))
    exact ⟨tc, tr, fun i hi => List.all_eq_true.mp all i (by rw [code]; exact .tail _ hi)⟩
  cases st with
  | exec_Mcall s fb sp sig ros c ms m f f' ra find fn hra sg =>
    intro ef ext
    cases wf with
    | wf_normal_state _ _ _ _ _ _ _ stack code' tail =>
      cases fn.symm.trans code'
      obtain ⟨tc, tr, all⟩ := code fn
      rcases (calls_kept tr).1 _ _ (member tail) with ⟨g, rfl, hc⟩ | ⟨r, hc⟩
      · exact calleeOk_spec gen (all _ hc) find ext
      · exact pointerOk_spec gen (all _ hc) (sg trivial) ext
  | exec_Mtailcall s fb b o sig ros c ms m f f' m' find fn _ _ _ _ sg =>
    intro ef ext
    cases wf with
    | wf_normal_state _ _ _ _ _ _ _ stack code' tail =>
      cases fn.symm.trans code'
      obtain ⟨tc, tr, all⟩ := code fn
      rcases (calls_kept tr).2 _ _ (member tail) with ⟨g, rfl, hc⟩ | ⟨r, hc⟩
      · exact calleeOk_spec gen (all _ hc) find ext
      · exact pointerOk_spec gen (all _ hc) (sg trivial) ext
  | _ => trivial

theorem proper_calls [ExternalCalls] (gen : Asmgenproof.match_prog p tp) (h : properProgram tp = true) :
    ProperCalls p := by
  intro s₀ t s t' s' init run last
  suffices ∀ {s t s'}, Star (Mach.Step returns) (Genv.globalenv p) s t s' →
      Mach.WfState (Genv.globalenv p) s → Mach.WfState (Genv.globalenv p) s' by
    exact proper_step gen h (this run (Mach.wf_initial p init)) last
  intro s t s' run
  induction run with
  | refl => exact id
  | step st _ _ ih => exact fun wf => ih (Mach.wf_step _ _ st wf)

/-- **A static bound.** -/
theorem boundedStack_fits [ExternalCalls] (gen : Asmgenproof.match_prog p tp)
    (h : boundedStack tp stackLimit = true) : Fits p :=
  fits_of_check (need := fun b => (PTree.get b (stackNeed tp)).getD 0) (bounded_of_check gen h)

/-- **The expansion of a program that passes the check is correct**, from
    Mach to the expanded assembly on its stack of fixed size. -/
theorem static_forward [ExternalCalls] [CompilerOptions] [Asmexpandaux.InternStringOracle] {F : Open.Meaning}
    (allowed : Allowed F) (quiet : debug () = false) {hooks : Asmexpandaux.DebugHooks} {xp : Asm.program}
    (gen : Asmgenproof.match_prog p tp) (check : staticCheck tp = true)
    (exp : Asmexpand.expand_program hooks tp = .ok xp) : ForwardSimulation (mach p) (Raw.semantics F (marks tp) xp) := by
  simp only [staticCheck, Bool.and_eq_true] at check
  exact expand_forward allowed (linked quiet gen check.1.1.1.1 exp) (internalMain_spec gen check.1.1.1.2)
    (freeless_spec gen check.1.2) (boundedStack_fits gen check.2) (proper_calls gen check.1.1.2)

end LCC.AsmexpandProof.Static
