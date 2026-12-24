/-
  The stack that a terminating Mach program needs, found by running it.

  `StackBound` finds a bound for all executions in the call graph, but not
  for recursion and calls through pointers. A program whose external
  functions are given by a function `call` has only one execution. `peak`
  follows it to the end and returns the most stack bytes in use at any time.
  Its steps are not checked to be steps of the semantics. What counts is that
  the semantics cannot do anything else.
-/
import LCC.AArch64.StackBound

namespace LCC.AArch64.Expand
open Asm Asmgen Smallstep Mach

attribute [local instance] undefinedOrigin

variable [Caller]

/-! ## Return addresses -/

/-- What follows the calls in the code. -/
def afterCalls : Mach.code → List Mach.code
  | [] => []
  | .Mcall .. :: c => c :: afterCalls c
  | _ :: c => afterCalls c

omit [Caller] in
theorem afterCalls_suffix {c k : Mach.code} (h : c ∈ afterCalls k) : c <:+ k := by
  induction k with
  | nil => cases h
  | cons i k ih =>
    unfold afterCalls at h
    split at h
    · contradiction
    · rename_i eq
      cases eq
      rcases List.mem_cons.mp h with rfl | h
      · exact List.suffix_cons ..
      · exact (ih h).trans (List.suffix_cons ..)
    · rename_i eq
      cases eq
      exact (ih h).trans (List.suffix_cons ..)

/-- The return addresses of the calls in `f`, each with the length of the code
    after the call. -/
def returns (syms : Symbols) (abi : Archi.AbiKind) (f : Mach.Function) : List (Nat × Ptrofs) :=
  match transf_function syms f with
  | .ok tf => match expand_function abi tf, groups abi tf with
    | .ok _, .ok gs => (afterCalls f.fn_code).filterMap fun c =>
      match transl_code syms f c false with
      | .ok tc =>
        let k := gs.length - tc.length
        if (gs.drop k).map Prod.fst = tc then some (c.length, POfs.repr (bytes (flatten (gs.take k)))) else none
      | .error _ => none
    | _, _ => []
  | .error _ => []

omit [Caller] in
theorem returns_unique {syms : Symbols} {abi : Archi.AbiKind} {f : Mach.Function} {c : Mach.code} {n : Nat} {ra ra' : Ptrofs}
    (h : (n, ra) ∈ returns syms abi f) (len : n = c.length) (tail : c <:+ f.fn_code) (h' : return_address syms abi f c ra') :
    ra' = ra := by
  unfold returns at h
  split at h <;> try contradiction
  rename_i tf htf
  split at h <;> try contradiction
  rename_i xf gs hx gr
  obtain ⟨c', mem, h⟩ := List.mem_filterMap.mp h
  split at h <;> try contradiction
  rename_i tc htc
  dsimp only at h
  split at h <;> cases h
  rename_i map
  have : c' = c := by
    obtain ⟨p, hp⟩ := afterCalls_suffix mem
    obtain ⟨p', hp'⟩ := tail
    exact (List.append_inj' (hp.trans hp'.symm) len).2
  subst this
  exact return_address_unique' h' htf hx htc (gr.trans (by rw [List.take_append_drop])) map

/-! ## Arguments -/

def builtinArgument {A : Type} (ge : Senv.T) (e : A → Val) (sp : Val) (m : Mem) : BuiltinArg A → Option Val
  | .BA x => some (e x)
  | .BA_int n => some (.Vint n)
  | .BA_long n => some (.Vlong n)
  | .BA_float n => some (.Vfloat n)
  | .BA_single n => some (.Vsingle n)
  | .BA_loadstack chunk ofs => Mem.loadv chunk m (Val.offset_ptr sp ofs)
  | .BA_addrstack ofs => some (Val.offset_ptr sp ofs)
  | .BA_loadglobal chunk id ofs => Mem.loadv chunk m (Senv.symbol_address ge id ofs)
  | .BA_addrglobal id ofs => some (Senv.symbol_address ge id ofs)
  | .BA_splitlong hi lo => return Val.longofwords (← builtinArgument ge e sp m hi) (← builtinArgument ge e sp m lo)
  | .BA_addptr a b => return Val.addl (← builtinArgument ge e sp m a) (← builtinArgument ge e sp m b)

omit [Caller] in
theorem builtinArgument_complete {A : Type} {ge : Senv.T} {e : A → Val} {sp : Val} {m : Mem} {a : BuiltinArg A} {v : Val}
    (h : EvalBuiltinArg ge e sp m a v) : builtinArgument ge e sp m a = some v := by
  induction h <;> simp only [builtinArgument, bind, pure, Option.bind, *] <;> rfl

omit [Caller] in
theorem builtinArguments_complete {A : Type} {ge : Senv.T} {e : A → Val} {sp : Val} {m : Mem} {l : List (BuiltinArg A)}
    {vs : List Val} (h : EvalBuiltinArgs ge e sp m l vs) : l.mapM (builtinArgument ge e sp m) = some vs := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp only [List.mapM_cons, builtinArgument_complete h, ih, bind, pure, Option.bind]

def outgoing (rs : regset) (m : Mem) (sp : Val) : Loc → Option Val
  | .R r => some (rs r)
  | .S .Outgoing ofs ty => load_stack m sp ty (POfs.repr (Stacklayout.fe_ofs_arg + 4 * ofs))
  | _ => none

omit [Caller] in
theorem outgoing_complete {rs : regset} {m : Mem} {sp : Val} {l : Loc} {v : Val} (h : ExtcallArg rs m sp l v) :
    outgoing rs m sp l = some v := by
  cases h with
  | extcall_arg_reg => rfl
  | extcall_arg_stack _ _ _ h => exact h

def outgoingPair (rs : regset) (m : Mem) (sp : Val) : Rpair Loc → Option Val
  | .One l => outgoing rs m sp l
  | .Twolong hi lo => return Val.longofwords (← outgoing rs m sp hi) (← outgoing rs m sp lo)

omit [Caller] in
theorem outgoingPair_complete {rs : regset} {m : Mem} {sp : Val} {p : Rpair Loc} {v : Val} (h : ExtcallArgPair rs m sp p v) :
    outgoingPair rs m sp p = some v := by
  cases h with
  | extcall_arg_one _ _ h => exact outgoing_complete h
  | extcall_arg_twolong _ _ _ _ h₁ h₂ =>
    simp only [outgoingPair, outgoing_complete h₁, outgoing_complete h₂, bind, pure, Option.bind]

omit [Caller] in
theorem outgoingArguments_complete {rs : regset} {m : Mem} {sp : Val} {l : List (Rpair Loc)} {vs : List Val}
    (h : ListForall2 (ExtcallArgPair rs m sp) l vs) : l.mapM (outgoingPair rs m sp) = some vs := by
  induction h with
  | nil => rfl
  | cons h _ ih =>
    simp only [List.mapM_cons, outgoingPair_complete h, ih, bind, pure, Option.bind]

/-! ## Steps -/

/-- The parts of the program that stay the same. -/
structure Runner where
  abi : Archi.AbiKind
  ge : Mach.genv
  /-- The return address for a function and the length of the code after a call. -/
  back : Block → Nat → Option Ptrofs
  /-- The effect of an external function. -/
  call : ExternalFunction → List Val → Mem → Option (Val × Mem)

/-- The state after the prologue of `f`, whose frame is the block `b` of `m`. -/
def enter (s : List Stackframe) (fb : Block) (f : Mach.Function) (rs : regset) (m : Mem) (b : Block) : Option Mach.State :=
  (store_stack m (.Vptr b POfs.zero) Tptr f.fn_link_ofs (parent_sp s)).bind fun m₂ =>
    (store_stack m₂ (.Vptr b POfs.zero) Tptr f.fn_retaddr_ofs (parent_ra s)).bind fun m₃ =>
      some (.State s fb (.Vptr b POfs.zero) f.fn_code (undef_regs destroyed_at_function_entry rs) m₃)

theorem enter_complete {s : List Stackframe} {fb b : Block} {f : Mach.Function} {rs : regset} {m₁ m₂ m₃ : Mem}
    (h₂ : store_stack m₁ (.Vptr b POfs.zero) Tptr f.fn_link_ofs (parent_sp s) = some m₂)
    (h₃ : store_stack m₂ (.Vptr b POfs.zero) Tptr f.fn_retaddr_ofs (parent_ra s) = some m₃) :
    enter s fb f rs m₁ b = some (.State s fb (.Vptr b POfs.zero) f.fn_code (undef_regs destroyed_at_function_entry rs) m₃) := by
  unfold enter
  rw [h₂, Option.bind_some, h₃, Option.bind_some]

def Runner.code (K : Runner) (fb : Block) : Option Mach.Function :=
  match LCC.Genv.find_funct_ptr K.ge fb with
  | some (.Internal f) => some f
  | _ => none

/-- The next state, if there is one. -/
def Runner.next (K : Runner) : Mach.State → Option Mach.State
  | .State s fb sp (i :: c) rs m => match i with
    | .Mlabel _ => some (.State s fb sp c rs m)
    | .Mgetstack ofs ty dst => do
      return .State s fb sp c (Regmap.set dst (← load_stack m sp ty ofs) rs) m
    | .Msetstack src ofs ty => do
      return .State s fb sp c (undef_regs (destroyed_by_setstack ty) rs) (← store_stack m sp ty ofs (rs src))
    | .Mgetparam ofs ty dst => do
      return .State s fb sp c (Regmap.set dst (← load_stack m (parent_sp s) ty ofs)
        (Regmap.set temp_for_parent_frame .Vundef rs)) m
    | .Mop op args res => do
      return .State s fb sp c (Regmap.set res (← eval_operation K.ge sp op (reglist rs args) m)
        (undef_regs (destroyed_by_op op) rs)) m
    | .Mload chunk addr args dst => do
      let a ← eval_addressing K.ge sp addr (reglist rs args)
      return .State s fb sp c (Regmap.set dst (← Mem.loadv chunk m a) (undef_regs (destroyed_by_load chunk addr) rs)) m
    | .Mstore chunk addr args src => do
      let a ← eval_addressing K.ge sp addr (reglist rs args)
      return .State s fb sp c (undef_regs (destroyed_by_store chunk addr) rs) (← Mem.storev chunk m a (rs src))
    | .Mcall _ ros => do
      let ra ← K.back fb c.length
      return .Callstate (.Stackframe fb sp (.Vptr fb ra) c :: s) (← find_function_ptr K.ge ros rs) rs m
    | .Mtailcall _ ros => do
      let .Vptr b _ := sp | none
      return .Callstate s (← find_function_ptr K.ge ros rs) rs (← Mem.free m b 0 (← K.code fb).fn_stacksize)
    | .Mbuiltin ef args res => do
      let (v, m') ← K.call ef (← args.mapM (builtinArgument (LCC.Genv.to_senv K.ge) rs sp m)) m
      return .State s fb sp c (set_res res v (undef_regs (destroyed_by_builtin ef) rs)) m'
    | .Mgoto lbl => do
      return .State s fb sp (← find_label lbl (← K.code fb).fn_code) rs m
    | .Mcond cond args lbl => do
      let rs' := undef_regs (destroyed_by_cond cond) rs
      if ← eval_condition cond (reglist rs args) m then
        return .State s fb sp (← find_label lbl (← K.code fb).fn_code) rs' m
      else return .State s fb sp c rs' m
    | .Mjumptable arg table => do
      let .Vint n := rs arg | none
      let lbl ← list_nth_z table (I32.unsigned n)
      return .State s fb sp (← find_label lbl (← K.code fb).fn_code) (undef_regs destroyed_by_jumptable rs) m
    | .Mreturn => do
      let .Vptr b _ := sp | none
      return .Returnstate s rs (← Mem.free m b 0 (← K.code fb).fn_stacksize)
  | .State _ _ _ [] _ _ => none
  | .Callstate s fb rs m => match LCC.Genv.find_funct_ptr K.ge fb with
    | some (.Internal f) => enter s fb f rs (Mem.alloc m 0 f.fn_stacksize).1 (Mem.alloc m 0 f.fn_stacksize).2
    | some (.External ef) => do
      let args ← (loc_arguments K.abi (ef_sig ef)).mapM (outgoingPair rs m (parent_sp s))
      let (v, m') ← K.call ef args m
      return .Returnstate s (set_pair (loc_result (ef_sig ef)) v (undef_caller_save_regs rs)) m'
    | none => none
  | .Returnstate (.Stackframe fb sp _ c :: s) rs m => some (.State s fb sp c rs m)
  | .Returnstate [] _ _ => none

structure Runner.Valid [ExternalCalls] (K : Runner) (syms : Symbols) : Prop where
  back : ∀ {fb f c ra ra'}, K.code fb = some f → c <:+ f.fn_code → return_address syms K.abi f c ra' →
    K.back fb c.length = some ra → ra' = ra
  call : ∀ {ef vs m t v m' r}, external_call ef (LCC.Genv.to_senv K.ge) vs m t v m' → K.call ef vs m = some r → r = (v, m')

variable [ExternalCalls] {K : Runner} {syms : Symbols}

/-- Every step of the program is that of `next`. -/
theorem Runner.Valid.only (ok : K.Valid syms) {s s' r : Mach.State} {t : Trace}
    (st : Mach.Step K.abi (returnSite syms K.abi) K.ge s t s') (wf : WfState K.ge s) (h : K.next s = some r) : r = s' := by
  have code : ∀ {fb f}, LCC.Genv.find_funct_ptr K.ge fb = some (.Internal f) → K.code fb = some f := by
    intro fb f h
    simp only [Runner.code, h]
  cases st with
  | exec_Mcall s fb sp sig ros c rs m f f' ra find fn hra =>
    cases wf with
    | wf_normal_state _ _ _ _ _ _ _ stack hcode tail =>
      cases fn.symm.trans hcode
      simp only [Runner.next, find, bind, pure, Option.bind] at h
      split at h <;> try contradiction
      rename_i ra' hb
      cases h
      rw [ok.back (code fn) ((List.suffix_cons ..).trans tail) (returnSite_spec (return_address_exists' syms K.abi tail) hra) hb]
  | exec_Mbuiltin s f sp rs m ef args res c vargs t v rs' m' hargs hext hrs =>
    simp only [Runner.next, builtinArguments_complete hargs, bind, pure, Option.bind] at h
    split at h <;> try contradiction
    rename_i hc
    cases ok.call hext hc
    cases h
    rw [hrs]
  | exec_function_external s fb rs m t rs' ef args v m' fn hargs hext hrs =>
    simp only [Runner.next, fn, outgoingArguments_complete hargs, bind, pure, Option.bind] at h
    split at h <;> try contradiction
    rename_i hc
    cases ok.call hext hc
    cases h
    rw [hrs]
  | exec_function_internal s fb rs m f m₁ m₂ m₃ b rs' fn ha h₂ h₃ hrs =>
    simp only [Runner.next, fn, ha, enter_complete h₂ h₃] at h
    cases h
    rw [hrs]
  | exec_return => cases h; rfl
  | exec_Mlabel => cases h; rfl
  | exec_Mcond_true _ _ _ _ _ _ _ _ _ _ _ _ h₁ fn h₂ h₃ =>
    simp only [Runner.next, h₁, code fn, h₂, bind, pure, Option.bind, if_true] at h
    cases h
    rw [h₃]
  | exec_Mcond_false _ _ _ _ _ _ _ _ _ _ h₁ h₂ =>
    simp only [Runner.next, h₁, bind, pure, Option.bind] at h
    cases h
    rw [h₂]
  | exec_Mtailcall _ _ _ _ _ _ _ _ _ _ _ _ h₁ fn _ _ h₂ =>
    simp only [Runner.next, h₁, code fn, h₂, bind, pure, Option.bind] at h
    cases h
    rfl
  | exec_Mreturn _ _ _ _ _ _ _ _ _ fn _ _ h₂ =>
    simp only [Runner.next, code fn, h₂, bind, pure, Option.bind] at h
    cases h
    rfl
  | exec_Mgoto _ _ _ _ _ _ _ _ _ fn h₂ =>
    simp only [Runner.next, code fn, h₂, bind, pure, Option.bind] at h
    cases h
    rfl
  | exec_Mjumptable _ _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ fn h₃ h₄ =>
    simp only [Runner.next, h₁, h₂, code fn, h₃, bind, pure, Option.bind] at h
    cases h
    rw [h₄]
  | exec_Mgetstack _ _ _ _ _ _ _ _ _ _ h₁ =>
    simp only [Runner.next, h₁, bind, pure, Option.bind] at h
    cases h
    rfl
  | exec_Msetstack _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ =>
    simp only [Runner.next, h₁, bind, pure, Option.bind] at h
    cases h
    rw [h₂]
  | exec_Mgetparam _ _ _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ =>
    simp only [Runner.next, h₁, bind, pure, Option.bind] at h
    cases h
    rw [h₂]
  | exec_Mop _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ =>
    simp only [Runner.next, h₁, bind, pure, Option.bind] at h
    cases h
    rw [h₂]
  | exec_Mload _ _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ h₃ =>
    simp only [Runner.next, h₁, h₂, bind, pure, Option.bind] at h
    cases h
    rw [h₃]
  | exec_Mstore _ _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ h₃ =>
    simp only [Runner.next, h₁, h₂, bind, pure, Option.bind] at h
    cases h
    rw [h₃]

/-! ## The run -/

/-- The registers in an array. `next` stores them as a chain of closures. -/
@[noinline] def tabulate (rs : regset) : Array Val := (all_mregs.map rs).toArray

@[noinline] def fromTable (table : Array Val) : regset := fun r => table.getD r.ctorIdx .Vundef

omit [Caller] in
omit [ExternalCalls] in
theorem fromTable_tabulate (rs : regset) : fromTable (tabulate rs) = rs := by
  funext r
  have h : all_mregs[r.ctorIdx]? = some r := by cases r <;> rfl
  simp [fromTable, tabulate, h]

@[noinline] def compact : Mach.State → Mach.State
  | .State s fb sp c rs m => .State s fb sp c (fromTable (tabulate rs)) m
  | .Callstate s fb rs m => .Callstate s fb (fromTable (tabulate rs)) m
  | .Returnstate s rs m => .Returnstate s (fromTable (tabulate rs)) m

omit [Caller] in
omit [ExternalCalls] in
theorem compact_eq (s : Mach.State) : compact s = s := by
  cases s <;> simp only [compact, fromTable_tabulate]

omit [ExternalCalls] in
/-- `frameBytes` without the program. -/
def Runner.frame (K : Runner) (fb : Block) : Int :=
  match K.code fb with
  | some f => f.fn_stacksize + extra K.abi f.fn_sig
  | none => 0

/-- `u` bytes are in use by the callers in `s`. This is the number for the
    next state. -/
def Runner.callers (K : Runner) (u : Int) : Mach.State → Int
  | .State _ fb _ (.Mcall .. :: _) _ _ => K.frame fb + u
  | .Returnstate (.Stackframe fb .. :: _) _ _ => u - K.frame fb
  | _ => u

def Runner.used (K : Runner) (u : Int) : Mach.State → Int
  | .State _ fb _ _ _ _ => K.frame fb + u
  | _ => u

/-- The most stack in use from `s` to the end of the program, or `most`, if
    that is more. -/
def Runner.peak (K : Runner) : Nat → Int → Int → Mach.State → Option Int
  | 0, _, _, _ => none
  | n + 1, u, most, s =>
    let most := max most (K.used u s)
    match s with
    | .Returnstate [] _ _ => some most
    | s => match K.next s with
      | some s' => K.peak n (K.callers u s) most (if n % 8 = 0 then compact s' else s')
      | none => none

def frames : Mach.State → List Stackframe
  | .State s .. | .Callstate s .. | .Returnstate s .. => s

variable {p : Mach.program}

omit [Caller] in
omit [ExternalCalls] in
theorem Runner.frame_eq (hK : K.ge = LCC.Genv.globalenv p) (fb : Block) : K.frame fb = frameBytes K.abi p fb := by
  unfold frame code frameBytes
  rw [hK]
  cases LCC.Genv.find_funct_ptr (LCC.Genv.globalenv p) fb with
  | none => rfl
  | some f => cases f <;> rfl

omit [Caller] in
omit [ExternalCalls] in
theorem Runner.used_eq (hK : K.ge = LCC.Genv.globalenv p) {s : Mach.State} {u : Int} (hu : u = stackBytes K.abi p (frames s)) :
    K.used u s = usage K.abi p s := by
  subst hu
  cases s <;> simp only [used, usage, frames, K.frame_eq hK]

theorem Runner.callers_step {rao : Mach.Function → Mach.code → Ptrofs → Prop} (hK : K.ge = LCC.Genv.globalenv p)
    {s s' : Mach.State} {t : Trace} {u : Int} (st : Mach.Step K.abi rao K.ge s t s')
    (hu : u = stackBytes K.abi p (frames s)) : K.callers u s = stackBytes K.abi p (frames s') := by
  subst hu
  cases st with
  | exec_Mcall => simp only [callers, frames, stackBytes, K.frame_eq hK]
  | exec_return => simp only [callers, frames, stackBytes, K.frame_eq hK]; omega
  | exec_function_internal | exec_function_external | exec_Mlabel | exec_Mgetstack | exec_Msetstack
  | exec_Mgetparam | exec_Mop | exec_Mload | exec_Mstore | exec_Mtailcall | exec_Mbuiltin | exec_Mgoto
  | exec_Mcond_true | exec_Mcond_false | exec_Mjumptable | exec_Mreturn => rfl

omit [ExternalCalls] in
theorem Runner.peak_most {n : Nat} {u most b : Int} {s : Mach.State} (h : K.peak n u most s = some b) :
    max most (K.used u s) ≤ b := by
  induction n generalizing u most s with
  | zero => contradiction
  | succ n ih =>
    unfold Runner.peak at h
    dsimp only at h
    split at h
    · cases h
      exact Int.le_refl _
    · split at h <;> try contradiction
      exact Int.le_trans (Int.le_max_left ..) (ih h)

/-- `peak` bounds the stack in all states that the program can reach. -/
theorem Runner.Valid.peak (ok : K.Valid syms) (hK : K.ge = LCC.Genv.globalenv p) {s s' : Mach.State} {t : Trace}
    (run : Star (Mach.Step K.abi (returnSite syms K.abi)) K.ge s t s') :
    ∀ {n : Nat} {u most b : Int}, K.peak n u most s = some b → u = stackBytes K.abi p (frames s) → WfState K.ge s →
      usage K.abi p s' ≤ b := by
  induction run with
  | refl s =>
    intro n u most b h hu _
    rw [← K.used_eq hK hu]
    exact Int.le_trans (Int.le_max_right ..) (K.peak_most h)
  | @step s s₁ s' t₁ _ _ st _ _ ih =>
    intro n u most b h hu wf
    cases n with
    | zero => contradiction
    | succ n =>
      unfold Runner.peak at h
      dsimp only at h
      split at h
      · cases st
      · split at h <;> try contradiction
        rename_i s₂ hs
        cases ok.only st wf hs
        have e : (if n % 8 = 0 then compact s₁ else s₁) = s₁ := by split <;> simp only [compact_eq]
        rw [e] at h
        exact ih h (K.callers_step hK st hu) (wf_step _ _ _ st wf)

/-! ## Whole programs -/

/-- The runner for a program and its external functions. -/
def runner (abi : Archi.AbiKind) (syms : Symbols) (call : ExternalFunction → List Val → Mem → Option (Val × Mem))
    (p : Mach.program) : Runner :=
  let ge := LCC.Genv.globalenv p
  let table := PTree.map1 (fun
    | .Gfun (.Internal f) => returns syms abi f
    | _ => []) ge.genv_defs
  { abi, ge, call, back := fun fb n => (PTree.get fb table).bind (List.lookup n) }

omit [Caller] in
omit [ExternalCalls] in
theorem mem_of_lookup {n : Nat} {ra : Ptrofs} {l : List (Nat × Ptrofs)} (h : l.lookup n = some ra) : (n, ra) ∈ l := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    obtain ⟨k, x⟩ := a
    unfold List.lookup at h
    split at h
    · rename_i e
      cases h
      cases beq_iff_eq.mp e
      exact .head _
    · exact .tail _ (ih h)

omit [Caller] in
theorem runner_valid {abi : Archi.AbiKind} {call : ExternalFunction → List Val → Mem → Option (Val × Mem)}
    (hc : ∀ {ef ge vs m t v m' r}, external_call ef ge vs m t v m' → call ef vs m = some r → r = (v, m')) :
    (runner abi syms call p).Valid syms where
  call := hc
  back := by
    intro fb f c ra ra' code tail h back
    obtain ⟨l, hl, h'⟩ := Option.bind_eq_some_iff.mp back
    rw [PTree.gmap1] at hl
    unfold Runner.code at code
    split at code <;> cases code
    rename_i fn
    have get : PTree.get fb (LCC.Genv.globalenv p).genv_defs = some (.Gfun (.Internal f)) :=
      LCC.Genv.find_funct_ptr_iff.mp fn
    rw [get] at hl
    cases hl
    exact returns_unique (mem_of_lookup h') rfl tail h

/-- The most stack bytes that `p` uses. There is no result if the program
    does not end in `fuel` steps, or does something that `next` does not
    know. -/
def stackPeak (abi : Archi.AbiKind) (syms : Symbols) (call : ExternalFunction → List Val → Mem → Option (Val × Mem))
    (fuel : Nat) (p : Mach.program) : Option Int := do
  let K := runner abi syms call p
  let m ← LCC.Genv.init_mem p
  let fb ← LCC.Genv.find_symbol K.ge p.prog_main
  K.peak fuel 0 0 (.Callstate [] fb (Regmap.init .Vundef) m)

theorem stackPeak_fits {abi : Archi.AbiKind} {call : ExternalFunction → List Val → Mem → Option (Val × Mem)} {fuel : Nat} {N b : Int}
    (hc : ∀ {ef ge vs m t v m' r}, external_call ef ge vs m t v m' → call ef vs m = some r → r = (v, m'))
    (h : stackPeak abi syms call fuel p = some b) (le : b ≤ N) : 0 ≤ N ∧ Fits abi syms N p := by
  obtain ⟨m, init, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨fb, sym, h⟩ := Option.bind_eq_some_iff.mp h
  refine ⟨Int.le_trans (Int.le_trans (Int.le_max_left ..) (Runner.peak_most h)) le, fun s₀ t s start run => ?_⟩
  have wf := wf_initial p start
  cases start with
  | initial_state_intro fb' m' init' sym' =>
    cases init.symm.trans init'
    cases sym.symm.trans sym'
    exact Int.le_trans ((runner_valid hc).peak rfl run h rfl wf) le

end LCC.AArch64.Expand
