/-
  Direct statement conversion for closed int bodies. The actual converter
  traverses the else branch before the then branch, which determines the
  final diagnostic location. Executed control flow follows Csem instead.
-/
import LCC.Cfrontend.C2CDirect

namespace LCC.Cfrontend.C2CProof.Direct
open Ctypes Csyntax Cop Cparser

inductive ClosedStmt : C.stmt → Prop where
  | skip (loc) : ClosedStmt (.mk .Sskip loc)
  | discard (loc) {a} : ClosedInt a → ClosedStmt (.mk (.Sdo a) loc)
  | ret (loc) {a} : ClosedInt a → ClosedStmt (.mk (.Sreturn (some a)) loc)
  | seq (loc) {s t} : ClosedStmt s → ClosedStmt t → ClosedStmt (.mk (.Sseq s t) loc)
  | branch (loc) {a s t} : ClosedInt a → ClosedStmt s → ClosedStmt t →
      ClosedStmt (.mk (.Sif a s t) loc)

def observed (m : Mem) : CSemantics.Outcome → Outcome
  | .normal _ => .normal m
  | .returned v => .returned (.Vint v) m

/-- No checker premise. The body has no locals to deallocate and returns int. -/
structure StmtCorrect (s : C.stmt) (t : statement) (last : C.location) : Prop where
  convert : ∀ env, C2C.convertStmt env s = (do C2C.updateLoc last; pure t)
  eval : ∀ (ρ : CSemantics.Store) (ge : Csem.genv) (f : function) (m : Mem),
    f.fn_return = type_int32s →
    evalStmt ge f Csem.empty_env m t = (CSemantics.evalStmt ρ s).map (observed m)

variable {a : C.exp} {x : expr} {s t : C.stmt} {u v : statement} {l l' : C.location}

/-- Lowering only changes increments and compound assignments. No
    constructor of the direct closed expression language can use them. -/
theorem ClosedInt.lowerEffect (h : ClosedInt a) : CSemantics.lowerEffect a = a := by
  cases h with
  | unary hu _ => cases hu <;> rfl
  | @binary op _ _ _ hop _ _ => cases op <;> first | rfl | contradiction
  | _ => rfl

private theorem discard_src (h : ClosedInt a) (ρ : CSemantics.Store) :
    CSemantics.execExp ρ a = (CSemantics.evalExp (CSemantics.read ρ) a).map (fun _ => ρ) := by
  have notAssign : ∀ id rhs, a ≠ node (.EBinop .Oassign (node (.EVar id)) rhs intTy) := by
    intro id rhs eq
    rw [eq] at h
    cases h
    contradiction
  rw [CSemantics.execExp, h.lowerEffect]
  unfold CSemantics.execCore
  split
  · exact False.elim (notAssign _ _ (by first | assumption | rfl))
  · cases CSemantics.evalExp (CSemantics.read ρ) a <;> rfl

private theorem discard_tgt (hx : assignment x = false) (ge : Csem.genv) (m : Mem) :
    evalDiscard ge Csem.empty_env m x =
      (evalPure ge Csem.empty_env m x).map (fun _ => m) := by
  unfold evalDiscard
  split
  · contradiction
  · contradiction
  · contradiction
  · cases evalPure ge Csem.empty_env m x <;> rfl

theorem StmtCorrect.skip (loc : C.location) :
    StmtCorrect (.mk .Sskip loc) .Sskip loc := by
  constructor
  · intro env
    rw [C2C.convertStmt]
    rfl
  · intro ρ ge f m _
    rw [evalStmt, CSemantics.evalStmt]
    rfl

theorem StmtCorrect.discard (loc : C.location) (ha : ClosedInt a) (h : Correct a x) :
    StmtCorrect (.mk (.Sdo a) loc) (.Sdo x) loc := by
  constructor
  · intro env
    have check : Ctyping.sdo x = .ok (.Sdo x) := by
      unfold Ctyping.sdo
      rw [h.rval]
      rfl
    rw [C2C.convertStmt, h.convert env]
    change (do C2C.updateLoc loc; C2C.swrap (Ctyping.sdo x)) = _
    rw [check]
    rfl
  · intro ρ ge f m _
    rw [evalStmt, CSemantics.evalStmt, discard_src ha, discard_tgt h.noAssign,
      h.eval (CSemantics.read ρ)]
    cases CSemantics.evalExp (CSemantics.read ρ) a <;> rfl

theorem StmtCorrect.ret (loc : C.location) (h : Correct a x) :
    StmtCorrect (.mk (.Sreturn (some a)) loc) (.Sreturn (some x)) loc := by
  constructor
  · intro env
    rw [C2C.convertStmt, h.convert env]
    rfl
  · intro ρ ge f m hf
    rw [evalStmt, CSemantics.evalStmt, h.eval (CSemantics.read ρ), h.ty, hf]
    cases CSemantics.evalExp (CSemantics.read ρ) a <;> rfl

theorem StmtCorrect.seq (loc : C.location) (hs : StmtCorrect s u l) (ht : StmtCorrect t v l') :
    StmtCorrect (.mk (.Sseq s t) loc) (.Ssequence u v) l' := by
  constructor
  · intro env
    rw [C2C.convertStmt, hs.convert env, ht.convert env]
    rfl
  · intro ρ ge f m hf
    rw [evalStmt, CSemantics.evalStmt, hs.eval ρ ge f m hf]
    cases CSemantics.evalStmt ρ s with
    | none => rfl
    | some out =>
      cases out with
      | returned => rfl
      | normal σ => exact ht.eval σ ge f m hf

theorem StmtCorrect.branch (loc : C.location) (h : Correct a x)
    (hs : StmtCorrect s u l) (ht : StmtCorrect t v l') :
    StmtCorrect (.mk (.Sif a s t) loc) (.Sifthenelse x u v) l := by
  constructor
  · intro env
    have check : Ctyping.sifthenelse x u v = .ok (.Sifthenelse x u v) := by
      unfold Ctyping.sifthenelse
      rw [h.rval, h.ty]
      rfl
    rw [C2C.convertStmt, h.convert env, hs.convert env, ht.convert env]
    change (do C2C.updateLoc l; C2C.swrap (Ctyping.sifthenelse x u v)) = _
    rw [check]
    rfl
  · intro ρ ge f m hf
    rw [evalStmt, CSemantics.evalStmt, h.eval (CSemantics.read ρ), h.ty]
    cases CSemantics.evalExp (CSemantics.read ρ) a with
    | none => rfl
    | some n =>
      have hb : bool_val (.Vint n) type_int32s m = some (!(n == I32.zero)) := rfl
      cases hn : n == I32.zero <;> simp [hb, hn] <;> simp at hn <;> simp [hn]
      · exact hs.eval ρ ge f m hf
      · exact ht.eval ρ ge f m hf


theorem ClosedStmt.correct (h : ClosedStmt s) : ∃ u loc, StmtCorrect s u loc := by
  induction h with
  | skip loc => exact ⟨_, _, StmtCorrect.skip loc⟩
  | discard loc ha =>
    obtain ⟨_, hx⟩ := ha.correct
    exact ⟨_, _, StmtCorrect.discard loc ha hx⟩
  | ret loc ha =>
    obtain ⟨_, hx⟩ := ha.correct
    exact ⟨_, _, StmtCorrect.ret loc hx⟩
  | seq loc _ _ ihs iht =>
    obtain ⟨_, _, hs⟩ := ihs
    obtain ⟨_, _, ht⟩ := iht
    exact ⟨_, _, StmtCorrect.seq loc hs ht⟩
  | branch loc ha _ _ ihs iht =>
    obtain ⟨_, hx⟩ := ha.correct
    obtain ⟨_, _, hs⟩ := ihs
    obtain ⟨_, _, ht⟩ := iht
    exact ⟨_, _, StmtCorrect.branch loc hx hs ht⟩

def main (stamp : Nat) (s : C.stmt) : C.fundef :=
  ⟨.Storage_default, false, ⟨"main", stamp⟩, [], intTy, [], false, [], s⟩

def entry (u : statement) : function :=
  ⟨type_int32s, cc_default, [], [], u⟩

theorem StmtCorrect.entry_eval {r : Int32} (h : StmtCorrect s u l)
    (hs : CSemantics.evalStmt [] s = some (.returned r)) (ge : Csem.genv) (m : Mem) :
    evalEntry ge m (entry u) = some r := by
  have he := h.eval [] ge (entry u) m rfl
  rw [hs] at he
  unfold evalEntry
  rw [if_pos (by exact ⟨rfl, List.nodup_nil⟩)]
  change (match evalStmt ge (entry u) Csem.empty_env m u with
    | some (.returned (.Vint x) _) => some x
    | _ => none) = some r
  rw [he]
  rfl

theorem StmtCorrect.entry_exits [ExternalCalls] {r : Int32} (h : StmtCorrect s u l)
    (hs : CSemantics.evalStmt [] s = some (.returned r)) (ge : Csem.genv) (m : Mem) :
    Exits ge r (.Callstate (.Internal (entry u)) [] .Kstop m) :=
  evalEntry_exits (h.entry_eval hs ge m)

/-- All compiler bookkeeping may evolve. The actual function, atom and
    diagnostics are fixed independently of the debug callback implementation. -/
theorem StmtCorrect.convertMain (h : StmtCorrect s u l)
    (stamp : Nat) (loc : C.location) (env : Env.t)
    (st : C2C.State) (d : Diagnostics.DiagState) :
    ∃ st', C2C.convertFundef loc env (main stamp s) st d =
      .ok ((((Atoms.intern_string st.atoms "main").1, .Gfun (.Internal (entry u))), st'), d) ∧
      st'.atoms = (Atoms.intern_string st.atoms "main").2 ∧
      st'.flags = st.flags ∧ st'.stringTable = st.stringTable ∧
      st'.wstringTable = st.wstringTable := by
  unfold C2C.convertFundef
  dsimp only [main]
  rw [h.convert env]
  have hcomp : Cutil.is_composite_type env intTy = false := rfl
  have hcheck : C2C.checkFunctionType env intTy (some []) = pure () := by
    simp [C2C.checkFunctionType, C2C.checkResultType, hcomp]
    rfl
  have hret : C2C.convertTyp env intTy = pure type_int32s := rfl
  rw [hcheck, hret]
  cases hg : st.flags.option_g <;> simp [C2C.DebugCallbacks.atom_global, C2C.runDebugCallback, C2C.getFlags,
    C2C.updateFunction, C2C.updateLoc, C2C.intern_string, C2C.add_decl_atom,
    StateT.bind, bind, StateT.pure, pure, StateT.get, get, getThe, MonadStateOf.get, StateT.set, set,
    modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, Except.bind, Except.pure, hg, entry]
  all_goals exact ⟨_, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl⟩


def unit (stamp : Nat) (loc : C.location) (s : C.stmt) : C.program :=
  [⟨.Gfundef (main stamp s), loc⟩]

theorem unit_eval {stamp : Nat} {loc : C.location} {r : Int32} :
    CSemantics.evalProgram (unit stamp loc s) = some r ↔
      CSemantics.evalStmt [] s = some (.returned r) := by
  change (do
    let .returned y ← CSemantics.evalStmt [] s | none
    return y) = some r ↔ _
  cases CSemantics.evalStmt [] s with
  | none => simp
  | some out => cases out <;> simp

def FunctionsOnly (defs : List (Ident × C2C.globdef)) : Prop :=
  ∀ id v, (id, Globdef.Gvar v) ∉ defs

/-- An unrestricted prefix of functions can precede the converted entry.
    Resolve the actual last definition and construct the initial memory. -/
theorem function_initial {f : function} {p : Csyntax.program} {defs : List (Ident × C2C.globdef)}
    (ht : type_of_fundef (.Internal f) = .Tfunction [] type_int32s cc_default)
    (hf : FunctionsOnly defs)
    (hd : p.prog_defs = defs ++ [(p.prog_main, .Gfun (.Internal f))]) :
    ∃ m, Csem.initial_state p (.Callstate (.Internal f) [] .Kstop m) := by
  obtain ⟨m, hm⟩ := Genv.init_mem_exists (program_of_program p) (by
    intro id v hv
    change (id, Globdef.Gvar v) ∈ p.prog_defs at hv
    simp [hd] at hv
    exact False.elim (hf id v hv))
  let ge := Genv.add_globals (Genv.empty_genv p.prog_public) defs
  have he : (Csem.globalenv p).genv_genv =
      Genv.add_global ge (p.prog_main, .Gfun (.Internal f)) := by
    change Genv.add_globals (Genv.empty_genv p.prog_public) p.prog_defs = _
    rw [hd, Genv.add_globals_append]
    rfl
  refine ⟨m, .initial_state_intro ge.genv_next _ _ hm ?_ ?_ ht⟩
  · rw [he]
    exact PTree.gss _ _ _
  · rw [he]
    apply Genv.find_funct_ptr_iff.mpr
    exact PTree.gss _ _ _

theorem entry_initial {p : Csyntax.program} {defs : List (Ident × C2C.globdef)}
    (hf : FunctionsOnly defs)
    (hd : p.prog_defs = defs ++ [(p.prog_main, .Gfun (.Internal (entry u)))]) :
    ∃ m, Csem.initial_state p (.Callstate (.Internal (entry u)) [] .Kstop m) :=
  function_initial rfl hf hd

/-- Direct semantic preservation of the converted definition in any
    functions-only unit whose final definition is installed as main. -/
theorem convertFundef_correct [ExternalCalls] {stamp : Nat} {loc : C.location} {r : Int32}
    (h : ClosedStmt s) (hv : CSemantics.evalProgram (unit stamp loc s) = some r)
    (env : Env.t) (st : C2C.State) (d : Diagnostics.DiagState) :
    ∃ gd st', C2C.convertFundef loc env (main stamp s) st d =
        .ok ((((Atoms.intern_string st.atoms "main").1, gd), st'), d) ∧
      ∀ (p : Csyntax.program) defs, FunctionsOnly defs →
        p.prog_defs = defs ++ [(p.prog_main, gd)] →
        ∀ beh, ProgramBehaves (Csem.semantics p) beh ↔ beh = .Terminates E0 r := by
  obtain ⟨u, last, hu⟩ := h.correct
  obtain ⟨st', hc, _⟩ := hu.convertMain stamp loc env st d
  refine ⟨_, st', hc, ?_⟩
  intro p defs hf hd
  obtain ⟨m, hm⟩ := entry_initial hf hd
  exact Exits.program hm (hu.entry_exits (unit_eval.mp hv) _ m)

end LCC.Cfrontend.C2CProof.Direct
