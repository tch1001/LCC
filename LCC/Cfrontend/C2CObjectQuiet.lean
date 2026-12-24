/-
  A typed run without external functions has no events. Only the model of
  an external function can put an event into a log.
-/
import LCC.Cparser.ObjectLocal
import LCC.Cfrontend.C2CObjectReach
import LCC.Cparser.ObjectLink

namespace LCC.Cfrontend.C2CProof.Objects
open Cparser
open Cparser.CSemantics.Objects hiding Local World Room join After
open Cparser.CSemantics.Scalars (select holds Target)

/-- Every result comes without events. -/
def Quiet {α : Type} (c : Option (Out α)) : Prop := ∀ a m L, c = some (a, m, L) → events L = []

variable {α β γ : Type} {X Y : Log}

theorem Quiet.none : Quiet (none : Option (Out α)) := fun _ _ _ h => nomatch h

theorem Quiet.done {a : α} {m : Mem} (h : events X = []) : Quiet (some (a, m, X)) := fun _ _ _ e => by
  cases e; exact h

theorem Quiet.bind {c : Option (Out α)} {k : Out α → Option (Out β)} (hc : Quiet c)
    (hk : ∀ a m X, events X = [] → Quiet (k (a, m, X))) : Quiet (c.bind k) := fun b m L e => by
  obtain ⟨⟨a, m, X⟩, h, e⟩ := Option.bind_eq_some_iff.mp e
  exact hk a m X (hc a m X h) b _ L e

theorem Quiet.fixed {c : Option γ} {k : γ → Option (Out β)} (hk : ∀ a, c = some a → Quiet (k a)) :
    Quiet (c.bind k) := fun b m L e => by
  obtain ⟨a, h, e⟩ := Option.bind_eq_some_iff.mp e
  exact hk a h b m L e

theorem events_span (k : Touch) (b : Block) (o : Ptrofs) (n : Int) : events (span k b o n) = [] := rfl

/-- The log of a finished computation, from the logs of its parts. -/
macro "calm" : tactic => `(tactic| first
  | exact Quiet.none
  | exact Quiet.done rfl
  | exact Quiet.done (by assumption)
  | exact Quiet.done (by simp only [events_append, events_settle, events_span, List.append_nil, *]))

variable {K : Composites} {φ : Oracle} {Γ : Ctx} {R : Ctypes.type}

theorem fetch_quiet {t : Ctypes.type} {m : Mem} {i : Item} {v : Val} (h : fetch K t m i = some (v, X)) :
    events X = [] := by
  unfold fetch at h
  split at h
  · cases h; rfl
  · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    cases h; rfl
  · split at h
    · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      cases h; rfl
    · cases h; rfl
    · cases h; rfl
    · contradiction

theorem assign_quiet {t : Ctypes.type} {b : Block} {o : Ptrofs} {v : Val} {m : Mem} :
    Quiet (assign K t b o v m) := by
  unfold assign
  split
  · exact .fixed fun _ _ => .fixed fun _ _ => .done rfl
  · split
    · exact .fixed fun _ _ => .fixed fun _ _ => .fixed fun _ _ => .done rfl
    · exact .none
  · exact .none

theorem store_quiet {t : Ctypes.type} {i : Item} {v : Val} {m : Mem} : Quiet (store K t i v m) := by
  unfold store
  split
  · exact .bind assign_quiet fun _ _ _ _ => by dsimp only; calm
  · split
    · exact .fixed fun _ _ => .fixed fun _ _ => .fixed fun _ _ => .done rfl
    · exact .none
  · exact .none

theorem load_quiet {t : Ctypes.type} {r : Option (Out Item)} (h : Quiet r) : Quiet (load K t r) :=
  .bind h fun _ _ _ _ => .fixed fun _ hf => by
    have := fetch_quiet hf
    calm

theorem rvalue_quiet {t : Ctypes.type} {r : Option (Out Item)} (h : Quiet r) : Quiet (rvalue K t r) :=
  .bind (load_quiet h) fun v m X _ => by
    rw [use_bind]
    exact .fixed fun _ hf => by
      have := events_look hf
      calm

theorem operand_quiet {s t : Ctypes.type} {r : Option (Out Item)} (h : Quiet r) : Quiet (operand K s t r) := by
  unfold operand
  split
  · exact rvalue_quiet h
  · exact load_quiet h

theorem evalUnary_quiet {op : C.unary_operator} {t : Ctypes.type} {r : Option (Out Item)} (h : Quiet r) :
    Quiet (evalUnary K op t r) := by
  unfold evalUnary
  split
  · exact .bind (load_quiet h) fun _ _ _ _ => .fixed fun _ _ => by calm
  · refine .bind h fun i _ _ _ => ?_
    cases i <;> dsimp only <;> calm
  · refine .bind h fun i _ _ _ => ?_
    cases i
    · exact .fixed fun _ _ => by calm
    · exact .none
    · exact .none
  · refine .bind (load_quiet h) fun v _ _ _ => ?_
    cases v with
    | Vptr b o =>
      dsimp only
      split
      · exact .fixed fun _ _ => by calm
      · exact .none
    | _ => exact .none
  · split
    · exact .bind (rvalue_quiet h) fun _ _ _ _ => .fixed fun _ _ => by calm
    · exact .bind (load_quiet h) fun _ _ _ _ => by dsimp only; calm
    · refine .bind h fun i _ _ _ =>
        .fixed fun _ hf => .fixed fun _ _ => .bind store_quiet fun _ _ _ _ => .fixed fun _ _ => ?_
      have := fetch_quiet hf
      calm
    · exact .none

theorem evalSecond_quiet {t : Ctypes.type} {r : Option (Out Item)} (hX : events X = []) (h : Quiet r) :
    Quiet (evalSecond K t X r) :=
  .bind (rvalue_quiet h) fun _ _ _ _ => .fixed fun _ _ => by calm

theorem evalBinary_quiet {op : C.binary_operator} {s t : Ctypes.type} {u : Option Ctypes.type}
    {l : Option (Out Item)} {r : Mem → Option (Out Item)} (h : Quiet l) (k : ∀ m, Quiet (r m)) :
    Quiet (evalBinary K op s t u l r) := by
  unfold evalBinary
  split
  · exact .bind (load_quiet h) fun _ _ _ _ => .bind (rvalue_quiet (k _)) fun _ _ _ _ =>
      .fixed fun _ _ => .fixed fun _ _ => .fixed fun _ _ => by calm
  · split
    · exact .bind (rvalue_quiet h) fun _ _ _ _ => .bind (rvalue_quiet (k _)) fun _ _ _ _ =>
        .fixed fun _ _ => .fixed fun _ _ => by calm
    · exact .bind (load_quiet h) fun _ _ _ _ => .bind (load_quiet (k _)) fun _ _ _ _ => by
        dsimp only; calm
    · refine .bind (rvalue_quiet h) fun _ _ _ hX => .fixed fun b _ => ?_
      cases b
      · exact .done (by rw [events_settle, hX])
      · exact evalSecond_quiet hX (k _)
    · refine .bind (rvalue_quiet h) fun _ _ _ hX => .fixed fun b _ => ?_
      cases b
      · exact evalSecond_quiet hX (k _)
      · exact .done (by rw [events_settle, hX])
    · exact .bind h fun _ _ _ _ => .bind (rvalue_quiet (k _)) fun _ _ _ _ => .fixed fun _ _ =>
        .fixed fun _ _ => .bind store_quiet fun _ _ _ _ => .fixed fun _ _ => by calm
    · refine .bind h fun _ _ _ _ => .bind (rvalue_quiet (k _)) fun _ _ _ _ => .fixed fun _ hf =>
        .fixed fun _ _ => .fixed fun _ _ => .fixed fun _ _ => .fixed fun _ _ =>
        .bind store_quiet fun _ _ _ _ => .fixed fun _ _ => ?_
      have := fetch_quiet hf
      calm
    · exact .none

theorem converted_quiet {s t : Ctypes.type} {r : Option (Out Item)} (h : Quiet r) :
    Quiet (converted K s t r) :=
  .bind (operand_quiet h) fun _ _ _ _ => .fixed fun _ _ => by calm

theorem evalConditional_quiet {q s t u : Ctypes.type} {c : Option (Out Item)}
    {a b : Mem → Option (Out Item)} (h : Quiet c) (ha : ∀ m, Quiet (a m)) (hb : ∀ m, Quiet (b m)) :
    Quiet (evalConditional K q s t u c a b) := by
  unfold evalConditional
  refine .bind (rvalue_quiet h) fun _ _ _ _ => .fixed fun b _ => ?_
  cases b
  · exact .bind (converted_quiet (hb _)) fun _ _ _ _ => by dsimp only; calm
  · exact .bind (converted_quiet (ha _)) fun _ _ _ _ => by dsimp only; calm

/-- The functions that an oracle runs have no events. -/
def QuietOracle (φ : Oracle) : Prop := ∀ b t vs m, Quiet (φ b t vs m)

theorem evalCall_quiet (hφ : QuietOracle φ) {t : Ctypes.type} {f : Option (Out Item)}
    {args : Mem → List Ctypes.type → Option (Out (List Val))} (h : Quiet f)
    (ha : ∀ m ts, Quiet (args m ts)) : Quiet (evalCall K φ t f args) := by
  unfold evalCall
  refine .bind (load_quiet h) fun v _ _ _ => ?_
  cases v with
  | Vptr b o =>
    refine .fixed fun _ _ => ?_
    split
    · exact .bind (ha _ _) fun _ _ _ _ => .fixed fun _ _ => .bind (hφ _ _ _ _) fun _ _ _ _ => by
        dsimp only; calm
    · exact .none
  | _ => exact .none

theorem evalMore_quiet {r : Option (Out Val)} {rs : Mem → Option (Out (List Val))} (h : Quiet r)
    (k : ∀ m, Quiet (rs m)) : Quiet (evalMore r rs) :=
  .bind h fun _ _ _ _ => .bind (k _) fun _ _ _ _ => .fixed fun _ _ => by calm

mutual
theorem eval_quiet (hφ : QuietOracle Γ.call) : ∀ e m, Quiet (eval Γ m e)
  | .mk d ty, m => by
      cases d with
      | EConst c =>
        cases c <;> simp only [eval] <;> first | exact .done rfl | exact .fixed fun _ _ => .done rfl
      | ESizeof t => simp only [eval]; exact .fixed fun _ _ => .done rfl
      | EAlignof t => simp only [eval]; exact .fixed fun _ _ => .done rfl
      | EVar id => simp only [eval]; exact .fixed fun _ _ => .done rfl
      | EUnop op e => simp only [eval]; exact .fixed fun _ _ => evalUnary_quiet (eval_quiet hφ e m)
      | EBinop op a b u =>
        simp only [eval]
        exact .fixed fun _ _ => .fixed fun _ _ => evalBinary_quiet (eval_quiet hφ a m) (eval_quiet hφ b)
      | EConditional c a b =>
        simp only [eval]
        exact .fixed fun _ _ => .fixed fun _ _ => .fixed fun _ _ => .fixed fun _ _ =>
          evalConditional_quiet (eval_quiet hφ c m) (eval_quiet hφ a) (eval_quiet hφ b)
      | ECast t e =>
        simp only [eval]
        exact .fixed fun _ _ => .fixed fun _ _ =>
          .bind (converted_quiet (eval_quiet hφ e m)) fun _ _ _ _ => by dsimp only; calm
      | ECompound => simp only [eval]; exact .none
      | ECall f args =>
        simp only [eval]
        exact .fixed fun _ _ => .fixed fun us _ =>
          evalCall_quiet hφ (eval_quiet hφ f m) fun m ts => evalArgs_quiet hφ args (ts ++ us) m

theorem evalArgs_quiet (hφ : QuietOracle Γ.call) : ∀ es ts m, Quiet (evalArgs Γ m es ts)
  | [], [], _ => by simp only [evalArgs]; exact .done rfl
  | a :: as, t :: ts, m => by
      simp only [evalArgs]
      exact .fixed fun _ _ => evalMore_quiet (converted_quiet (eval_quiet hφ a m)) (evalArgs_quiet hφ as ts)
  | [], _ :: _, _ => by simp only [evalArgs]; exact .none
  | _ :: _, [], _ => by simp only [evalArgs]; exact .none
end

theorem value_quiet (hφ : QuietOracle Γ.call) (e : C.exp) (m : Mem) : Quiet (value Γ m e) :=
  .fixed fun _ _ => load_quiet (eval_quiet hφ e m)

theorem valueAt_quiet (hφ : QuietOracle Γ.call) (t : Ctypes.type) (e : C.exp) (m : Mem) :
    Quiet (valueAt Γ t m e) :=
  .fixed fun _ _ => converted_quiet (eval_quiet hφ e m)

theorem test_quiet (hφ : QuietOracle Γ.call) (e : C.exp) (m : Mem) : Quiet (test Γ m e) :=
  .fixed fun _ _ => .bind (rvalue_quiet (eval_quiet hφ e m)) fun _ _ _ _ => .fixed fun _ _ => by calm

/-! ## Statements -/

theorem after_quiet {c : Option (Out α)} (hX : events X = []) (h : Quiet c) :
    Quiet (Cparser.CSemantics.Objects.after X c) :=
  .bind h fun _ _ _ _ => by dsimp only; calm

theorem andThen_quiet {c : Option (Out Flow)} {k : Mem → Option (Out Flow)} (h : Quiet c)
    (hk : ∀ m, Quiet (k m)) : Quiet (c.bind fun r => andThen r k) := by
  refine .bind h fun o _ _ hX => ?_
  cases o with
  | normal => exact after_quiet hX (hk _)
  | _ => exact .done hX

theorem again_quiet {c : Option (Out Flow)} {k : Mem → Option (Out Flow)} (h : Quiet c)
    (hk : ∀ m, Quiet (k m)) : Quiet (c.bind fun r => again r k) := by
  refine .bind h fun o _ _ hX => ?_
  cases o with
  | normal | continued => exact after_quiet hX (hk _)
  | _ => exact .done hX

theorem loop_quiet {head : Mem → Option (Out Bool)} {body : Mem → Option (Out Flow)}
    {next : Mem → Option (Out Unit)} (h : ∀ m, Quiet (head m)) (b : ∀ m, Quiet (body m))
    (k : ∀ m, Quiet (next m)) : ∀ n m, Quiet (loop head body next n m)
  | 0, _ => .none
  | n+1, m => by
      simp only [loop]
      refine .bind (h m) fun x _ _ hX => ?_
      cases x with
      | false => exact .done hX
      | true =>
        exact after_quiet hX (again_quiet (b _) fun m => .bind (k m) fun _ _ _ hY =>
          after_quiet hY (loop_quiet h b k n _))

theorem perform_quiet (hφ : QuietOracle Γ.call) : ∀ es m, Quiet (perform Γ es m)
  | [], _ => .done rfl
  | e :: es, m => .bind (value_quiet hφ e m) fun _ _ _ hX => after_quiet hX (perform_quiet hφ es _)

theorem action_quiet (hφ : QuietOracle Γ.call) (s : C.stmt) (m : Mem) : Quiet (action Γ m s) := by
  unfold action
  split
  · exact .done rfl
  · exact perform_quiet hφ _ _
  · exact .none

theorem switched_quiet {c : Option (Out Flow)} (h : Quiet c) : Quiet (switched <$> c) := by
  intro a m L e
  obtain ⟨⟨o, m', X⟩, hc, e⟩ := Option.map_eq_some_iff.mp e
  have := h _ _ _ hc
  cases o <;> cases e <;> exact this

theorem leave_quiet {bs : List Block} {ss : List C.stmt} {o : Flow} {m : Mem} (h : events X = []) :
    Quiet (leave bs ss (o, m, X)) := by
  unfold leave
  split
  · rename_i he; cases he; exact .done h
  · rename_i he
    cases he
    split
    · exact .none
    · exact .done h
  · rename_i he; cases he; exact .done h

theorem declare_quiet (hφ : QuietOracle Γ.call) (d : C.decl) (m : Mem) : Quiet (declare Γ m d) := by
  unfold declare
  split
  · exact .fixed fun _ _ => .fixed fun _ _ => .done rfl
  · exact .fixed fun _ _ => .fixed fun _ _ => perform_quiet hφ _ _

theorem skip_quiet (m : Mem) : Quiet (some ((), m, [])) := .done rfl

mutual
theorem run_quiet (hφ : QuietOracle Γ.call) (n : Nat) : ∀ s m, Quiet (run Γ R n m s)
  | .mk d l, m => by
      cases d with
      | Sskip | Sbreak | Scontinue | Sgoto => simp only [run]; exact .done rfl
      | Sdo e =>
        simp only [run]
        exact .bind (value_quiet hφ e m) fun _ _ _ hX => .done hX
      | Sdecl d =>
        simp only [run]
        exact .bind (declare_quiet hφ d m) fun _ _ _ hX => .done hX
      | Sreturn e =>
        cases e with
        | none => simp only [run]; exact .fixed fun _ _ => .done rfl
        | some e =>
          simp only [run]
          exact .bind (valueAt_quiet hφ R e m) fun _ _ _ hX => .done hX
      | Slabeled l s => simp only [run]; exact run_quiet hφ n s m
      | Sseq a b => simp only [run]; exact andThen_quiet (run_quiet hφ n a m) (run_quiet hφ n b)
      | Sif e a b =>
        simp only [run]
        refine .bind (test_quiet hφ e m) fun b _ _ hX => after_quiet hX ?_
        cases b
        · exact run_quiet hφ n _ _
        · exact run_quiet hφ n _ _
      | Swhile e b =>
        simp only [run]
        exact loop_quiet (test_quiet hφ e) (run_quiet hφ n b) skip_quiet n m
      | Sdowhile b e =>
        simp only [run]
        exact again_quiet (run_quiet hφ n b m)
          (loop_quiet (test_quiet hφ e) (run_quiet hφ n b) skip_quiet n)
      | Sfor i e j b =>
        simp only [run]
        exact .bind (action_quiet hφ i m) fun _ _ _ hX => after_quiet hX
          (loop_quiet (test_quiet hφ e) (run_quiet hφ n b) (action_quiet hφ j) n _)
      | Sswitch e b =>
        simp only [run]
        refine .bind (value_quiet hφ e m) fun v _ _ hX => .fixed fun _ _ => .fixed fun r _ => ?_
        rcases r with ⟨wide, z⟩
        dsimp only
        cases select wide z b with
        | none => exact .done hX
        | some t => exact after_quiet hX (switched_quiet (resume_quiet hφ n t b _))
      | Sblock ss =>
        simp only [run]
        exact .fixed fun _ _ => .bind (runList_quiet hφ n ss _) fun _ _ _ hX => leave_quiet hX
      | Sasm => simp only [run]; exact .none

theorem runList_quiet (hφ : QuietOracle Γ.call) (n : Nat) : ∀ ss m, Quiet (runList Γ R n m ss)
  | [], m => by simp only [runList]; exact .done rfl
  | s :: ss, m => by
      simp only [runList]; exact andThen_quiet (run_quiet hφ n s m) (runList_quiet hφ n ss)

theorem resume_quiet (hφ : QuietOracle Γ.call) (n : Nat) (t : Target) :
    ∀ s m, Quiet (resume Γ R n t m s)
  | .mk d l, m => by
      cases d with
      | Slabeled l s =>
        simp only [resume]
        cases t.hits l
        · exact resume_quiet hφ n t s m
        · exact run_quiet hφ n s m
      | Sseq a b =>
        simp only [resume]
        cases holds t a
        · exact resume_quiet hφ n t b m
        · exact andThen_quiet (resume_quiet hφ n t a m) (run_quiet hφ n b)
      | Sif e a b =>
        simp only [resume]
        cases holds t a
        · exact resume_quiet hφ n t b m
        · exact resume_quiet hφ n t a m
      | Swhile e b | Sdowhile b e =>
        simp only [resume]
        exact again_quiet (resume_quiet hφ n t b m)
          (loop_quiet (test_quiet hφ e) (run_quiet hφ n b) skip_quiet n)
      | Sfor i e j b =>
        simp only [resume]
        exact again_quiet (resume_quiet hφ n t b m) fun m => .bind (action_quiet hφ j m) fun _ _ _ hX =>
          after_quiet hX (loop_quiet (test_quiet hφ e) (run_quiet hφ n b) (action_quiet hφ j) n _)
      | Sswitch e b =>
        simp only [resume]
        cases t.deep
        · exact .none
        · exact switched_quiet (resume_quiet hφ n t b m)
      | Sblock ss =>
        simp only [resume]
        exact .fixed fun _ _ => .bind (resumeList_quiet hφ n t ss _) fun _ _ _ hX => leave_quiet hX
      | _ => simp only [resume]; exact .none

theorem resumeList_quiet (hφ : QuietOracle Γ.call) (n : Nat) (t : Target) :
    ∀ ss m, Quiet (resumeList Γ R n t m ss)
  | [], _ => by simp only [resumeList]; exact .none
  | s :: ss, m => by
      simp only [resumeList]
      cases holds t s
      · exact resumeList_quiet hφ n t ss m
      · exact andThen_quiet (resume_quiet hφ n t s m) (runList_quiet hφ n ss)
end

theorem finish_quiet {e : String → Mem → Option (Out Flow)} (he : ∀ l m, Quiet (e l m)) :
    ∀ n o m X, events X = [] → Quiet (finish R e n (o, m, X))
  | n, .returned v, _, X, h => by cases n <;> (simp only [finish]; exact .done h)
  | n, .normal, _, X, h => by
      cases n <;> (simp only [finish]; cases R == .Tvoid; exact .none; exact .done h)
  | n+1, .jumped l, m, X, h => by
      simp only [finish]
      exact .bind (he l m) fun o m Y hY => after_quiet h (finish_quiet he n o m Y hY)
  | 0, .jumped l, _, X, _ => by simp only [finish]; exact .none
  | n, .broken, _, X, _ => by cases n <;> (simp only [finish]; exact .none)
  | n, .continued, _, X, _ => by cases n <;> (simp only [finish]; exact .none)

theorem events_before (n : Block) (X : Log) : events (before n X) = events X := by
  simp only [events, before, List.filterMap_filter]
  congr 1
  funext a
  cases a <;> simp

/-! ## Calls -/

variable {N : Names} {Λ : Layout}

theorem events_paramReads : ∀ (ps : List (C.ident × C.typ)) (vs : List Val), events (paramReads N ps vs) = []
  | [], _ | _ :: _, [] => rfl
  | (_, t) :: ps, v :: vs => by
      simp only [paramReads, events_append, events_paramReads ps vs, List.append_nil]
      split
      · unfold copied; split <;> rfl
      · rfl

theorem runFun_quiet (hφ : QuietOracle φ) (n : Nat) (f : C.fundef) (vs : List Val) (m : Mem) :
    Quiet (runFun N Λ φ n f vs m) := by
  unfold runFun
  refine .fixed fun _ _ => .fixed fun R _ => .fixed fun ds _ => .fixed fun is _ => ?_
  rcases allocate (ds ++ is) m with ⟨E, m₁⟩
  dsimp only
  refine .fixed fun m₂ _ => .bind (run_quiet (Γ := ⟨N, Λ, φ, E⟩) hφ n _ _) fun o m X hX => ?_
  refine .bind (finish_quiet (fun l m => resume_quiet (Γ := ⟨N, Λ, φ, E⟩) hφ n _ _ m) n o m X hX)
    fun _ _ _ hY => .fixed fun _ _ => .done ?_
  rw [events_settle, events_before, events_append, events_paramReads, hY]; rfl

theorem callWith_quiet (code : Block → Option Callee) :
    ∀ n, QuietOracle (callWith Model.none N Λ code n)
  | 0 => fun _ _ _ _ => .none
  | n+1 => fun b t vs m => by
      simp only [callWith]
      refine .fixed fun c _ => ?_
      cases c with
      | defined f => exact .fixed fun _ _ => runFun_quiet (callWith_quiet code n) n f vs m
      | external name u =>
        refine .fixed fun _ _ => ?_
        cases t <;> exact .none

end LCC.Cfrontend.C2CProof.Objects
