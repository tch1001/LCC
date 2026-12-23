/- CompCert backend/CleanupLabels.v and CleanupLabelsproof.v for ARM:
   removal of the labels that no branch mentions. -/
import LCC.ARM.LTL
import LCC.Lib.FSetAVLplus

namespace LCC.ARM.CleanupLabels

open Linear Smallstep

abbrev Labelset := FSetAVLplus.t Label

def targets : Instruction → List Label
  | .Lgoto l => [l]
  | .Lcond _ _ l => [l]
  | .Ljumptable _ t => t
  | _ => []

def labels_branched_to (c : Code) : Labelset :=
  c.foldl (fun s i => (targets i).foldr FSetAVLplus.add s) FSetAVLplus.empty

def remove_unused (s : Labelset) (i : Instruction) (k : Code) : Code :=
  match i with
  | .Llabel l => if FSetAVLplus.mem l s then i :: k else k
  | _ => i :: k

def remove_unused_labels (s : Labelset) (c : Code) : Code := c.foldr (remove_unused s) []

def transf_function (f : Function) : Function :=
  {f with fn_code := remove_unused_labels (labels_branched_to f.fn_code) f.fn_code}

def transf_program (p : Linear.Program) : Linear.Program := p.map (LCC.transf_fundef transf_function)

/-! ## Labels in use -/

theorem in_labels {c : Code} {i : Instruction} {l : Label} (hi : i ∈ c) (hl : l ∈ targets i) :
    FSetAVLplus.In l (labels_branched_to c) := by
  have add (t : List Label) (s : Labelset) :
      FSetAVLplus.In l (t.foldr FSetAVLplus.add s) ↔ l ∈ t ∨ FSetAVLplus.In l s := by
    induction t with
    | nil => simp
    | cons a t ih => simp [ih,or_assoc,eq_comm]
  have keep (c : Code) (s : Labelset) (h : FSetAVLplus.In l s) :
      FSetAVLplus.In l (c.foldl (fun s i => (targets i).foldr FSetAVLplus.add s) s) := by
    induction c generalizing s with
    | nil => exact h
    | cons a c ih => exact ih _ ((add _ _).mpr (.inr h))
  unfold labels_branched_to
  generalize (FSetAVLplus.empty : Labelset) = s
  induction c generalizing s with
  | nil => cases hi
  | cons a c ih =>
    rcases List.mem_cons.mp hi with rfl|hi
    · exact keep c _ ((add _ _).mpr (.inl hl))
    · exact ih hi _

theorem find_label_mem {l : Label} {c c' : Code} (h : find_label l c = some c') :
    ∀ i ∈ c', i ∈ c := by
  induction c with
  | nil => cases h
  | cons a c ih =>
    rw [find_label] at h
    split at h
    · cases h; exact fun _ => .tail _
    · exact fun i hi => .tail _ (ih h i hi)

theorem find_label_remove {s : Labelset} {l : Label} (hl : FSetAVLplus.In l s) {c c' : Code}
    (h : find_label l c = some c') :
    find_label l (remove_unused_labels s c) = some (remove_unused_labels s c') := by
  induction c with
  | nil => cases h
  | cons a c ih =>
    rw [find_label] at h
    change find_label l (remove_unused s a (remove_unused_labels s c)) = _
    split at h
    · next is =>
      cases h
      have e := is_label_correct l a
      rw [if_pos is] at e
      subst e
      rw [remove_unused,if_pos (FSetAVLplus.mem_1 hl),find_label,if_pos is]
    · next is =>
      unfold remove_unused
      split
      · split
        · rw [find_label,if_neg is]; exact ih h
        · exact ih h
      · rw [find_label,if_neg is]; exact ih h

/-! ## Simulation -/

def clean (f : Function) (c : Code) : Code := remove_unused_labels (labels_branched_to f.fn_code) c

inductive MatchFrame : Stackframe → Stackframe → Prop where
  | intro (f sp ls c) (sub : ∀ i ∈ c, i ∈ f.fn_code) :
      MatchFrame (.Stackframe f sp ls c) (.Stackframe (transf_function f) sp ls (clean f c))

inductive Match : State → State → Prop where
  | state (s ts f sp c ls m) (hs : ListForall2 MatchFrame s ts) (sub : ∀ i ∈ c, i ∈ f.fn_code) :
      Match (.State s f sp c ls m) (.State ts (transf_function f) sp (clean f c) ls m)
  | call (s ts f ls m) (hs : ListForall2 MatchFrame s ts) :
      Match (.Callstate s f ls m) (.Callstate ts (LCC.transf_fundef transf_function f) ls m)
  | ret (s ts ls m) (hs : ListForall2 MatchFrame s ts) : Match (.Returnstate s ls m) (.Returnstate ts ls m)

theorem parent_match {s ts : List Stackframe} (h : ListForall2 MatchFrame s ts) :
    parent_locset ts = parent_locset s := by
  cases h with
  | nil => rfl
  | cons h _ => cases h; rfl

theorem funsig_transf (f : Linear.Fundef) : funsig (LCC.transf_fundef transf_function f) = funsig f := by
  cases f <;> rfl

def measure : State → Nat
  | .State _ _ _ c _ _ => c.length
  | _ => 0

variable {cfg : Config} {ext : ExternalCall} {p : Linear.Program}

theorem translated (p : Linear.Program) :
    transform (fun x => .ok (LCC.transf_fundef transf_function x)) p = .ok (transf_program p) :=
  transform_total _ p

theorem find_callee {ros : Sum Mreg Ident} {rs : locset} {fd : Linear.Fundef}
    (h : find_function (Genv.globalenv p) ros rs = some fd) :
    find_function (Genv.globalenv (transf_program p)) ros rs =
      some (LCC.transf_fundef transf_function fd) := by
  rw [find_function_eq] at h ⊢
  obtain ⟨tf,ht,e⟩ := (transform_env (translated p)).callee h
  cases e
  exact ht

theorem step_simulation {s s' q : State} {t : Trace} (st : Step cfg ext (Genv.globalenv p) s t s')
    (h : Match s q) :
    (∃ q', Step cfg ext (Genv.globalenv (transf_program p)) q t q' ∧ Match s' q') ∨
      (measure s' < measure s ∧ t = [] ∧ Match s' q) := by
  have env := transform_env (translated p)
  cases st with
  | exec_Lgetstack s f sp sl ofs ty dst c rs m rs' hrs =>
    cases h with | state _ ts _ _ _ _ _ hs sub =>
    exact .inl ⟨_,.exec_Lgetstack _ _ _ _ _ _ _ _ _ _ _ hrs,.state _ _ _ _ _ _ _ hs (fun _ h => sub _ (.tail _ h))⟩
  | exec_Lsetstack s f sp src sl ofs ty c rs m rs' hrs =>
    cases h with | state _ ts _ _ _ _ _ hs sub =>
    exact .inl ⟨_,.exec_Lsetstack _ _ _ _ _ _ _ _ _ _ _ hrs,.state _ _ _ _ _ _ _ hs (fun _ h => sub _ (.tail _ h))⟩
  | exec_Lop s f sp op args res c rs m v rs' ev hrs =>
    cases h with | state _ ts _ _ _ _ _ hs sub =>
    exact .inl ⟨_,.exec_Lop _ _ _ _ _ _ _ _ _ _ _ (by rw [env.symbols]; exact ev) hrs,
      .state _ _ _ _ _ _ _ hs (fun _ h => sub _ (.tail _ h))⟩
  | exec_Lload s f sp chunk addr args dst c rs m a v rs' ha ld hrs =>
    cases h with | state _ ts _ _ _ _ _ hs sub =>
    exact .inl ⟨_,.exec_Lload _ _ _ _ _ _ _ _ _ _ _ _ _ ha ld hrs,.state _ _ _ _ _ _ _ hs (fun _ h => sub _ (.tail _ h))⟩
  | exec_Lstore s f sp chunk addr args src c rs m m' a rs' ha st hrs =>
    cases h with | state _ ts _ _ _ _ _ hs sub =>
    exact .inl ⟨_,.exec_Lstore _ _ _ _ _ _ _ _ _ _ _ _ _ ha st hrs,.state _ _ _ _ _ _ _ hs (fun _ h => sub _ (.tail _ h))⟩
  | exec_Lcall s f sp sig ros c rs m fd hf hsig =>
    cases h with | state _ ts _ _ _ _ _ hs sub =>
    exact .inl ⟨_,.exec_Lcall _ _ _ _ _ _ _ _ _ (find_callee hf) (hsig.trans (funsig_transf fd).symm),
      .call _ _ _ _ _ (.cons (.intro _ _ _ _ (fun _ h => sub _ (.tail _ h))) hs)⟩
  | exec_Ltailcall s f stk sig ros c rs m rs' fd m' hrs hf hsig free =>
    cases h with | state _ ts _ _ _ _ _ hs sub =>
    exact .inl ⟨_,.exec_Ltailcall _ _ _ _ _ _ _ _ _ _ _ (by rw [parent_match hs]; exact hrs)
      (find_callee hf) (hsig.trans (funsig_transf fd).symm) free,.call _ _ _ _ _ hs⟩
  | exec_Lbuiltin s f sp rs m ef args res c vargs t vres rs' m' ha call hrs =>
    cases h with | state _ ts _ _ _ _ _ hs sub =>
    exact .inl ⟨_,.exec_Lbuiltin _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by rw [env.symbols]; exact ha)
      (by rw [env.senv]; exact call) hrs,.state _ _ _ _ _ _ _ hs (fun _ h => sub _ (.tail _ h))⟩
  | exec_Llabel s f sp lbl c rs m =>
    cases h with | state _ ts _ _ _ _ _ hs sub =>
    have next : Match (.State s f sp c rs m) (.State ts (transf_function f) sp (clean f c) rs m) :=
      .state _ _ _ _ _ _ _ hs (fun _ h => sub _ (.tail _ h))
    by_cases hm : FSetAVLplus.mem lbl (labels_branched_to f.fn_code) = true
    · refine .inl ⟨_,?_,next⟩
      rw [show clean f (.Llabel lbl :: c) = .Llabel lbl :: clean f c from if_pos hm]
      exact .exec_Llabel _ _ _ _ _ _ _
    · refine .inr ⟨Nat.lt_succ_self _,rfl,?_⟩
      rw [show clean f (.Llabel lbl :: c) = clean f c from if_neg hm]
      exact next
  | exec_Lgoto s f sp lbl c rs m c' hf =>
    cases h with | state _ ts _ _ _ _ _ hs sub =>
    exact .inl ⟨_,.exec_Lgoto _ _ _ _ _ _ _ _
      (find_label_remove (in_labels (sub _ (.head _)) (.head _)) hf),
      .state _ _ _ _ _ _ _ hs (find_label_mem hf)⟩
  | exec_Lcond_true s f sp cond args lbl c rs m rs' c' ev hrs hf =>
    cases h with | state _ ts _ _ _ _ _ hs sub =>
    exact .inl ⟨_,.exec_Lcond_true _ _ _ _ _ _ _ _ _ _ _ ev hrs
      (find_label_remove (in_labels (sub _ (.head _)) (.head _)) hf),
      .state _ _ _ _ _ _ _ hs (find_label_mem hf)⟩
  | exec_Lcond_false s f sp cond args lbl c rs m rs' ev hrs =>
    cases h with | state _ ts _ _ _ _ _ hs sub =>
    exact .inl ⟨_,.exec_Lcond_false _ _ _ _ _ _ _ _ _ _ ev hrs,
      .state _ _ _ _ _ _ _ hs (fun _ h => sub _ (.tail _ h))⟩
  | exec_Ljumptable s f sp arg table c rs m n lbl c' rs' ha hn hf hrs =>
    cases h with | state _ ts _ _ _ _ _ hs sub =>
    exact .inl ⟨_,.exec_Ljumptable _ _ _ _ _ _ _ _ _ _ _ _ ha hn
      (find_label_remove (in_labels (sub _ (.head _)) (List.mem_of_getElem? hn)) hf) hrs,
      .state _ _ _ _ _ _ _ hs (find_label_mem hf)⟩
  | exec_Lreturn s f stk c rs m m' free =>
    cases h with | state _ ts _ _ _ _ _ hs sub =>
    refine .inl ⟨_,.exec_Lreturn _ _ _ _ _ _ _ free,?_⟩
    rw [parent_match hs]
    exact .ret _ _ _ _ hs
  | exec_function_internal s f rs m rs' m' stk al hrs =>
    cases h with | call _ ts _ _ _ hs =>
    exact .inl ⟨_,.exec_function_internal _ _ _ _ _ _ _ al hrs,.state _ _ _ _ _ _ _ hs (fun _ h => h)⟩
  | exec_function_external s ef args result rs₁ rs₂ m t m' ha call hrs =>
    cases h with | call _ ts _ _ _ hs =>
    exact .inl ⟨_,.exec_function_external _ _ _ _ _ _ _ _ _ ha (by rw [env.senv]; exact call) hrs,
      .ret _ _ _ _ hs⟩
  | exec_return s f sp rs₀ c rs m =>
    cases h with | ret _ ts _ _ hs =>
    cases hs with | cons h hs =>
    cases h with | intro _ _ _ _ sub =>
    exact .inl ⟨_,.exec_return _ _ _ _ _ _ _,.state _ _ _ _ _ _ _ hs sub⟩

theorem transf_program_correct (cfg : Config) (ext : ExternalCall) (p : Linear.Program) :
    ForwardSimulation (Linear.semantics cfg ext p) (Linear.semantics cfg ext (transf_program p)) := by
  have env := transform_env (translated p)
  refine forward_simulation_opt (L₁ := Linear.semantics cfg ext p)
    (L₂ := Linear.semantics cfg ext (transf_program p)) (transform_public (translated p)) Match
    ?_ ?_ measure ?_
  · intro s init
    cases init with | initial_state_intro b f m hm hs hf sig =>
    obtain ⟨tf,ht,e⟩ := env.funcs _ _ hf
    cases e
    exact ⟨_,.initial_state_intro _ _ _ ((transform_mem (translated p) cfg).trans hm)
      (by rw [env.symbols]; exact hs) ht ((funsig_transf f).trans sig),.call _ _ _ _ _ .nil⟩
  · intro s q n h fin
    cases fin
    cases h with | ret _ _ _ _ hs =>
    cases hs
    exact .final_state_intro _ _ _ ‹_›
  · rintro s _ s' ⟨t,st,rfl⟩ q h
    rcases step_simulation st h with ⟨q',st',h'⟩|⟨lt,rfl,h'⟩
    · exact .inl ⟨q',⟨t,st',rfl⟩,h'⟩
    · exact .inr ⟨lt,rfl,h'⟩

end LCC.ARM.CleanupLabels
