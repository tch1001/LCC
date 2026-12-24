/- Composition of verified passes for any target.

   A pass is described by a relation between source and target programs that
   is compatible with linking and implies a forward simulation, which is what
   driver/Compiler.v asks of each match_prog. Compositions keep both
   properties, so a whole backend gives separate compilation, a backward
   simulation and preservation of behaviors by the general lemmas below. -/
import LCC.Common.Behaviors
import LCC.Common.Linking

namespace LCC.Target
open Smallstep

structure VerifiedPass {S T : Type} [Linker S] [Linker T] (ssem : S → Semantics)
    (tsem : T → Semantics) (rel : S → T → Prop) : Prop where
  linked : TransfLink rel
  forward : ∀ {p tp}, rel p tp → ForwardSimulation (ssem p) (tsem tp)

/-- The relation of a translation function to its successful results. -/
def Graph {S T : Type} (f : S → Res T) (p : S) (tp : T) : Prop := f p = .ok tp

/-- `Compiler.partial_if` with a Boolean flag. -/
def passIf {A : Type} (flag : Bool) (f : A → Res A) (p : A) : Res A :=
  if flag then f p else .ok p

/-- A transformation that never fails, as one that may. -/
def total {A B : Type} (f : A → B) (p : A) : Res B := .ok (f p)

theorem bind_ok {A B : Type} {x : Res A} {f : A → Res B} {b : B} :
    x.bind f = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [Res.bind]

section Programs
variable {A B V : Type} [Linker A] [Linker V]

private theorem matched_defs (f : A → Res B) (p : Program A V)
    {xs : List (Ident × Globdef A V)} {ys : List (Ident × Globdef B V)}
    (h : ListForall2 (match_ident_globdef (fun _ x y => f x = .ok y) Eq p) xs ys) :
    transf_globdefs (fun _ x => f x) (fun _ (v : V) => .ok v) xs = .ok ys := by
  induction h with
  | nil => rfl
  | @cons x y xs ys head _ ih =>
    rcases x with ⟨i, g⟩
    rcases y with ⟨i', g'⟩
    change i = i' ∧ match_globdef (fun _ x y => f x = .ok y) Eq p g g' at head
    obtain ⟨rfl, head⟩ := head
    cases head with
    | fun_def _ translated =>
      simp only [transf_globdefs, translated, ih, Res.bind_def, Res.bind, Res.pure_def]
    | var_def preserved =>
      cases preserved with
      | intro eq =>
        cases eq
        simp only [transf_globdefs, transf_globvar, ih, Res.bind_def, Res.bind, Res.pure_def]

/-- For a context-independent partial program transformation the matching
    relation recovers the actual successful translation. -/
theorem matched_translation (f : A → Res B) {p : Program A V} {q : Program B V}
    (h : match_program (fun _ x y => f x = .ok y) Eq p q) :
    transform_partial_program f p = .ok q := by
  obtain ⟨defs, entry, publicEq⟩ := h
  have tr := matched_defs f p defs
  simp only [transform_partial_program, transform_partial_program2, tr, Res.bind_def, Res.bind,
    Res.pure_def, ← publicEq, ← entry]

private theorem matched_total_defs (f : A → B) (p : Program A V)
    {xs : List (Ident × Globdef A V)} {ys : List (Ident × Globdef B V)}
    (h : ListForall2 (match_ident_globdef (fun _ x y => y = f x) Eq p) xs ys) :
    ys = xs.map (transform_program_globdef f) := by
  induction h with
  | nil => rfl
  | @cons x y xs ys head _ ih =>
    rcases x with ⟨i, g⟩
    rcases y with ⟨i', g'⟩
    change i = i' ∧ match_globdef (fun _ x y => y = f x) Eq p g g' at head
    obtain ⟨rfl, head⟩ := head
    subst ih
    cases head with
    | fun_def _ translated =>
      subst translated
      rfl
    | var_def preserved =>
      cases preserved with
      | intro eq =>
        cases eq
        rfl

theorem matched_total (f : A → B) {p : Program A V} {q : Program B V}
    (h : match_program (fun _ x y => y = f x) Eq p q) : q = transform_program f p := by
  obtain ⟨defs, entry, publicEq⟩ := h
  have d := matched_total_defs f p defs
  cases q
  simp_all only [transform_program]

variable [Linker B] {ssem : Program A V → Semantics} {tsem : Program B V → Semantics}

/-- A pass that translates each function independently of the others. -/
theorem VerifiedPass.partial (f : A → Res B)
    [link : TransfLink (match_program (F₁ := A) (V₁ := V) (fun _ x y => f x = .ok y) Eq)]
    (sim : ∀ p tp, match_program (fun _ x y => f x = .ok y) Eq p tp →
      ForwardSimulation (ssem p) (tsem tp)) :
    VerifiedPass ssem tsem (Graph (transform_partial_program f)) where
  linked := ⟨fun l h₁ h₂ => by
    obtain ⟨tp, lt, m⟩ := link.transf_link l
      (match_transform_partial_program f _ _ h₁) (match_transform_partial_program f _ _ h₂)
    exact ⟨tp, lt, matched_translation f m⟩⟩
  forward h := sim _ _ (match_transform_partial_program f _ _ h)

theorem VerifiedPass.total (f : A → B)
    [link : TransfLink (match_program (F₁ := A) (V₁ := V) (fun _ x y => y = f x) Eq)]
    (sim : ∀ p tp, match_program (fun _ x y => y = f x) Eq p tp →
      ForwardSimulation (ssem p) (tsem tp)) :
    VerifiedPass ssem tsem (Graph (total (transform_program f))) where
  linked := ⟨fun l h₁ h₂ => by
    cases h₁
    cases h₂
    obtain ⟨tp, lt, m⟩ := link.transf_link l
      (match_transform_program f _) (match_transform_program f _)
    exact ⟨tp, lt, congrArg Res.ok (matched_total f m).symm⟩⟩
  forward h := by
    cases h
    exact sim _ _ (match_transform_program f _)

end Programs

namespace VerifiedPass
variable {S M T : Type} [Linker S] [Linker M] [Linker T]
    {ssem : S → Semantics} {msem : M → Semantics} {tsem : T → Semantics}

theorem comp {r : S → M → Prop} {q : M → T → Prop}
    (first : VerifiedPass ssem msem r) (second : VerifiedPass msem tsem q) :
    VerifiedPass ssem tsem (fun p tp => ∃ mp, r p mp ∧ q mp tp) where
  linked := ⟨fun l h₁ h₂ => by
    obtain ⟨m₁, r₁, q₁⟩ := h₁
    obtain ⟨m₂, r₂, q₂⟩ := h₂
    obtain ⟨m, lm, r⟩ := first.linked.transf_link l r₁ r₂
    obtain ⟨t, lt, q⟩ := second.linked.transf_link lm q₁ q₂
    exact ⟨t, lt, m, r, q⟩⟩
  forward h := by
    obtain ⟨_, r, q⟩ := h
    exact compose_forward_simulations (first.forward r) (second.forward q)

theorem congr {r q : S → T → Prop} (pass : VerifiedPass ssem tsem r)
    (same : ∀ p tp, q p tp ↔ r p tp) : VerifiedPass ssem tsem q := by
  have : q = r := funext fun p => funext fun tp => propext (same p tp)
  exact this ▸ pass

/-- Compose two translation functions. -/
theorem bind {f : S → Res M} {g : M → Res T} (first : VerifiedPass ssem msem (Graph f))
    (second : VerifiedPass msem tsem (Graph g)) :
    VerifiedPass ssem tsem (Graph fun p => (f p).bind g) :=
  (first.comp second).congr fun _ _ => bind_ok

theorem identity : VerifiedPass ssem ssem (Graph .ok) where
  linked := ⟨fun l h₁ h₂ => by
    cases h₁
    cases h₂
    exact ⟨_, l, rfl⟩⟩
  forward h := by
    cases h
    exact forward_simulation_step (fun _ => rfl) Eq (fun s h => ⟨s, h, rfl⟩)
      (fun _ _ _ e h => e ▸ h) (fun _ _ s' h _ e => ⟨s', e ▸ h, rfl⟩)

theorem optional (flag : Bool) {f : S → Res S} (pass : VerifiedPass ssem ssem (Graph f)) :
    VerifiedPass ssem ssem (Graph (passIf flag f)) := by
  cases flag
  · exact identity
  · exact pass

section Results
variable {r : S → T → Prop} (pass : VerifiedPass ssem tsem r) {p : S} {tp : T}
include pass

theorem backward (h : r p tp) (receptive : Receptive (ssem p)) (determinate : Determinate (tsem tp)) :
    BackwardSimulation (ssem p) (tsem tp) :=
  forward_to_backward_simulation _ _ (pass.forward h) receptive determinate

/-- Every target behavior improves some source behavior, with no
    assumption that the source program is safe or terminating. -/
theorem improves (h : r p tp) (receptive : Receptive (ssem p)) (determinate : Determinate (tsem tp))
    {b : ProgramBehavior} (target : ProgramBehaves (tsem tp) b) :
    ∃ b', ProgramBehaves (ssem p) b' ∧ LCC.behavior_improves b' b :=
  backward_simulation_behavior_improves (pass.backward h receptive determinate) target

/-- For safe source programs the two sets of observable behaviors agree. -/
theorem same_behaviors (h : r p tp) (receptive : Receptive (ssem p))
    (determinate : Determinate (tsem tp))
    (safe : ∀ b, ProgramBehaves (ssem p) b → not_wrong b) (b : ProgramBehavior) :
    ProgramBehaves (ssem p) b ↔ ProgramBehaves (tsem tp) b :=
  ⟨fun hb => forward_simulation_same_safe_behavior (pass.forward h) hb (safe b hb),
   backward_simulation_same_safe_behavior (pass.backward h receptive determinate) safe⟩

/-- Separate compilation: if the units are translated one by one and the
    sources link, the targets link to a translation of the linked source. -/
theorem link_units {ps : NList S} {ts : NList T} (units : NListForall2 r ps ts)
    (l : link_list ps = some p) : ∃ tp, link_list ts = some tp ∧ r p tp :=
  haveI := pass.linked
  link_list_match r units l

end Results
end VerifiedPass

/-- Compile the members of a nonempty list of units independently. -/
def compileUnits {S T : Type} (f : S → Res T) : NList S → Res (NList T)
  | .nbase p => (f p).bind fun tp => .ok (.nbase tp)
  | .ncons p ps => (f p).bind fun tp => (compileUnits f ps).bind fun tps => .ok (.ncons tp tps)

theorem compileUnits_match {S T : Type} {f : S → Res T} {ps : NList S} {ts : NList T}
    (ok : compileUnits f ps = .ok ts) : NListForall2 (Graph f) ps ts := by
  induction ps generalizing ts with
  | nbase p =>
    obtain ⟨tp, h, e⟩ := bind_ok.mp ok
    cases e
    exact .nbase_forall2 h
  | ncons p ps ih =>
    obtain ⟨tp, h, ok⟩ := bind_ok.mp ok
    obtain ⟨tps, rest, e⟩ := bind_ok.mp ok
    cases e
    exact .ncons_forall2 h (ih rest)

/-- Compiling units in two phases, with all results of the first at hand. -/
theorem compileUnits_bind {S M T : Type} {f : S → Res M} {g : M → Res T} {ps : NList S}
    {ts : NList T} (ok : compileUnits (fun p => (f p).bind g) ps = .ok ts) :
    ∃ ms, compileUnits f ps = .ok ms ∧ compileUnits g ms = .ok ts := by
  induction ps generalizing ts with
  | nbase p =>
    obtain ⟨tp, h, e⟩ := bind_ok.mp ok
    obtain ⟨m, hf, hg⟩ := bind_ok.mp h
    exact ⟨.nbase m, bind_ok.mpr ⟨m, hf, rfl⟩, bind_ok.mpr ⟨tp, hg, e⟩⟩
  | ncons p ps ih =>
    obtain ⟨tp, h, ok⟩ := bind_ok.mp ok
    obtain ⟨m, hf, hg⟩ := bind_ok.mp h
    obtain ⟨tps, rest, e⟩ := bind_ok.mp ok
    obtain ⟨ms, hms, hts⟩ := ih rest
    exact ⟨.ncons m ms, bind_ok.mpr ⟨m, hf, bind_ok.mpr ⟨ms, hms, rfl⟩⟩,
      bind_ok.mpr ⟨tp, hg, bind_ok.mpr ⟨tps, hts, e⟩⟩⟩

/-- A translation function whose successes are instances of some verified
    pass. Unlike `VerifiedPass (Graph f)` this does not say that the units
    link to the translation of the linked source, which fails for passes that
    look at the whole unit, such as Inlining and Unusedglob. -/
structure SoundTranslation {S T : Type} [Linker S] [Linker T] (ssem : S → Semantics)
    (tsem : T → Semantics) (f : S → Res T) : Prop where
  exists_pass : ∃ rel, VerifiedPass ssem tsem rel ∧ ∀ p tp, f p = .ok tp → rel p tp

namespace SoundTranslation
variable {S M T : Type} [Linker S] [Linker M] [Linker T]
    {ssem : S → Semantics} {msem : M → Semantics} {tsem : T → Semantics}

theorem ofPass {f : S → Res T} (pass : VerifiedPass ssem tsem (Graph f)) :
    SoundTranslation ssem tsem f := ⟨_, pass, fun _ _ h => h⟩

theorem ofRel {f : S → Res T} (rel : S → T → Prop) [linked : TransfLink rel]
    (translated : ∀ p tp, f p = .ok tp → rel p tp)
    (forward : ∀ p tp, rel p tp → ForwardSimulation (ssem p) (tsem tp)) :
    SoundTranslation ssem tsem f := ⟨rel, ⟨linked, forward _ _⟩, translated⟩

theorem bind {f : S → Res M} {g : M → Res T} (first : SoundTranslation ssem msem f)
    (second : SoundTranslation msem tsem g) :
    SoundTranslation ssem tsem fun p => (f p).bind g := by
  obtain ⟨r, pass₁, h₁⟩ := first.exists_pass
  obtain ⟨q, pass₂, h₂⟩ := second.exists_pass
  refine ⟨_, pass₁.comp pass₂, fun p tp h => ?_⟩
  obtain ⟨m, hm, ht⟩ := bind_ok.mp h
  exact ⟨m, h₁ _ _ hm, h₂ _ _ ht⟩

theorem optional (flag : Bool) {f : S → Res S} (pass : SoundTranslation ssem ssem f) :
    SoundTranslation ssem ssem (passIf flag f) := by
  cases flag
  · exact ofPass .identity
  · exact pass

section Results
variable {f : S → Res T} (pass : SoundTranslation ssem tsem f) {p : S} {tp : T}
include pass

theorem forward (h : f p = .ok tp) : ForwardSimulation (ssem p) (tsem tp) := by
  obtain ⟨_, pass, ok⟩ := pass.exists_pass
  exact pass.forward (ok _ _ h)

theorem backward (h : f p = .ok tp) (receptive : Receptive (ssem p))
    (determinate : Determinate (tsem tp)) : BackwardSimulation (ssem p) (tsem tp) :=
  forward_to_backward_simulation _ _ (pass.forward h) receptive determinate

/-- Units translated one by one link, if the sources do, and the result
    simulates the linked source. -/
theorem separate_forward {ps : NList S} {ts : NList T} (units : compileUnits f ps = .ok ts)
    (l : link_list ps = some p) :
    ∃ tp, link_list ts = some tp ∧ ForwardSimulation (ssem p) (tsem tp) := by
  obtain ⟨_, pass, ok⟩ := pass.exists_pass
  obtain ⟨tp, lt, h⟩ := pass.link_units ((compileUnits_match units).imply fun p tp _ _ => ok p tp) l
  exact ⟨tp, lt, pass.forward h⟩

/-- The statement of `Compiler.separate_transf_c_program_correct` for any
    translation from a receptive source. -/
theorem separate {ps : NList S} {ts : NList T} (units : compileUnits f ps = .ok ts)
    (l : link_list ps = some p) (receptive : Receptive (ssem p))
    (determinate : ∀ tp, Determinate (tsem tp)) :
    ∃ tp, link_list ts = some tp ∧ ForwardSimulation (ssem p) (tsem tp) ∧
      BackwardSimulation (ssem p) (tsem tp) := by
  obtain ⟨tp, lt, sim⟩ := pass.separate_forward units l
  exact ⟨tp, lt, sim, forward_to_backward_simulation _ _ sim receptive (determinate tp)⟩

end Results
end SoundTranslation
end LCC.Target
