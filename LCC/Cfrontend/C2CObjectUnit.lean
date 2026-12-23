/-
  A checker for converted units over objects. It compares the program that
  C2C gave with the pure translation of each function, and the memory of
  `Genv.init_mem` with the one of the typed semantics. When it accepts,
  the program has one behaviour in Csem for every evaluation order, and it
  is the typed one. Nothing is said about the units that it rejects.
-/
import LCC.Cfrontend.C2CObjectWorld
import LCC.Cfrontend.C2CObjectFunction
import LCC.Cparser.ObjectAtomsRun

namespace LCC.Csyntax

deriving instance DecidableEq for expr, exprlist
deriving instance DecidableEq for statement, labeled_statements
deriving instance DecidableEq for function

end LCC.Csyntax

namespace LCC.Cfrontend.C2CProof.Objects
open Cparser Csem Ctypes Csyntax Cop
open Cparser.CSemantics.Objects hiding Local World Room join
open Mem (valid_block perm)

/-! ## Structures -/

def sameComposite (a b : composite) : Bool :=
  a.co_su = b.co_su && a.co_members = b.co_members && a.co_attr = b.co_attr &&
    a.co_sizeof = b.co_sizeof && a.co_alignof = b.co_alignof && a.co_rank = b.co_rank

theorem sameComposite_eq {a b : composite} (h : sameComposite a b) : a = b := by
  obtain ⟨⟩ := a
  obtain ⟨⟩ := b
  simp only [sameComposite, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
  rfl

theorem sameEnv {a b : composite_env} (h : PTree.beq sameComposite a b) : a = b := by
  refine PTree.extensionality _ _ fun x => ?_
  have := (PTree.beq_correct _ _ _).mp h x
  revert this
  cases PTree.get x a <;> cases PTree.get x b <;> simp only [false_implies, imp_self]
  exact fun h => congrArg some (sameComposite_eq h)

/-! ## The check -/

/-- An object with its typed block, its block in the program and its extent. -/
abbrev Placed := Block × Block × (Int × Permission)

def placed (ge : genv) (T : Table) (Λ : Layout) (xs : List (Nat × (Int × Permission)))
    (ys : List (C.constant × (Int × Permission))) : Option (List Placed) := do
  let as ← xs.mapM fun x => do
    return (← Λ.symbol x.1, ← Genv.find_symbol ge.genv_genv (← T.global x.1), x.2)
  let bs ← ys.mapM fun y => do
    return (← Λ.literal y.1, ← Genv.find_symbol ge.genv_genv (← T.literal y.1), y.2)
  return as ++ bs

/-- The program has the translation of `f` in block `b`. -/
def hasCode (ge : genv) (T : Table) (f : C.fundef) (b : Block) : Bool :=
  match trFun T f, Genv.find_funct_ptr ge.genv_genv b with
  | some f', some (.Internal g) => f' = g
  | _, _ => false

theorem hasCode_iff {ge : genv} {T : Table} {f : C.fundef} {b : Block} (h : hasCode ge T f b) :
    ∃ f', trFun T f = some f' ∧ Genv.find_funct_ptr ge.genv_genv b = some (.Internal f') := by
  unfold hasCode at h
  split at h
  · rename_i f' g h₁ h₂
    have h := of_decide_eq_true h
    subst h
    exact ⟨_, h₁, h₂⟩
  · contradiction

def blocksOf (rs : List Placed) : Links := rs.map fun r => (r.1, r.2.1)

/-- The data of a unit fits. -/
structure Fits (T : Table) (p : C.program) (I : Image) (tp : Csyntax.program) (os : List Object)
    (xs : List (Nat × (Int × Permission))) (ys : List (C.constant × (Int × Permission)))
    (m₀ : Mem) (rs : List Placed) : Prop where
  objects : objects p = some os
  sizes : objectExtents I.names os = some xs
  literals : literalExtents os = some ys
  memory : Genv.init_mem (program_of_program tp) = some m₀
  placed : placed (globalenv tp) T I.layout xs ys = some rs
  left : ((blocksOf rs).map (·.1)).Nodup
  right : ((blocksOf rs).map (·.2)).Nodup
  data : ∀ r ∈ rs, defExtent (globalenv tp).genv_genv r.2.1 = some r.2.2 ∧
    (r.2.2.2 = .Nonempty ∨ bytesFit (blocksOf rs) I.mem m₀ r.1 r.2.1 r.2.2.1) ∧
    ∀ f, I.code r.1 = some f → hasCode (globalenv tp) T f r.2.1
  env : tp.prog_comp_env = I.names.env
  main : ∃ f f' b, mains p = [f] ∧ trFun T f = some f' ∧
    Genv.find_symbol (globalenv tp).genv_genv tp.prog_main = some b ∧
    Genv.find_funct_ptr (globalenv tp).genv_genv b = some (.Internal f') ∧
    type_of_function f' = .Tfunction [] type_int32s cc_default

def fits (T : Table) (p : C.program) (I : Image) (tp : Csyntax.program) : Bool :=
  let ge := globalenv tp
  match objects p, Genv.init_mem (program_of_program tp), mains p with
  | some os, some m₀, [f] =>
    match objectExtents I.names os, literalExtents os with
    | some xs, some ys =>
      match placed ge T I.layout xs ys with
      | some rs =>
        let ρ := blocksOf rs
        (ρ.map (·.1)).Nodup && (ρ.map (·.2)).Nodup &&
        rs.all (fun r => defExtent ge.genv_genv r.2.1 = some r.2.2 &&
          (r.2.2.2 = .Nonempty || bytesFit ρ I.mem m₀ r.1 r.2.1 r.2.2.1) &&
          match I.code r.1 with
          | some f => hasCode ge T f r.2.1
          | none => true) &&
        PTree.beq sameComposite tp.prog_comp_env I.names.env &&
        match trFun T f, Genv.find_symbol ge.genv_genv tp.prog_main with
        | some f', some b => hasCode ge T f b &&
          type_of_function f' = .Tfunction [] type_int32s cc_default
        | _, _ => false
      | none => false
    | _, _ => false
  | _, _, _ => false

theorem fits_sound {T : Table} {p : C.program} {I : Image} {tp : Csyntax.program}
    (h : fits T p I tp) : ∃ os xs ys m₀ rs, Fits T p I tp os xs ys m₀ rs := by
  unfold fits at h
  dsimp only at h
  split at h <;> try contradiction
  rename_i os m₀ f hos hm hf
  split at h <;> try contradiction
  rename_i xs ys hxs hys
  split at h <;> try contradiction
  rename_i rs hrs
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩ := h
  split at h₅ <;> try contradiction
  rename_i f' b hf' hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h₅
  obtain ⟨g, hg, hg'⟩ := hasCode_iff h₅.1
  rw [hf'] at hg; cases hg
  refine ⟨os, xs, ys, m₀, rs, hos, hxs, hys, hm, hrs, h₁, h₂, fun r hr => ?_, sameEnv h₄,
    f, f', b, hf, hf', hb, hg', h₅.2⟩
  have := List.all_eq_true.mp h₃ r hr
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := this
  refine ⟨h₁, h₂, fun f hf => ?_⟩
  rw [hf] at h₃
  exact h₃

/-! ## Soundness -/

theorem mem_mapM {α β} {f : α → Option β} : ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys →
    ∀ x ∈ xs, ∃ y ∈ ys, f x = some y
  | [], _, h, _, hx => by cases hx
  | x :: xs, _, h, z, hz => by
      simp only [List.mapM_cons] at h
      obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨ys, hys, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨y, by simp, hy⟩
      · obtain ⟨a, ha, h⟩ := mem_mapM hys z hz
        exact ⟨a, by simp [ha], h⟩

section
variable {ge : genv} {T : Table} {Λ : Layout} {xs : List (Nat × (Int × Permission))}
  {ys : List (C.constant × (Int × Permission))} {rs : List Placed}

theorem placed_symbol (h : placed ge T Λ xs ys = some rs) {i : Nat} {e : Int × Permission}
    (hi : (i, e) ∈ xs) : ∃ a b b', T.global i = some a ∧ Λ.symbol i = some b ∧
      Genv.find_symbol ge.genv_genv a = some b' ∧ (b, b', e) ∈ rs := by
  obtain ⟨as, has, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨bs, hbs, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  obtain ⟨y, hy, h⟩ := mem_mapM has _ hi
  obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b', hb', h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact ⟨a, b, b', ha, hb, hb', List.mem_append_left _ hy⟩

theorem placed_literal (h : placed ge T Λ xs ys = some rs) {c : C.constant} {e : Int × Permission}
    (hi : (c, e) ∈ ys) : ∃ a b b', T.literal c = some a ∧ Λ.literal c = some b ∧
      Genv.find_symbol ge.genv_genv a = some b' ∧ (b, b', e) ∈ rs := by
  obtain ⟨as, has, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨bs, hbs, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  obtain ⟨y, hy, h⟩ := mem_mapM hbs _ hi
  obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b', hb', h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact ⟨a, b, b', ha, hb, hb', List.mem_append_right _ hy⟩

theorem placed_inv (h : placed ge T Λ xs ys = some rs) {r : Placed} (hr : r ∈ rs) :
    (∃ i, (i, r.2.2) ∈ xs ∧ Λ.symbol i = some r.1) ∨
      ∃ c, (c, r.2.2) ∈ ys ∧ Λ.literal c = some r.1 := by
  obtain ⟨as, has, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨bs, hbs, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨x, hx, h⟩ := mapM_some has _ hr
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb', h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact .inl ⟨x.1, hx, hb⟩
  · obtain ⟨x, hx, h⟩ := mapM_some hbs _ hr
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb', h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact .inr ⟨x.1, hx, hb⟩
end

/-- The names of the unit in the program's blocks. -/
def imageLayout (Λ : Layout) (ρ : Links) : Layout :=
  ⟨fun i => (Λ.symbol i).bind (ρ.lookup ·), fun c => (Λ.literal c).bind (ρ.lookup ·)⟩

def imageCode (code : Block → Option C.fundef) (ρ : Links) : Block → Option C.fundef :=
  fun b => ((ρ.map Prod.swap).lookup b).bind code

variable {T : Table} {p : C.program} {I : Image} {tp : Csyntax.program}
  {os : List Object} {xs : List (Nat × (Int × Permission))}
  {ys : List (C.constant × (Int × Permission))} {m₀ : Mem} {rs : List Placed} {N : Names}

/-- The checked program is linked to the unit, and its start is related to
    the typed one. -/
theorem Fits.linked (h : Fits T p I tp os xs ys m₀ rs) (hI : image p N = some I)
    (hN : T.names = I.names) (hT : ∀ {a b i}, T.atom a = some i → T.atom b = some i → a = b) :
    Linked T (globalenv tp) (imageLayout I.layout (blocksOf rs)) (imageCode I.code (blocksOf rs)) ∧
    ∃ w : World, w.left = I.mem ∧ w.right = m₀ ∧
      Global (imageLayout I.layout (blocksOf rs)) (imageCode I.code (blocksOf rs)) w I.layout I.code := by
  simp only [image] at hI
  obtain ⟨N', _, hI⟩ := Option.bind_eq_some_iff.mp hI
  obtain ⟨os', hos, hI⟩ := Option.bind_eq_some_iff.mp hI
  obtain ⟨⟨gs, Λ, m⟩, hp, hI⟩ := Option.bind_eq_some_iff.mp hI
  rw [h.objects] at hos; cases hos
  cases hI
  obtain ⟨xs', ys', hxs, hys, _, _, hs, hl, hs', hl', hc⟩ := place_sized hp
  rw [h.sizes] at hxs; cases hxs
  rw [h.literals] at hys; cases hys
  have hmem : ∀ {b b'}, (b, b') ∈ blocksOf rs → ∃ e, (b, b', e) ∈ rs := by
    intro b b' hb
    obtain ⟨⟨c, c', e⟩, hr, he⟩ := List.mem_map.mp hb
    cases he
    exact ⟨e, hr⟩
  have hof : ∀ {b b' e}, (b, b', e) ∈ rs → (b, b') ∈ blocksOf rs := fun h =>
    List.mem_map.mpr ⟨_, h, rfl⟩
  have hlook : ∀ {b b' e}, (b, b', e) ∈ rs → (blocksOf rs).lookup b = some b' := fun hr =>
    lookup_of_nodup h.left (hof hr)
  have hback : ∀ {b b'}, ((blocksOf rs).map Prod.swap).lookup b' = some b → (b, b') ∈ blocksOf rs := by
    intro b b' hb
    obtain ⟨⟨c, c'⟩, hr, he⟩ := List.mem_map.mp (mem_of_lookup hb)
    cases he
    exact hr
  have hswap : ∀ {b b'}, (b, b') ∈ blocksOf rs →
      ((blocksOf rs).map Prod.swap).lookup b' = some b := fun hr =>
    lookup_of_nodup (by rw [List.map_map]; exact h.right) (List.mem_map.mpr ⟨_, hr, rfl⟩)
  have hfits : ∀ b b', (b, b') ∈ blocksOf rs → Matches (blocksOf rs) m m₀ b b' := by
    intro b b' hb
    obtain ⟨e, hr⟩ := hmem hb
    obtain ⟨h₁, h₂, _⟩ := h.data _ hr
    refine ⟨e.1, e.2, ?_, defExtent_extent h.memory h₁, h₂⟩
    rcases placed_inv h.placed hr with ⟨i, hi, hb⟩ | ⟨c, hc, hb⟩
    · obtain ⟨b₁, hb₁, hz⟩ := hs i e hi
      rw [hb₁] at hb; cases hb
      exact hz.extent
    · obtain ⟨b₁, hb₁, hz⟩ := hl c e hc
      rw [hb₁] at hb; cases hb
      exact hz.extent
  constructor
  · refine ⟨h.env.trans (congrArg (·.env) hN.symm), hT, ?_, ?_, ?_⟩
    · intro i a b ha hb
      obtain ⟨c, hc, hb⟩ := Option.bind_eq_some_iff.mp hb
      obtain ⟨e, he⟩ := hs' i c hc
      obtain ⟨a', c', b', ha', hc', hb', hr⟩ := placed_symbol h.placed he
      rw [ha] at ha'; cases ha'
      rw [hc] at hc'; cases hc'
      rw [hlook hr] at hb; cases hb
      exact hb'
    · intro i a b ha hb
      obtain ⟨c, hc, hb⟩ := Option.bind_eq_some_iff.mp hb
      obtain ⟨e, he⟩ := hl' i c hc
      obtain ⟨a', c', b', ha', hc', hb', hr⟩ := placed_literal h.placed he
      rw [ha] at ha'; cases ha'
      rw [hc] at hc'; cases hc'
      rw [hlook hr] at hb; cases hb
      exact hb'
    · intro b' f hf
      obtain ⟨b, hb, hf⟩ := Option.bind_eq_some_iff.mp hf
      obtain ⟨e, hr⟩ := hmem (hback hb)
      exact hasCode_iff ((h.data _ hr).2.2 f hf)
  · refine ⟨opening (blocksOf rs) m m₀ h.right hfits, rfl, rfl, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · intro i b hb
      obtain ⟨e, he⟩ := hs' i b hb
      obtain ⟨a, c, b', _, hc, _, hr⟩ := placed_symbol h.placed he
      dsimp only at hb hc
      rw [hb] at hc; cases hc
      refine ⟨b', ?_, ?_⟩
      · simp only [imageLayout, hb, Option.bind_some]; exact hlook hr
      · show (blocksOf rs).inj b = some (b', 0)
        simp only [Links.inj, hlook hr, Option.map_some]
    · intro i b hb
      obtain ⟨e, he⟩ := hl' i b hb
      obtain ⟨a, c, b', _, hc, _, hr⟩ := placed_literal h.placed he
      dsimp only at hb hc
      rw [hb] at hc; cases hc
      refine ⟨b', ?_, ?_⟩
      · simp only [imageLayout, hb, Option.bind_some]; exact hlook hr
      · show (blocksOf rs).inj b = some (b', 0)
        simp only [Links.inj, hlook hr, Option.map_some]
    · intro b f hf
      have hb : (gs.zip os).lookup b = some (.function f) := by
        change functionAt (gs.zip os) b = some f at hf
        unfold functionAt at hf
        split at hf
        · rename_i hg; cases hf; exact hg
        · contradiction
      have hb := hc _ _ hb
      obtain ⟨e, he⟩ := hs' _ b hb
      obtain ⟨a, c, b', _, hc, _, hr⟩ := placed_symbol h.placed he
      dsimp only at hc
      rw [hb] at hc; cases hc
      refine ⟨b', ?_, ?_⟩
      · show (blocksOf rs).inj b = some (b', 0)
        simp only [Links.inj, hlook hr, Option.map_some]
      · simp only [imageCode, hswap (hof hr), Option.bind_some]
        exact hf
    · intro i b hb
      obtain ⟨c, _, hb⟩ := Option.bind_eq_some_iff.mp hb
      obtain ⟨n, q, _, hx, _⟩ := hfits _ _ (mem_of_lookup hb)
      exact hx.valid
    · intro i b hb
      obtain ⟨c, _, hb⟩ := Option.bind_eq_some_iff.mp hb
      obtain ⟨n, q, _, hx, _⟩ := hfits _ _ (mem_of_lookup hb)
      exact hx.valid
    · intro b' f hf
      obtain ⟨b, hb, _⟩ := Option.bind_eq_some_iff.mp hf
      obtain ⟨n, q, _, hx, _⟩ := hfits _ _ (hback hb)
      exact hx.valid

/-- **A checked program has exactly the typed result in Csem, for all
    evaluation orders.** -/
theorem fits_behaviors [ExternalCalls] (h : fits T p I tp) (hI : image p N = some I) (hN : T.names = I.names)
    (hT : ∀ {a b i}, T.atom a = some i → T.atom b = some i → a = b) {r : Int32}
    (run : Returns p r N) :
    ∀ beh, ProgramBehaves (Csem.semantics tp) beh ↔ beh = .Terminates E0 r := by
  obtain ⟨os, xs, ys, m₀, rs, h⟩ := fits_sound h
  obtain ⟨L, w, hl, hr, hg⟩ := h.linked hI hN hT
  obtain ⟨n, run⟩ := run
  obtain ⟨I', f, hI', hf, hrun⟩ := runProgram_iff.mp run
  rw [hI] at hI'; cases hI'
  obtain ⟨g, f', b, hg', hf', hb, hb', ht⟩ := h.main
  rw [hf] at hg'; cases hg'
  obtain ⟨m, X, hrun⟩ := runMain_iff.mp hrun
  rw [← hN, ← hl] at hrun
  intro beh
  refine Exits.program (.initial_state_intro b _ m₀ h.memory hb hb' ht) ?_ beh
  rw [← hr]
  exact activation L (L.calls n) hg hf' .nil hrun rfl fun u v' _ _ hv => by
    cases hv
    exact Exits.done _

end LCC.Cfrontend.C2CProof.Objects
