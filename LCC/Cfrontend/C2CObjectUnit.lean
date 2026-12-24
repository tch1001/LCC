/-
  A checker for converted units over objects. It compares the program that
  C2C gave with the pure translation of each function, its external
  functions with the declarations of the unit, and the memory of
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
open Cparser.CSemantics.Objects hiding Local World Room join events_append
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

/-- The program has in block `b` the translation of a defined function, or
    the external function with the name and the type of the declaration. The
    functions that CompCert treats in its own way, such as `malloc`, are no
    external functions in this sense. -/
def hasCode (ge : genv) (T : Table) (c : Callee) (b : Block) : Bool :=
  match c, Genv.find_funct_ptr ge.genv_genv b with
  | .defined f, some (.Internal g) => match trFun T f with
    | some f' => f' = g
    | none => false
  | .external name u, some (.External ef ts t cc) =>
    ef = extern name (signature_of_type ts t cc) &&
      T.names.type u = some (.Tfunction ts t cc)
  | _, _ => false

theorem hasCode_found {ge : genv} {T : Table} {c : Callee} {b : Block} (h : hasCode ge T c b) :
    Found T ge b c := by
  unfold hasCode at h
  split at h
  · rename_i f g hb
    split at h
    · rename_i f' hf
      have h := of_decide_eq_true h
      subst h
      exact .defined hf hb
    · contradiction
  · rename_i name u ef ts t cc hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, h⟩ := h
    exact .external h hb
  · contradiction

/-- `x` is an import of the function that the unit declares as `x.base`. -/
def variantFits (T : Table) (Λ : Layout) (code : Block → Option Callee) (x : Variant) : Bool :=
  match (Λ.symbol x.base).bind code, (Λ.symbol x.id.stamp).bind code, x.fn with
  | some (.external name t), some (.external name' t'), .Tfunction us r _ =>
    !special name && name = name' && us = x.args && T.names.type t' = some x.fn && T.global x.id.stamp = some x.atom &&
      match T.names.type t with
      | some (.Tfunction _ r' _) => r = r'
      | _ => false
  | _, _, _ => false

theorem variantFits_inv {T : Table} {Λ : Layout} {code : Block → Option Callee} {x : Variant}
    (h : variantFits T Λ code x) : ∃ b b' name t t' ts r cc cc', special name = false ∧ Λ.symbol x.base = some b ∧
      code b = some (.external name t) ∧ T.names.type t = some (.Tfunction ts r cc) ∧
      Λ.symbol x.id.stamp = some b' ∧ code b' = some (.external name t') ∧
      T.names.type t' = some x.fn ∧ x.fn = .Tfunction x.args r cc' ∧
      T.global x.id.stamp = some x.atom := by
  unfold variantFits at h
  split at h <;> try contradiction
  rename_i name t name' t' us r cc' h₁ h₂ h₃
  obtain ⟨b, hb, h₁⟩ := Option.bind_eq_some_iff.mp h₁
  obtain ⟨b', hb', h₂⟩ := Option.bind_eq_some_iff.mp h₂
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hn, rfl⟩, rfl⟩, h₄⟩, h₅⟩, h⟩ := h
  split at h <;> try contradiction
  rename_i ts r' cc ht
  cases of_decide_eq_true h
  exact ⟨b, b', name, t, t', ts, _, cc, cc', by simpa using hn, hb, h₁, ht, hb', h₂, h₄, h₃, h₅⟩

/-- `i` is the function `__builtin_fabs` of the unit. -/
def absoluteFits (T : Table) (Λ : Layout) (code : Block → Option Callee) (i : Nat) : Bool :=
  match (Λ.symbol i).bind code with
  | some (.external name u) => name = "__builtin_fabs" && T.names.type u = some absoluteType
  | _ => false

/-- The start of a unit: its names, places, functions and memory. -/
abbrev Start := Cparser.CSemantics.Objects.Linked

def blocksOf (rs : List Placed) : Links := rs.map fun r => (r.1, r.2.1)

/-- The program has no volatile global variable. -/
def quietProgram (tp : Csyntax.program) : Bool :=
  tp.prog_defs.all fun
    | (_, .Gvar v) => !v.gvar_volatile
    | _ => true

theorem quietProgram_still {tp : Csyntax.program} (h : quietProgram tp) : Realizes.Still (globalenv tp) := by
  intro b
  cases hb : Genv.block_is_volatile (globalenv tp).genv_genv b with
  | false => rfl
  | true =>
    unfold Genv.block_is_volatile at hb
    split at hb <;> try contradiction
    next v hv =>
    obtain ⟨id, hm⟩ := Genv.find_def_inversion _ (Genv.find_var_info_iff.mp hv)
    have := List.all_eq_true.mp h _ hm
    simp only [hb, Bool.not_true, Bool.false_eq_true] at this

/-- The data of a unit with the objects `os` and the main function `f` fits. -/
structure Fits (T : Table) (os : List Object) (f : C.fundef) (I : Start) (tp : Csyntax.program)
    (xs : List (Nat × (Int × Permission))) (ys : List (C.constant × (Int × Permission)))
    (m₀ : Mem) (rs : List Placed) : Prop where
  sizes : objectExtents I.names os = some xs
  literals : literalExtents os = some ys
  memory : Genv.init_mem (program_of_program tp) = some m₀
  placed : placed (globalenv tp) T I.layout xs ys = some rs
  left : ((blocksOf rs).map (·.1)).Nodup
  right : ((blocksOf rs).map (·.2)).Nodup
  data : ∀ r ∈ rs, defExtent (globalenv tp).genv_genv r.2.1 = some r.2.2 ∧
    (r.2.2.2 = .Nonempty ∨ bytesFit (blocksOf rs) I.mem m₀ r.1 r.2.1 r.2.2.1) ∧
    ∀ c, I.code r.1 = some c → Found T (globalenv tp) r.2.1 c
  env : tp.prog_comp_env = I.names.env
  still : quietProgram tp
  main : ∃ f' b, trFun T f = some f' ∧
    Genv.find_symbol (globalenv tp).genv_genv tp.prog_main = some b ∧
    Genv.find_funct_ptr (globalenv tp).genv_genv b = some (.Internal f') ∧
    type_of_function f' = .Tfunction [] type_int32s cc_default
  variants : ∀ x ∈ T.variants, variantFits T I.layout I.code x
  absolutes : ∀ i ∈ T.absolutes, absoluteFits T I.layout I.code i

def fits (T : Table) (os : List Object) (f : C.fundef) (I : Start) (tp : Csyntax.program) : Bool :=
  let ge := globalenv tp
  match Genv.init_mem (program_of_program tp), objectExtents I.names os, literalExtents os with
  | some m₀, some xs, some ys =>
    match placed ge T I.layout xs ys with
    | some rs =>
      let ρ := blocksOf rs
      (ρ.map (·.1)).Nodup && (ρ.map (·.2)).Nodup &&
      rs.all (fun r => defExtent ge.genv_genv r.2.1 = some r.2.2 &&
        (r.2.2.2 = .Nonempty || bytesFit ρ I.mem m₀ r.1 r.2.1 r.2.2.1) &&
        match I.code r.1 with
        | some c => hasCode ge T c r.2.1
        | none => true) &&
      PTree.beq sameComposite tp.prog_comp_env I.names.env && quietProgram tp &&
      T.variants.all (variantFits T I.layout I.code) && T.absolutes.all (absoluteFits T I.layout I.code) &&
      match trFun T f, Genv.find_symbol ge.genv_genv tp.prog_main with
      | some f', some b => hasCode ge T (.defined f) b &&
        type_of_function f' = .Tfunction [] type_int32s cc_default
      | _, _ => false
    | none => false
  | _, _, _ => false

theorem fits_sound {T : Table} {os : List Object} {f : C.fundef} {I : Start} {tp : Csyntax.program}
    (h : fits T os f I tp) : ∃ xs ys m₀ rs, Fits T os f I tp xs ys m₀ rs := by
  unfold fits at h
  dsimp only at h
  split at h <;> try contradiction
  rename_i m₀ xs ys hm hxs hys
  split at h <;> try contradiction
  rename_i rs hrs
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₇⟩, h₆⟩, h₈⟩, h₅⟩ := h
  split at h₅ <;> try contradiction
  rename_i f' b hf' hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h₅
  cases hasCode_found h₅.1 with
  | defined hg hg' =>
  rw [hf'] at hg; cases hg
  refine ⟨xs, ys, m₀, rs, hxs, hys, hm, hrs, h₁, h₂, fun r hr => ?_, sameEnv h₄, h₇, ⟨f', b, hf', hb, hg', h₅.2⟩,
    List.all_eq_true.mp h₆, List.all_eq_true.mp h₈⟩
  have := List.all_eq_true.mp h₃ r hr
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := this
  refine ⟨h₁, h₂, fun c hc => ?_⟩
  rw [hc] at h₃
  exact hasCode_found h₃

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

def imageCode (code : Block → Option Callee) (ρ : Links) : Block → Option Callee :=
  fun b => ((ρ.map Prod.swap).lookup b).bind code

variable {T : Table} {f : C.fundef} {I : Start} {tp : Csyntax.program}
  {os : List Object} {gs : List Block} {xs : List (Nat × (Int × Permission))}
  {ys : List (C.constant × (Int × Permission))} {m₀ : Mem} {rs : List Placed}

/-- The checked program is linked to the unit, and its start is related to
    the typed one. -/
theorem Fits.linked (h : Fits T os f I tp xs ys m₀ rs)
    (hp : place I.names os = some (gs, I.layout, I.mem)) (hC : I.code = calleeAt (gs.zip os))
    (hN : T.names = I.names) (hT : ∀ {a b i}, T.atom a = some i → T.atom b = some i → a = b) :
    Linked T (globalenv tp) (imageLayout I.layout (blocksOf rs)) (imageCode I.code (blocksOf rs)) ∧
    ∃ w : World, w.left = I.mem ∧ w.right = m₀ ∧
      Global (imageLayout I.layout (blocksOf rs)) (imageCode I.code (blocksOf rs)) w I.layout I.code := by
  obtain ⟨N, Λ, code, m⟩ := I
  dsimp only at hp hC hN ⊢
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
  -- a named function, in both numberings
  have hnamed : ∀ {i b}, Λ.symbol i = some b → ∃ b', (blocksOf rs).lookup b = some b' ∧
      ((blocksOf rs).map Prod.swap).lookup b' = some b ∧ ∀ a, T.global i = some a →
        Genv.find_symbol (globalenv tp).genv_genv a = some b' := by
    intro i b hb
    obtain ⟨e, he⟩ := hs' i b hb
    obtain ⟨a, c, b', ha, hc, hb', hr⟩ := placed_symbol h.placed he
    dsimp only at hc
    rw [hb] at hc; cases hc
    exact ⟨b', hlook hr, hswap (hof hr), fun a' ha' => by rw [ha] at ha'; cases ha'; exact hb'⟩
  constructor
  · refine ⟨h.env.trans (congrArg (·.env) hN.symm), quietProgram_still h.still, hT, ?_, ?_, ?_, ?_, ?_⟩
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
      exact (h.data _ hr).2.2 f hf
    · intro i us x hx b₁ hb₁
      unfold Table.variant at hx
      have hmatch := List.find?_some hx
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hmatch
      obtain ⟨rfl, rfl⟩ := hmatch
      obtain ⟨b, b', name, t, t', ts, r, cc, cc', h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ :=
        variantFits_inv (h.variants x (List.mem_of_find?_eq_some hx))
      dsimp only at h₁ h₂ h₄ h₅
      obtain ⟨c, hc, hback₁, _⟩ := hnamed h₁
      obtain ⟨c', hc', hback₂, hsym⟩ := hnamed h₄
      simp only [imageLayout, h₁, Option.bind_some, hc, Option.some.injEq] at hb₁
      subst hb₁
      refine ⟨name, t, ts, r, cc, cc', x.id.stamp, t', c', h₀, ?_, h₃, ?_, ?_, h₆, h₇, hsym _ h₈⟩
      · simp only [imageCode, hback₁, Option.bind_some, h₂]
      · simp only [imageLayout, h₄, Option.bind_some, hc']
      · simp only [imageCode, hback₂, Option.bind_some, h₅]
    · intro i hi b₁ hb₁
      have hfit := h.absolutes i hi
      unfold absoluteFits at hfit
      split at hfit <;> try contradiction
      rename_i name u hu
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hfit
      obtain ⟨rfl, ht⟩ := hfit
      obtain ⟨b, hb, hu⟩ := Option.bind_eq_some_iff.mp hu
      obtain ⟨c, hc, hback₁, _⟩ := hnamed hb
      dsimp only at hb
      simp only [imageLayout, hb, Option.bind_some, hc, Option.some.injEq] at hb₁
      subst hb₁
      exact ⟨u, by simp only [imageCode, hback₁, Option.bind_some]; exact hu, ht⟩
  · refine ⟨opening (blocksOf rs) m m₀ h.right hfits, rfl, rfl, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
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
    · intro i b' f hb hf
      obtain ⟨b, hs, hb⟩ := Option.bind_eq_some_iff.mp hb
      obtain ⟨c, hc, hback', _⟩ := hnamed hs
      rw [hb] at hc; cases hc
      refine ⟨b, hs, ?_, ?_⟩
      · show (blocksOf rs).inj b = some (b', 0)
        simp only [Links.inj, hb, Option.map_some]
      · simpa only [imageCode, hback', Option.bind_some] using hf
    · intro b f hf
      obtain ⟨o, hb⟩ : ∃ o, (gs.zip os).lookup b = some o := by
        rw [hC] at hf
        unfold calleeAt at hf
        split at hf
        · exact ⟨_, by assumption⟩
        · exact ⟨_, by assumption⟩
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

/-- **A checked program has exactly the typed result and the typed events
    in Csem, for all evaluation orders.** -/
theorem fits_behaviors [ExternalCalls] {X : Model} {calm : Calm} (hX : AgreesAs X calm) (hP : Suits T X) (h : fits T os f I tp)
    (hp : place I.names os = some (gs, I.layout, I.mem)) (hC : I.code = calleeAt (gs.zip os))
    (hN : T.names = I.names) (hT : ∀ {a b i}, T.atom a = some i → T.atom b = some i → a = b)
    {n : Nat} {r : Int32 × Trace} (run : runLinkedMain X n I f = some r) :
    ∀ beh, ProgramBehaves (Csem.semantics tp) beh ↔ beh = .Terminates r.2 r.1 := by
  obtain ⟨xs, ys, m₀, rs, h⟩ := fits_sound h
  obtain ⟨L, w, hl, hr, hg⟩ := h.linked hp hC hN hT
  obtain ⟨⟨v, m, Z⟩, hrun, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨f', b, hf', hb, hb', ht⟩ := h.main
  cases v <;> try contradiction
  cases run
  rw [← hN, ← hl] at hrun
  intro beh
  refine Runs.program (.initial_state_intro b _ m₀ h.memory hb hb' ht) ?_ beh
  rw [← hr]
  exact activation hX hP L (L.calls hX hP n) hg hf' .nil hrun rfl fun u v' _ _ hv => by
    cases hv
    exact Runs.done (r := (_, _)) _

end LCC.Cfrontend.C2CProof.Objects
