/-
  Checked preservation of whole units for the semantics of objects. The
  check compares corresponding definitions: normal forms of bodies, sizes
  of local objects, types and initializers. It is a static test on syntax
  and evaluates neither unit.
-/
import LCC.Cparser.ObjectSame
import LCC.Cparser.ObjectStart
import LCC.Cparser.ObjectLink

namespace LCC.Cparser.CSemantics.Objects
open Mem (Renaming perm valid_block)
open Scalars (Fits Target holds asBlock)

theorem bind_congr {α β : Type} {x : Option α} {f g : α → Option β} (h : ∀ a, f a = g a) :
    x.bind f = x.bind g := by cases x with | none => rfl | some a => exact h a

/-! ## The check -/

/-- The local objects of two functions correspond by position. -/
def paired (f g : C.fundef) : Stamps :=
  ((frame f ++ nested f.fd_body).map (·.1.stamp)).zip ((frame g).map (·.1.stamp))

def extents (N : Names) (ps : List (C.ident × C.typ)) : Option (List (Int × Bool)) :=
  (sizes N true ps).map fun ds => ds.map (·.2)

/-- `g` is `f` with all objects in the header, up to names, stamps, typedefs,
    nesting and the grouping of switch cases. -/
def validateFun (N N' : Names) (f g : C.fundef) : Bool :=
  let ρ := paired f g
  header f && header g && sameType N N' f.fd_ret g.fd_ret &&
    (f.fd_params.map fun p => N.type p.2) == (g.fd_params.map fun p => N'.type p.2) &&
    (nested g.fd_body).isEmpty &&
    extents N (frame f ++ nested f.fd_body) == extents N' (frame g) &&
    decide ((frame f ++ nested f.fd_body).map (·.1.stamp)).Nodup &&
    decide ((frame g).map (·.1.stamp)).Nodup &&
    sameList N N' ρ (flat N f.fd_body) (flat N' g.fd_body) &&
    f.fd_attrib.any structured == g.fd_attrib.any structured

def sameInit (N N' : Names) (x y : C.exp) : Option C.init → Option C.init → Bool
  | none, none => true
  | some i, some j =>
      match steps N false x i, steps N' false y j with
      | some es, some es' => sameArgs N N' [] es es'
      | _, _ => false
  | _, _ => false

def validateObject (N N' : Names) : Object → Object → Bool
  | .function f, .function g => f.fd_name.stamp == g.fd_name.stamp && validateFun N N' f g
  | .variable x t i, .variable y u j =>
      x.stamp == y.stamp && sameType N N' t u && N.const t == N'.const u &&
        sameInit N N' (.mk (.EVar x) t) (.mk (.EVar y) u) i j
  | .external x t, .external y u => x.stamp == y.stamp && x.name == y.name && sameType N N' t u
  | _, _ => false

def validateObjects (N N' : Names) : List Object → List Object → Bool
  | [], [] => true
  | a :: as, b :: bs => validateObject N N' a b && validateObjects N N' as bs
  | _, _ => false

/-- Both units define the same objects in the same order, and call the same
    external functions. -/
def validate (p q : C.program) (N₀ : Names := {}) : Bool :=
  match names p N₀, names q N₀, objects p, objects q with
  | some N, some N', some as, some bs =>
      N.defs == N'.defs && validateObjects N N' as bs &&
        validateObjects N N' (externals p as) (externals q bs) &&
        (as.flatMap objectLiterals).eraseDups == (bs.flatMap objectLiterals).eraseDups &&
        match mains p, mains q with
        | [f], [g] => validateFun N N' f g
        | _, _ => false
  | _, _, _, _ => false

/-! ## Names -/

theorem composites_append (env : Ctypes.composite_env) (xs ys : List Ctypes.composite_definition) :
    Ctypes.add_composite_definitions env (xs ++ ys) =
      (Ctypes.add_composite_definitions env xs).bind (Ctypes.add_composite_definitions · ys) := by
  induction xs generalizing env with
  | nil => rfl
  | cons d xs ih =>
    rcases d with ⟨id, su, m, a⟩
    simp only [List.cons_append, Ctypes.add_composite_definitions]
    cases Ctypes.composite_of_def env id su m a with
    | error e => rfl
    | ok co => exact ih _

theorem add_env {N N' : Names} {g : C.globdecl} (h : N.add g = some N') :
    N'.atom = N.atom ∧ ∃ ds, N'.defs = N.defs ++ ds ∧
      Ctypes.add_composite_definitions N.env ds = .ok N'.env := by
  unfold Names.add at h
  split at h
  · obtain ⟨t, _, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact ⟨rfl, [], by simp, rfl⟩
  · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ms, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · rename_i env he
      cases h
      exact ⟨rfl, _, rfl, he⟩
    · contradiction
  · cases h; exact ⟨rfl, [], by simp, rfl⟩
  · split at h
    · contradiction
    · cases h; exact ⟨rfl, [], by simp, rfl⟩
  · cases h; exact ⟨rfl, [], by simp, rfl⟩

theorem names_env : ∀ {p : C.program} {N N' : Names}, names p N = some N' →
    N'.atom = N.atom ∧ ∃ ds, N'.defs = N.defs ++ ds ∧
      Ctypes.add_composite_definitions N.env ds = .ok N'.env
  | [], N, N', h => by cases h; exact ⟨rfl, [], by simp, rfl⟩
  | g :: p, N, N', h => by
      simp only [names, List.foldlM_cons] at h
      obtain ⟨M, hM, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨h₁, ds, h₂, h₃⟩ := add_env hM
      obtain ⟨k₁, es, k₂, k₃⟩ := names_env (p := p) h
      refine ⟨k₁.trans h₁, ds ++ es, by rw [k₂, h₂, List.append_assoc], ?_⟩
      rw [composites_append, h₃]
      exact k₃

theorem names_same {p q : C.program} {N₀ N N' : Names} (hp : names p N₀ = some N)
    (hq : names q N₀ = some N') (h : N.defs = N'.defs) : N'.toComposites = N.toComposites := by
  obtain ⟨h₁, ds, h₂, h₃⟩ := names_env hp
  obtain ⟨k₁, es, k₂, k₃⟩ := names_env hq
  rw [h₂, k₂] at h
  cases List.append_cancel_left h
  have he : N.env = N'.env := Res.ok.inj (h₃.symm.trans k₃)
  exact (congr (congrArg Composites.mk he) (h₁.trans k₁.symm)).symm

/-! ## Functions -/

variable {N N' : Names} (hK : N'.toComposites = N.toComposites)

theorem params_types : ∀ {ps qs : List (C.ident × C.typ)},
    (ps.map fun p => N.type p.2) = (qs.map fun p => N'.type p.2) → N'.params qs = N.params ps
  | [], [], _ => rfl
  | p :: ps, q :: qs, h => by
      simp only [List.map_cons, List.cons.injEq] at h
      rcases p with ⟨i, t⟩
      rcases q with ⟨j, u⟩
      simp only [Names.params, params_types h.2]
      simp only at h
      rw [h.1]
  | [], _ :: _, h | _ :: _, [], h => by simp at h

include hK in
theorem paramReads_types : ∀ {ps qs : List (C.ident × C.typ)},
    (ps.map fun p => N.type p.2) = (qs.map fun p => N'.type p.2) →
      ∀ vs, paramReads N' qs vs = paramReads N ps vs
  | [], [], _, vs => by cases vs <;> rfl
  | (_, t) :: ps, (_, u) :: qs, h, vs => by
      simp only [List.map_cons, List.cons.injEq] at h
      cases vs with
      | nil => rfl
      | cons v vs => simp only [paramReads, paramReads_types h.2, h.1, hK]
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp at h

include hK in
theorem bindParams_types {ν : Nat → Nat} : ∀ {ps qs : List (C.ident × C.typ)},
    (ps.map fun p => N.type p.2) = (qs.map fun p => N'.type p.2) →
      ∀ E vs m, bindParams N' qs (E.map fun s => (ν s.1, s.2)) vs m = bindParams N ps E vs m
  | [], [], _, E, vs, m => by cases vs <;> simp [bindParams]
  | (_, t) :: ps, (_, u) :: qs, h, E, vs, m => by
      simp only [List.map_cons, List.cons.injEq] at h
      cases E with
      | nil => simp [bindParams]
      | cons e E =>
        cases vs with
        | nil => simp [bindParams]
        | cons v vs => simp only [List.map_cons, bindParams, bindParams_types h.2, h.1, hK]
  | [], _ :: _, h, _, _, _ | _ :: _, [], h, _, _, _ => by simp at h

variable {Λ : Layout} {φ : Oracle} {n : Nat} {f g : C.fundef}

theorem sizes_stamps {live : Bool} : ∀ {ps : List (C.ident × C.typ)} {ds},
    sizes N live ps = some ds → ds.map (·.1) = ps.map (·.1.stamp)
  | [], ds, h => by cases h; rfl
  | p :: ps, ds, h => by
      simp only [sizes, List.mapM_cons] at h
      obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨ds', hs, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨t, _, hd⟩ := Option.bind_eq_some_iff.mp hd
      cases h; cases hd
      simp only [List.map_cons, List.cons.injEq, true_and]
      exact sizes_stamps hs

theorem mem_lookup : ∀ {ρ : Stamps}, (ρ.map (·.1)).Nodup → ∀ {i j}, (i, j) ∈ ρ → ρ.lookup i = some j
  | (a, b) :: ρ, h, i, j, hm => by
      rw [List.map_cons, List.nodup_cons] at h
      rw [List.lookup_cons]
      rcases List.mem_cons.mp hm with hi | hi
      · cases hi; simp
      · have : (i == a) = false := by
          rw [beq_eq_false_iff_ne]
          rintro rfl
          exact h.1 (List.mem_map_of_mem (f := (·.1)) hi)
        rw [this]
        exact mem_lookup h.2 hi

/-- Lists that differ in the stamps differ by the correspondence of the stamps. -/
theorem others {α : Type} {ρ : Stamps} (hρ : (ρ.map (·.1)).Nodup) : ∀ {xs ys : List (Nat × α)},
    xs.map (·.2) = ys.map (·.2) → (∀ p ∈ (xs.map (·.1)).zip (ys.map (·.1)), p ∈ ρ) →
      ys = xs.map fun s => (other ρ s.1, s.2)
  | [], [], _, _ => rfl
  | (i, a) :: xs, (j, b) :: ys, h, hp => by
      simp only [List.map_cons, List.cons.injEq] at h
      simp only [List.map_cons, List.zip_cons_cons, List.mem_cons, forall_eq_or_imp] at hp
      obtain ⟨rfl, h⟩ := h
      rw [List.map_cons, ← others hρ h hp.2]
      simp only [other, mem_lookup hρ hp.1, Option.getD_some]
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp at h

theorem allocate_others (ν : Nat → Nat) : ∀ (ds : List (Nat × Int × Bool)) (m : Mem),
    allocate (ds.map fun s => (ν s.1, s.2)) m =
      ((allocate ds m).1.map fun s => (ν s.1, s.2), (allocate ds m).2)
  | [], _ => rfl
  | (i, n, live) :: ds, m => by
      simp only [List.map_cons, allocate, allocate_others ν ds]

theorem allocate_stamps : ∀ (ds : List (Nat × Int × Bool)) (m : Mem),
    (allocate ds m).1.map (·.1) = ds.map (·.1)
  | [], _ => rfl
  | (i, n, live) :: ds, m => by simp only [List.map_cons, allocate, allocate_stamps ds]

include hK in
/-- The passes change nothing that a run of the lowered function sees. -/
theorem validateFun_run (h : validateFun N N' f g) (vs : List Val) (m : Mem) :
    runFun N' Λ φ n g vs m = runFun N Λ φ n (lower N f) vs m := by
  simp only [validateFun, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hf, hg⟩, hr⟩, hp⟩, hn⟩, hs⟩, hd⟩, hd'⟩, hb⟩, _⟩ := h
  rw [← runFun_lower hn]
  -- Both functions have the same number of objects.
  simp only [runFun, lower_header, lower_frame, lower_nested, hn, List.append_nil, hg, hf]
  simp only [lower, sameType_eq hr]
  refine bind_congr fun _ => bind_congr fun R => ?_
  simp only [extents] at hs
  cases h₁ : sizes N true (frame f ++ nested f.fd_body) with
  | none =>
    rw [h₁] at hs
    cases h₂ : sizes N' true (frame g) with
    | none => rfl
    | some => rw [h₂] at hs; contradiction
  | some ds =>
    rw [h₁] at hs
    cases h₂ : sizes N' true (frame g) with
    | none => rw [h₂] at hs; contradiction
    | some ds' =>
      rw [h₂] at hs
      simp only [Option.map_some, Option.some.injEq] at hs
      have k₁ := sizes_stamps h₁
      have k₂ := sizes_stamps h₂
      have hlen : (ds.map (·.1)).length = (ds'.map (·.1)).length := by
        simpa using congrArg List.length hs
      have hρ : paired f g = (ds.map (·.1)).zip (ds'.map (·.1)) := by rw [k₁, k₂]; rfl
      have hl : (paired f g).map (·.1) = ds.map (·.1) := by
        rw [hρ]; exact List.map_fst_zip (Nat.le_of_eq hlen)
      have hl' : (paired f g).map (·.2) = ds'.map (·.1) := by
        rw [hρ]; exact List.map_snd_zip (Nat.le_of_eq hlen.symm)
      have hbody := sameList_alike hK (by rw [hl', k₂]; exact hd') hb
      have he : ds' = ds.map fun s => (other (paired f g) s.1, s.2) :=
        others (by rw [hl, k₁]; exact hd) hs fun p hp => by rw [hρ]; exact hp
      have hnil : ∀ N : Names, sizes N false [] = some [] := fun _ => rfl
      simp only [hnil, Option.bind_eq_bind, Option.bind_some, List.append_nil, he, allocate_others,
        bindParams_types hK hp, paramReads_types hK hp, List.length_map]
      refine bind_congr fun m₂ => ?_
      have hΓ : Ctx.Fits ⟨N, Λ, φ, (allocate ds m).1⟩ N (paired f g) :=
        ⟨rfl, by rw [hl]; exact allocate_stamps ds m⟩
      have hrun : run ⟨N', Λ, φ, (allocate ds m).1.map fun s => (other (paired f g) s.1, s.2)⟩ R n m₂
          (asBlock (flat N' g.fd_body)) =
          run ⟨N, Λ, φ, (allocate ds m).1⟩ R n m₂ (asBlock (flat N f.fd_body)) := by
        rw [run_flat_block, run_flat_block]
        exact hbody.run _ R n m₂ hΓ
      have hres : (fun l m' => resume ⟨N', Λ, φ, (allocate ds m).1.map fun s =>
            (other (paired f g) s.1, s.2)⟩ R n (.label l) m' (asBlock (flat N' g.fd_body))) =
          fun l m' => resume ⟨N, Λ, φ, (allocate ds m).1⟩ R n (.label l) m' (asBlock (flat N f.fd_body)) := by
        funext l m'
        rw [resume_flat_block, resume_flat_block]
        exact hbody.resume _ R n _ m' hΓ
      simp only [hrun, hres, ← List.map_drop, ← List.map_take, List.map_map]
      rfl

theorem structured_hint (a : C.attributes) : (a.filter structured).all hint = true := by
  refine List.all_eq_true.mpr fun x hx => ?_
  have h := (List.mem_filter.mp hx).2
  cases x <;> simp_all [structured, hint]

theorem structured_any (a : C.attributes) : (a.filter structured).any structured = a.any structured := by
  induction a with
  | nil => rfl
  | cons x a ih => cases h : structured x <;> simp [h, ih]

/-- The type of a function depends on its attributes only by the mark. -/
theorem funType_eq (N : Names) (f : C.fundef) : funType N f = (N.params f.fd_params).bind fun ts =>
    (N.type f.fd_ret).map fun t => .Tfunction ts t
      (if f.fd_attrib.any structured then { cc_default with cc_structret := true } else cc_default) := by
  simp only [funType, Names.type, structured_hint, structured_any, Bool.false_eq_true, if_false]
  cases N.params f.fd_params <;> cases N.type f.fd_ret <;> rfl

theorem validateFun_type (h : validateFun N N' f g) : funType N' g = funType N f := by
  simp only [validateFun, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, hr⟩, hp⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hs⟩ := h
  simp only [funType_eq, params_types hp, sameType_eq hr, hs]

/-! ## Objects with static storage -/

theorem validateObjects_stamps {as bs : List Object} (h : validateObjects N N' as bs) :
    bs.map Object.stamp = as.map Object.stamp := by
  fun_induction validateObjects N N' as bs with
  | case1 => rfl
  | case2 a as b bs ih =>
    simp only [Bool.and_eq_true] at h
    simp only [List.map_cons, ih h.2]
    congr 1
    cases a <;> cases b <;> simp_all [validateObject, Object.stamp]
  | case3 => contradiction

include hK in
theorem validateObjects_extents {as bs : List Object} (h : validateObjects N N' as bs) :
    bs.mapM (Object.extent N') = as.mapM (Object.extent N) := by
  fun_induction validateObjects N N' as bs with
  | case1 => rfl
  | case2 a as b bs ih =>
    simp only [Bool.and_eq_true] at h
    simp only [List.mapM_cons, ih h.2]
    have : Object.extent N' b = Object.extent N a := by
      cases a <;> cases b <;>
        simp only [validateObject, Bool.and_eq_true, Bool.false_eq_true, false_and] at h
      · rfl
      · simp only [Object.extent, sameType_eq h.1.1.1.2, ← beq_iff_eq.mp h.1.1.2, hK]
      · rfl
    rw [this]
  | case3 => contradiction

include hK in
theorem setUp_same (Λ : Layout) {as bs : List Object} (h : validateObjects N N' as bs) :
    ∀ m, setUp N' Λ bs m = setUp N Λ as m := by
  fun_induction validateObjects N N' as bs with
  | case1 => intro m; rfl
  | case2 a as b bs ih =>
    intro m
    simp only [Bool.and_eq_true] at h
    have ih := ih h.2
    cases a <;> cases b <;>
      simp only [validateObject, Bool.and_eq_true, Bool.false_eq_true, false_and] at h
    · simp only [setUp, ih]
    · rename_i x t i y u j
      have hi := h.1.2
      unfold sameInit at hi
      split at hi
      · simp only [setUp, ih]
      · split at hi
        · rename_i hs hs'
          simp only [setUp, hs, hs', Option.bind_eq_bind, Option.bind_some]
          have := perform_alike hK (by simp) (Γ := ⟨N, Λ, fun _ _ _ _ => none, []⟩) ⟨rfl, rfl⟩ hi m
          simp only [Ctx.renamed, List.map_nil] at this
          rw [this]
          simp only [ih]
        · contradiction
      · contradiction
    · simp only [setUp, ih]
  | case3 => contradiction

/-- Corresponding blocks hold corresponding functions. -/
theorem functionAt_same {as bs : List Object} (h : validateObjects N N' as bs) (b : Block) :
    ∀ gs : List Block, (functionAt (gs.zip as) b = none ∧ functionAt (gs.zip bs) b = none) ∨
      ∃ f g, functionAt (gs.zip as) b = some f ∧ functionAt (gs.zip bs) b = some g ∧
        validateFun N N' f g := by
  fun_induction validateObjects N N' as bs with
  | case1 => intro gs; simp [functionAt]
  | case2 x xs y ys ih =>
    simp only [Bool.and_eq_true] at h
    intro gs
    cases gs with
    | nil => simp [functionAt]
    | cons c gs =>
      simp only [List.zip_cons_cons, functionAt, List.lookup_cons]
      cases hc : b == c
      · exact ih h.2 gs
      · cases x <;> cases y <;>
          simp only [validateObject, Bool.and_eq_true, Bool.false_eq_true, false_and] at h
        · exact .inr ⟨_, _, rfl, rfl, h.1.2⟩
        · exact .inl ⟨rfl, rfl⟩
        · exact .inl ⟨rfl, rfl⟩
  | case3 => contradiction

include hK in
theorem place_same {as bs : List Object} (h : validateObjects N N' as bs)
    (hl : (as.flatMap objectLiterals).eraseDups = (bs.flatMap objectLiterals).eraseDups) :
    place N' bs = place N as := by
  have hlen : bs.length = as.length := by
    simpa using congrArg List.length (validateObjects_stamps h)
  simp only [place, validateObjects_stamps h, validateObjects_extents hK h, ← hl, hlen,
    setUp_same hK _ h]

/-! ## Calls -/

include hK in
theorem call_same {code code' : Block → Option C.fundef}
    (hc : ∀ b, (code b = none ∧ code' b = none) ∨
      ∃ f g, code b = some f ∧ code' b = some g ∧ validateFun N N' f g) (n : Nat) :
    call N' Λ code' n = call N Λ (fun b => (code b).map (lower N)) n := by
  induction n with
  | zero => funext b t vs m; rfl
  | succ n ih =>
    funext b t vs m
    simp only [call, ih]
    rcases hc b with ⟨h₁, h₂⟩ | ⟨f, g, h₁, h₂, h⟩
    · simp [h₁, h₂]
    · simp only [h₁, h₂, Option.bind_eq_bind, Option.bind_some, Option.map_some,
        validateFun_type h, lower_type, validateFun_run hK h]
      rfl

/-! ## Units -/

theorem image_same {p q : C.program} {N₀ N N' : Names} {as bs : List Object}
    (hp : names p N₀ = some N) (hq : names q N₀ = some N') (ha : objects p = some as)
    (hb : objects q = some bs) (hK : N'.toComposites = N.toComposites)
    (h : validateObjects N N' as bs)
    (hl : (as.flatMap objectLiterals).eraseDups = (bs.flatMap objectLiterals).eraseDups)
    {I : Image} (hI : image p N₀ = some I) :
    ∃ I', image q N₀ = some I' ∧ I.names = N ∧ I'.names = N' ∧ I'.layout = I.layout ∧
      I'.mem = I.mem ∧ ∀ n, call N' I.layout I'.code n = call N I.layout I.lowered.code n := by
  simp only [image, hp, ha, Option.bind_eq_bind, Option.bind_some] at hI
  obtain ⟨⟨gs, Λ, m⟩, hm, hI⟩ := Option.bind_eq_some_iff.mp hI
  cases hI
  refine ⟨⟨N', Λ, functionAt (gs.zip bs), m⟩, ?_, rfl, rfl, rfl, rfl, fun n => ?_⟩
  · simp only [image, hq, hb, Option.bind_eq_bind, Option.bind_some, place_same hK h hl, hm]
    rfl
  · exact call_same hK (fun b => functionAt_same h b gs) n

/-- A defined result before the passes is the result after them, at the
    same or any larger budget. -/
theorem validate_run {p q : C.program} {N₀ : Names} (hc : validate p q N₀) {n n' : Nat}
    (hn : n ≤ n') {r : Int32} (h : runProgram n p N₀ = some r) : runProgram n' q N₀ = some r := by
  unfold validate at hc
  split at hc
  · rename_i N N' as bs hp hq ha hb
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨⟨⟨hd, ho⟩, _⟩, hl⟩, hm⟩ := hc
    have hK := names_same hp hq hd
    obtain ⟨I, f, hI, hf, h⟩ := runProgram_iff.mp h
    obtain ⟨I', hI', hN, hN', hΛ, hM, hcall⟩ := image_same hp hq ha hb hK ho hl hI
    split at hm
    · rename_i f' g hf' hg
      rw [hf] at hf'; cases hf'
      refine runProgram_iff.mpr ⟨I', g, hI', hg, ?_⟩
      obtain ⟨m, X, h⟩ := runMain_iff.mp (runMain_lowered hI hn h)
      refine runMain_iff.mpr ⟨m, X, ?_⟩
      rw [hN', hΛ, hM, hcall, validateFun_run hK hm, ← hN]
      exact h
    · contradiction
  · contradiction

theorem validate_returns {p q : C.program} {N₀ : Names} (hc : validate p q N₀) {r : Int32}
    (h : Returns p r N₀) : Returns q r N₀ :=
  let ⟨n, h⟩ := h
  ⟨n, validate_run hc (Nat.le_refl n) h⟩

end LCC.Cparser.CSemantics.Objects
