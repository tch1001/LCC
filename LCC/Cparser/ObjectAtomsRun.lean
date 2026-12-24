/-
  Expressions, statements, functions and whole units give the same results
  for every choice of the atoms of tags and fields.
-/
import LCC.Cparser.ObjectAtoms

set_option linter.unusedSectionVars false

namespace LCC.Cparser.CSemantics.Objects

variable {σ : Ident → Ident} {a b : String → Ident}

/-! ## Expressions -/

theorem recolorList_map (ts : List Ctypes.type) : recolorList σ ts = ts.map (recolor σ) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => rw [recolorList, ih]; rfl

theorem recolorList_append (ts us : List Ctypes.type) :
    recolorList σ (ts ++ us) = recolorList σ ts ++ recolorList σ us := by
  simp only [recolorList_map, List.map_append]

theorem recolor_default (t : Ctypes.type) : Ctypes.default_argument_conversion (recolor σ t) =
    recolor σ (Ctypes.default_argument_conversion t) := by
  cases t with
  | Tint s g x => cases s <;> rfl
  | _ => rfl

/-- The same activation with other atoms. -/
structure CtxAtoms (σ : Ident → Ident) (a b : String → Ident) (Γ Γ' : Ctx) : Prop where
  names : NamesRel σ a b Γ.names Γ'.names
  layout : Γ'.layout = Γ.layout
  call : OracleEq σ Γ.call Γ'.call
  slots : Γ'.slots = Γ.slots

section
variable {Γ Γ' : Ctx} (hr : Recoloring σ a b) (hΓ : CtxAtoms σ a b Γ Γ')
include hr hΓ

omit hr in
theorem CtxAtoms.type (e : C.exp) : Γ'.type e = (Γ.type e).map (recolor σ) := hΓ.names.type e.etyp

omit hr in
theorem CtxAtoms.find (i : Nat) : Γ'.find i = Γ.find i := by
  simp only [Ctx.find, hΓ.slots, hΓ.layout]

mutual
theorem recolor_eval : ∀ (e : C.exp) (m : Mem), eval Γ' m e = eval Γ m e
  | .mk (.EConst c) _, m => by cases c <;> simp only [eval, hΓ.layout]
  | .mk (.ESizeof t) _, m => by
      simp only [eval, hΓ.names.type]
      cases Γ.names.type t <;> simp [recolor_size hΓ.names.comps]
  | .mk (.EAlignof t) _, m => by
      simp only [eval, hΓ.names.type]
      cases Γ.names.type t <;> simp [recolor_alignof hΓ.names.comps.env]
  | .mk (.EVar id) _, m => by simp only [eval, hΓ.find]
  | .mk (.EUnop op e) _, m => by
      simp only [eval, hΓ.type, recolor_eval e]
      cases Γ.type e <;> simp [recolor_evalUnary hr hΓ.names.comps]
  | .mk (.EBinop op x y u) _, m => by
      simp only [eval, hΓ.type, hΓ.names.type, recolor_eval x, recolor_eval y]
      cases Γ.type x <;> cases Γ.type y <;> simp [recolor_evalBinary hr hΓ.names.comps]
  | .mk (.EConditional c x y) u, m => by
      simp only [eval, hΓ.type, hΓ.names.type, recolor_eval c, recolor_eval x, recolor_eval y]
      cases Γ.type c <;> cases Γ.type x <;> cases Γ.type y <;> cases Γ.names.type u <;>
        simp [recolor_evalConditional hr hΓ.names.comps]
  | .mk (.ECast t e) _, m => by
      simp only [eval, hΓ.type, hΓ.names.type, recolor_eval e]
      cases Γ.type e <;> cases Γ.names.type t <;> simp [recolor_converted hr hΓ.names.comps]
  | .mk (.ECall f args) _, m => by
      simp only [eval, hΓ.type, recolor_eval f]
      cases Γ.type f with
      | none => rfl
      | some t =>
        have hf : Γ'.further (recolor σ t) args = (Γ.further t args).map (recolorList σ) := by
          simp only [Ctx.further, recolor_fun]
          cases Cop.classify_fun t with
          | fun_default => rfl
          | fun_case_f ts r cc =>
            dsimp only
            split
            · rw [recolorList_map, List.length_map]
              have hΓt : ∀ e, Γ'.type e = (Γ.type e).map (recolor σ) := hΓ.type
              generalize args.drop ts.length = as
              induction as with
              | nil => rfl
              | cons a as ih =>
                rw [List.mapM_cons, List.mapM_cons, ih, hΓt]
                cases Γ.type a with
                | none => rfl
                | some u =>
                  cases as.mapM fun e => (Γ.type e).map Ctypes.default_argument_conversion <;>
                    simp [recolorList, recolor_default]
            · rfl
        simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, hf]
        cases Γ.further t args with
        | none => rfl
        | some us =>
          exact recolor_evalCall hr hΓ.names.comps hΓ.call t _ fun m ts => by
            rw [← recolorList_append]; exact recolor_evalArgs args m (ts ++ us)
  | .mk (.ECompound ..) _, m => rfl

theorem recolor_evalArgs : ∀ (as : List C.exp) (m : Mem) (ts : List Ctypes.type),
    evalArgs Γ' m as (recolorList σ ts) = evalArgs Γ m as ts
  | [], m, [] => rfl
  | [], m, _ :: _ => rfl
  | _ :: _, m, [] => rfl
  | x :: as, m, t :: ts => by
      simp only [recolorList, evalArgs, hΓ.type, recolor_eval x, recolor_evalArgs as]
      cases Γ.type x <;> simp [recolor_converted hr hΓ.names.comps]
end

theorem recolor_value (m : Mem) (e : C.exp) : value Γ' m e = value Γ m e := by
  simp only [value, hΓ.type, recolor_eval hr hΓ]
  cases Γ.type e <;> simp [recolor_load hr hΓ.names.comps]

/-- The same expressions count: the types `int` and `long` have no names. -/
theorem CtxAtoms.counts (e : C.exp) : counts Γ'.names e = counts Γ.names e := by
  rcases e with ⟨d, ty⟩
  cases d <;> try rfl
  rename_i op x
  rcases x with ⟨da, t⟩
  cases da <;> try rfl
  simp only [Objects.counts, hΓ.names.type]
  cases Γ.names.type t with
  | none => rfl
  | some τ => cases τ <;> rfl

theorem recolor_discard (m : Mem) (e : C.exp) : discard Γ' m e = discard Γ m e := by
  simp only [discard, recolor_value hr hΓ, CtxAtoms.counts hr hΓ]

theorem recolor_valueAt (t : Ctypes.type) (m : Mem) (e : C.exp) :
    valueAt Γ' (recolor σ t) m e = valueAt Γ t m e := by
  simp only [valueAt, hΓ.type, recolor_eval hr hΓ]
  cases Γ.type e <;> simp [recolor_converted hr hΓ.names.comps]

theorem recolor_test (m : Mem) (e : C.exp) : test Γ' m e = test Γ m e := by
  simp only [test, hΓ.type, recolor_eval hr hΓ]
  cases Γ.type e <;> simp [recolor_rvalue hr hΓ.names.comps, recolor_bool]

/-! ## Statements -/

theorem recolor_perform : ∀ (es : List C.exp) (m : Mem), perform Γ' es m = perform Γ es m
  | [], _ => rfl
  | e :: es, m => by simp only [perform, recolor_value hr hΓ, recolor_perform es]

theorem recolor_action (s : C.stmt) (m : Mem) : action Γ' m s = action Γ m s := by
  obtain ⟨s, _⟩ := s
  cases s <;> first | rfl | exact recolor_perform hr hΓ _ _

end

section
variable {N N' : Names} (hN : NamesRel σ a b N N')
include hN

mutual
theorem NamesRel.steps (fill : Bool) : ∀ (i : C.init) (path : C.exp), steps N' fill path i = steps N fill path i
  | .Init_single e, _ => rfl
  | .Init_array is, path => by
      simp only [Objects.steps, hN.unroll]
      cases N.unroll path.etyp with
      | TArray t n x => cases n <;> simp only [NamesRel.elements fill is]
      | _ => rfl
  | .Init_struct _ fs, path => by simp only [Objects.steps, NamesRel.fields fill fs]
  | .Init_union _ f i, path => by simp only [Objects.steps, NamesRel.steps fill i]

theorem NamesRel.elements (fill : Bool) : ∀ (is : List C.init) (path : C.exp) (t : C.typ) (n k : Nat),
    elements N' fill path t n k is = elements N fill path t n k is
  | [], path, t, n, k => by simp only [Objects.elements, hN.zero]
  | i :: is, path, t, n, k => by
      simp only [Objects.elements, NamesRel.steps fill i, NamesRel.elements fill is]

theorem NamesRel.fields (fill : Bool) : ∀ (fs : List (C.field × C.init)) (path : C.exp),
    fields N' fill path fs = fields N fill path fs
  | [], _ => rfl
  | (f, i) :: fs, path => by simp only [Objects.fields, NamesRel.steps fill i, NamesRel.fields fill fs]
end

end

section
variable {Γ Γ' : Ctx} (hr : Recoloring σ a b) (hΓ : CtxAtoms σ a b Γ Γ')
include hr hΓ

theorem recolor_declare (m : Mem) (d : C.decl) : declare Γ' m d = declare Γ m d := by
  obtain ⟨s, id, t, i⟩ := d
  cases i <;> simp only [declare, hΓ.slots, hΓ.names.steps, recolor_perform hr hΓ, CtxAtoms.counts hr hΓ]

omit hr hΓ in
theorem recolor_selector (v : Val) (t : Ctypes.type) : selector v (recolor σ t) = selector v t := by
  simp only [selector, recolor_switch, recolor_switch_arg]

section
variable (R : Ctypes.type) (n : Nat)

mutual
theorem recolor_run : ∀ (s : C.stmt) (m : Mem), run Γ' (recolor σ R) n m s = run Γ R n m s
  | .mk .Sskip _, _ | .mk .Sbreak _, _ | .mk .Scontinue _, _ | .mk (.Sgoto _) _, _
  | .mk (.Sasm ..) _, _ => rfl
  | .mk (.Sdo e) _, _ => by simp only [run, recolor_discard hr hΓ]
  | .mk (.Sdecl d) _, _ => by simp only [run, recolor_declare hr hΓ]
  | .mk (.Sreturn (some e)) _, _ => by simp only [run, recolor_valueAt hr hΓ]
  | .mk (.Sreturn none) _, _ => by simp only [run, recolor_void hr]
  | .mk (.Slabeled _ s) _, _ => by simp only [run, recolor_run s]
  | .mk (.Sseq s t) _, _ => by simp only [run, recolor_run s, recolor_run t]
  | .mk (.Sif e s t) _, _ => by simp only [run, recolor_test hr hΓ, recolor_run s, recolor_run t]
  | .mk (.Swhile e s) _, _ | .mk (.Sdowhile s e) _, _ => by
      simp only [run, recolor_test hr hΓ, recolor_run s]
  | .mk (.Sfor i e j s) _, _ => by
      simp only [run, recolor_test hr hΓ, recolor_run s, recolor_action hr hΓ]
  | .mk (.Sswitch e s) _, _ => by
      simp only [run, recolor_value hr hΓ, recolor_resume s, hΓ.type]
      cases Γ.type e <;> simp [recolor_selector]
  | .mk (.Sblock ss) _, _ => by simp only [run, recolor_runList ss, hΓ.slots]

theorem recolor_runList : ∀ (ss : List C.stmt) (m : Mem),
    runList Γ' (recolor σ R) n m ss = runList Γ R n m ss
  | [], _ => rfl
  | s :: ss, _ => by simp only [runList, recolor_run s, recolor_runList ss]

theorem recolor_resume : ∀ (s : C.stmt) (t : Scalars.Target) (m : Mem),
    resume Γ' (recolor σ R) n t m s = resume Γ R n t m s
  | .mk .Sskip _, _, _ | .mk .Sbreak _, _, _ | .mk .Scontinue _, _, _ | .mk (.Sgoto _) _, _, _
  | .mk (.Sasm ..) _, _, _ | .mk (.Sdo _) _, _, _ | .mk (.Sdecl _) _, _, _ | .mk (.Sreturn _) _, _, _ => rfl
  | .mk (.Slabeled _ s) _, _, _ => by simp only [resume, recolor_run s, recolor_resume s]
  | .mk (.Sseq s u) _, _, _ => by
      simp only [resume, recolor_run u, recolor_resume s, recolor_resume u]
  | .mk (.Sif _ s u) _, _, _ => by simp only [resume, recolor_resume s, recolor_resume u]
  | .mk (.Swhile e s) _, _, _ | .mk (.Sdowhile s e) _, _, _ => by
      simp only [resume, recolor_test hr hΓ, recolor_run s, recolor_resume s]
  | .mk (.Sfor i e j s) _, _, _ => by
      simp only [resume, recolor_test hr hΓ, recolor_run s, recolor_resume s, recolor_action hr hΓ]
  | .mk (.Sswitch _ s) _, _, _ => by simp only [resume, recolor_resume s]
  | .mk (.Sblock ss) _, _, _ => by simp only [resume, recolor_resumeList ss, hΓ.slots]

theorem recolor_resumeList : ∀ (ss : List C.stmt) (t : Scalars.Target) (m : Mem),
    resumeList Γ' (recolor σ R) n t m ss = resumeList Γ R n t m ss
  | [], _, _ => rfl
  | s :: ss, _, _ => by
      simp only [resumeList, recolor_resume s, recolor_runList ss, recolor_resumeList ss]
end

end

omit hΓ in
theorem recolor_finish (R : Ctypes.type) (g : String → Mem → Option (Out Flow)) :
    ∀ (n : Nat) (r : Out Flow), finish (recolor σ R) g n r = finish R g n r
  | n, (.returned v, _, _) => by cases n <;> rfl
  | n, (.normal, _, _) => by cases n <;> simp only [finish, recolor_void hr]
  | n, (.broken, _, _) | n, (.continued, _, _) => by cases n <;> rfl
  | 0, (.jumped l, _, _) => rfl
  | n + 1, (.jumped l, _, _) => by simp only [finish, recolor_finish R g n]

end

/-! ## Functions and units -/

section
variable {N N' : Names} (hr : Recoloring σ a b) (hN : NamesRel σ a b N N')
include hN

theorem NamesRel.size (t : Ctypes.type) : N'.size (recolor σ t) = N.size t := recolor_size hN.comps t

theorem NamesRel.sizes (live : Bool) (ps : List (C.ident × C.typ)) : sizes N' live ps = sizes N live ps := by
  have : (fun p : C.ident × C.typ => (do return (p.1.stamp, N'.size (← N'.type p.2), live) :
      Option (Nat × Int × Bool))) = fun p => do return (p.1.stamp, N.size (← N.type p.2), live) := by
    funext p
    rw [hN.type]
    cases N.type p.2 <;> simp [hN.size]
  simp only [Objects.sizes, this]

include hr

theorem NamesRel.bindParams : ∀ (ps : List (C.ident × C.typ)) (E : List (Nat × Block × Int))
    (vs : List Val) (m : Mem), bindParams N' ps E vs m = bindParams N ps E vs m
  | [], _, [], _ | [], _, _ :: _, _ | _ :: _, [], _, _ | _ :: _, _ :: _, [], _ => rfl
  | (_, t) :: ps, (_, c, _) :: E, v :: vs, m => by
      simp only [Objects.bindParams, hN.type, NamesRel.bindParams ps]
      cases N.type t <;> simp [recolor_assign hr hN.comps]

theorem NamesRel.paramReads : ∀ (ps : List (C.ident × C.typ)) (vs : List Val),
    paramReads N' ps vs = paramReads N ps vs
  | [], _ | _ :: _, [] => rfl
  | (_, t) :: ps, v :: vs => by
      simp only [Objects.paramReads, hN.type, NamesRel.paramReads ps]
      cases N.type t <;> simp [copied, recolor_size hN.comps, recolor_mode]

omit hr hN in
theorem bind_next {α β : Type} {x : Option α} {f g : α → Option β} (h : ∀ a, f a = g a) :
    x.bind f = x.bind g := congrArg _ (funext h)

/-- The part of an activation after the types. -/
def activate (N : Names) (Λ : Layout) (φ : Oracle) (n : Nat) (f : C.fundef) (vs : List Val) (m : Mem)
    (R : Ctypes.type) : Option (Out Val) := do
  let ds ← Objects.sizes N true (frame f)
  let is ← Objects.sizes N false (nested f.fd_body)
  let (E, m₁) := allocate (ds ++ is) m
  let m₂ ← Objects.bindParams N f.fd_params E vs m₁
  let Γ : Ctx := ⟨N, Λ, φ, E⟩
  let (v, m₃, X) ← finish R (fun l m => resume Γ R n (.label l) m f.fd_body) n
    (← run Γ R n m₂ f.fd_body)
  let m₄ ← Mem.free_list (exit ((E.drop ds.length).map (·.2.1)) m₃)
    ((E.take ds.length).map fun s => (s.2.1, 0, s.2.2))
  return (v, m₄, settle (before m.nextblock (Objects.paramReads N f.fd_params vs ++ X)))

omit hr hN in
theorem runFun_eq (N : Names) (Λ : Layout) (φ : Oracle) (n : Nat) (f : C.fundef) (vs : List Val)
    (m : Mem) : runFun N Λ φ n f vs m = (guard (header f) : Option Unit).bind fun _ =>
      (N.type f.fd_ret).bind (activate N Λ φ n f vs m) := rfl

theorem NamesRel.activate (Λ : Layout) {φ ψ : Oracle} (hφ : OracleEq σ φ ψ) (n : Nat) (f : C.fundef)
    (vs : List Val) (m : Mem) (R : Ctypes.type) :
    Objects.activate N' Λ ψ n f vs m (recolor σ R) = Objects.activate N Λ φ n f vs m R := by
  have hΓ : ∀ E, CtxAtoms σ a b ⟨N, Λ, φ, E⟩ ⟨N', Λ, ψ, E⟩ := fun E => ⟨hN, rfl, hφ, rfl⟩
  unfold Objects.activate
  rw [hN.sizes, hN.sizes]
  refine bind_next fun ds => bind_next fun is => ?_
  generalize allocate (ds ++ is) m = r
  obtain ⟨E, m₁⟩ := r
  dsimp only
  rw [hN.bindParams hr]
  refine bind_next fun m₂ => ?_
  rw [recolor_run hr (hΓ _)]
  refine bind_next fun r => ?_
  simp only [recolor_resume hr (hΓ _)]
  rw [recolor_finish hr, hN.paramReads hr]

theorem NamesRel.runFun (Λ : Layout) {φ ψ : Oracle} (hφ : OracleEq σ φ ψ) (n : Nat) (f : C.fundef)
    (vs : List Val) (m : Mem) : runFun N' Λ ψ n f vs m = runFun N Λ φ n f vs m := by
  have key : (N'.type f.fd_ret).bind (Objects.activate N' Λ ψ n f vs m) =
      (N.type f.fd_ret).bind (Objects.activate N Λ φ n f vs m) := by
    rw [hN.type]
    cases N.type f.fd_ret with
    | none => rw [Option.map_none, Option.bind_none, Option.bind_none]
    | some R =>
      rw [Option.map_some, Option.bind_some, Option.bind_some]
      exact hN.activate hr Λ hφ n f vs m R
  rw [runFun_eq, runFun_eq, key]

theorem NamesRel.call (Λ : Layout) (code : Block → Option C.fundef) :
    ∀ n, OracleEq σ (call N Λ code n) (call N' Λ code n)
  | 0 => fun _ _ _ _ => rfl
  | n + 1 => fun c t vs m => by
      refine bind_next fun f => ?_
      have : (funType N' f == some (recolor σ t)) = (funType N f == some t) := by
        rw [funType, hN.type, ← funType]
        cases funType N f with
        | none => rfl
        | some u => exact recolor_beq hr u t
      rw [this, hN.runFun hr Λ (NamesRel.call Λ code n)]

theorem NamesRel.setUp (Λ : Layout) : ∀ (os : List Object) (m : Mem), setUp N' Λ os m = setUp N Λ os m
  | [], _ => rfl
  | .function _ :: os, m | .external .. :: os, m => by simp only [Objects.setUp, NamesRel.setUp Λ os]
  | .variable _ _ none :: os, m => by simp only [Objects.setUp, NamesRel.setUp Λ os]
  | .variable id t (some i) :: os, m => by
      have hΓ : CtxAtoms σ a b ⟨N, Λ, fun _ _ _ _ => none, []⟩ ⟨N', Λ, fun _ _ _ _ => none, []⟩ :=
        ⟨hN, rfl, fun _ _ _ _ => rfl, rfl⟩
      simp only [Objects.setUp, hN.steps, recolor_perform hr hΓ, NamesRel.setUp Λ os]

theorem NamesRel.place (os : List Object) : place N' os = place N os := by
  have : Object.extent N' = Object.extent N := by
    funext o
    cases o with
    | function | external => rfl
    | «variable» id t i =>
      simp only [Object.extent, hN.type, hN.const]
      cases N.type t <;> simp [hN.size]
  simp only [Objects.place, this, hN.setUp hr]

/-- Main gives the same result for two choices of atoms. -/
theorem NamesRel.runProgram (n : Nat) (p : C.program) : runProgram n p N' = runProgram n p N := by
  have := hN.names hr p
  simp only [Objects.runProgram, image]
  revert this
  generalize Objects.names p N = x
  generalize Objects.names p N' = y
  rintro (_ | h)
  · rfl
  · simp only [Option.bind_eq_bind, Option.bind_some, h.place hr, Option.bind_assoc]
    congr 1; funext os
    congr 1; funext r
    simp only [Option.pure_def, Option.bind_some, runMain, h.runFun hr _ (h.call hr _ _ _)]

end

/-! ## The result does not depend on the atoms -/

/-- Names before the first declaration, with different atoms for different
    tags and for different fields. -/
structure Distinct (N : Names) : Prop where
  tag : ∀ {i j}, N.tag i = N.tag j → i = j
  atom : ∀ {f g}, N.atom f = N.atom g → f = g
  env : N.env = PTree.empty _
  types : N.types = []
  zeros : N.zeros = []
  volatiles : N.volatiles = []
  enums : N.enums = [] := by rfl

theorem Distinct.rel {N N' : Names} (h : Distinct N) (h' : Distinct N') (ht : ∀ n, N'.tag n = σ (N.tag n)) :
    NamesRel σ N.atom N'.atom N N' where
  comps := ⟨fun i => by rw [h.env, h'.env, PTree.gempty, PTree.gempty]; exact .none, rfl, rfl⟩
  tag := ht
  types n := by rw [h.types, h'.types]; rfl
  zeros n := by rw [h.zeros, h'.zeros]
  volatiles := by rw [h.volatiles, h'.volatiles]
  enums := by rw [h.enums, h'.enums]

theorem Distinct.numbered {N : Names} (h : Distinct N) : Distinct { atom := N.atom } := by
  refine ⟨fun {i j} e => ?_, h.atom, rfl, rfl, rfl, rfl, rfl⟩
  have := congrArg Pos.toNat e
  rw [Pos.toNat_ofNat2 _ (by omega), Pos.toNat_ofNat2 _ (by omega)] at this
  omega

/-- The names with the tags numbered by their stamps. -/
theorem runProgram_numbered {N : Names} (h : Distinct N) (n : Nat) (p : C.program) :
    runProgram n p N = runProgram n p { atom := N.atom } := by
  have hσ : ∀ i j : Pos, N.tag (i.toNat - 1) = N.tag (j.toNat - 1) → i = j := by
    intro i j e
    have := h.tag e
    have hi := Pos.toNat_pos i
    have hj := Pos.toNat_pos j
    rw [← Pos.ofNat2_toNat i, ← Pos.ofNat2_toNat j]
    congr 1
    omega
  refine NamesRel.runProgram (σ := fun i => N.tag (i.toNat - 1)) (a := N.atom) (b := N.atom)
    ⟨fun {i j} => hσ i j, h.atom, h.atom⟩ (h.numbered.rel h fun i => ?_) n p
  show N.tag i = N.tag ((Pos.ofNat2 (i + 1)).toNat - 1)
  rw [Pos.toNat_ofNat2 _ (by omega), Nat.add_sub_cancel]

/-- **Two choices of distinct atoms give the same result.** -/
theorem runProgram_atoms {N N' : Names} (h : Distinct N) (h' : Distinct N') (n : Nat) (p : C.program) :
    runProgram n p N = runProgram n p N' := by
  rw [runProgram_numbered h, runProgram_numbered h']
  have := h.numbered.rel (σ := id) h'.numbered fun _ => rfl
  exact (this.runProgram ⟨fun e => e, h.atom, h'.atom⟩ n p).symm

theorem Returns.atoms {N N' : Names} (h : Distinct N) (h' : Distinct N') {p : C.program} {r : Int32} :
    Returns p r N ↔ Returns p r N' := by
  simp only [Returns, runProgram_atoms h h']

/-- The default names are distinct: the atom of a field is its name read as a number. -/
theorem Distinct.default : Distinct {} := by
  have hl : ∀ l : List Char, 0 < l.foldl (fun n c => n * 0x110000 + c.toNat) 1 := by
    intro l
    suffices ∀ k, 0 < k → 0 < l.foldl (fun n c => n * 0x110000 + c.toNat) k from this 1 (by decide)
    induction l with
    | nil => exact fun _ h => h
    | cons c l ih => exact fun k h => ih _ (by simp only []; omega)
  have hc : ∀ c : Char, c.toNat < 0x110000 := by
    intro c
    have := c.valid
    simp only [UInt32.isValidChar, Nat.isValidChar] at this
    show c.val.toNat < _
    omega
  have inj : ∀ l k : List Char, l.foldl (fun n c => n * 0x110000 + c.toNat) 1 =
      k.foldl (fun n c => n * 0x110000 + c.toNat) 1 → l.reverse = k.reverse := by
    have : ∀ l k : List Char, l.reverse.foldl (fun n c => n * 0x110000 + c.toNat) 1 =
        k.reverse.foldl (fun n c => n * 0x110000 + c.toNat) 1 → l = k := by
      intro l
      induction l with
      | nil =>
        intro k h
        cases k with
        | nil => rfl
        | cons c k =>
          simp only [List.reverse_cons, List.foldl_append, List.reverse_nil, List.foldl_nil,
            List.foldl_cons] at h
          have := hl k.reverse
          omega
      | cons c l ih =>
        intro k h
        cases k with
        | nil =>
          simp only [List.reverse_cons, List.foldl_append, List.reverse_nil, List.foldl_nil,
            List.foldl_cons] at h
          have := hl l.reverse
          omega
        | cons d k =>
          simp only [List.reverse_cons, List.foldl_append, List.foldl_nil, List.foldl_cons] at h
          have h₁ := hc c
          have h₂ := hc d
          have hq : c.toNat = d.toNat := by omega
          have hr : l.reverse.foldl (fun n c => n * 0x110000 + c.toNat) 1 =
            k.reverse.foldl (fun n c => n * 0x110000 + c.toNat) 1 := by omega
          rw [ih k hr, Char.toNat_inj.mp hq]
    intro l k h
    exact this _ _ (by simpa only [List.reverse_reverse] using h)
  refine ⟨fun {i j} e => ?_, fun {f g} e => ?_, rfl, rfl, rfl, rfl, rfl⟩
  · have := congrArg Pos.toNat e
    rw [Pos.toNat_ofNat2 _ (by omega), Pos.toNat_ofNat2 _ (by omega)] at this
    omega
  · have := congrArg Pos.toNat e
    rw [Pos.toNat_ofNat2 _ (hl _), Pos.toNat_ofNat2 _ (hl _)] at this
    exact String.toList_inj.mp (List.reverse_inj.mp (inj _ _ this))

end LCC.Cparser.CSemantics.Objects
