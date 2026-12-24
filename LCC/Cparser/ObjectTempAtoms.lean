/-
  Units with structure results and compound literals give the same value and
  events for every choice of the atoms of tags and fields.
-/
import LCC.Cparser.ObjectLinkAtoms
import LCC.Cparser.ObjectHide

set_option linter.unusedSectionVars false

namespace LCC.Cparser.CSemantics.Objects.Temp

variable {σ : Ident → Ident} {a b : String → Ident}

/-! ## Calls -/

theorem recolor_result (t : Ctypes.type) : result (recolor σ t) = (result t).map (recolor σ) := by
  simp only [result, recolor_fun]
  cases Cop.classify_fun t with
  | fun_default => rfl
  | fun_case_f ts r cc =>
    cases ts with
    | nil => rfl
    | cons s ts => cases s with
      | Tpointer s x => cases s <;> simp only [recolorList, recolor] <;> first | rfl | (split <;> rfl)
      | _ => rfl

section
variable {K K' : Composites} (hr : Recoloring σ a b) (hK : CompositesRel σ a b K K')
include hr hK

theorem recolor_fill {φ ψ : Oracle} (hφ : OracleEq σ φ ψ) (t s : Ctypes.type)
    (f : Option (Out Item)) {x y : Mem → List Ctypes.type → Option (Out (List Val))}
    (ha : ∀ m ts, y m (recolorList σ ts) = x m ts) :
    fill K' ψ (recolor σ t) (recolor σ s) f y = fill K φ t s f x := by
  have hψ : ∀ b ts r cc vs m, ψ b (.Tfunction (recolorList σ ts) (recolor σ r) cc) vs m =
      φ b (.Tfunction ts r cc) vs m := fun b ts r cc => hφ b (.Tfunction ts r cc)
  simp only [fill, recolor_load hr hK, recolor_fun, recolor_size hK]
  cases Cop.classify_fun t with
  | fun_default => rfl
  | fun_case_f ts r cc =>
    cases ts with
    | nil => rfl
    | cons p ts =>
      have hψ := fun b => hψ b (p :: ts) r cc
      simp only [recolorList] at hψ ⊢
      simp only [ha, hψ]

theorem recolor_content (s : Ctypes.type) (r : Option (Out Block)) :
    content K' (recolor σ s) r = content K s r := by
  simp only [content, recolor_size hK]

end

/-! ## Expressions -/

theorem only_atoms {Γ Γ' : Ctx} (hΓ : CtxAtoms σ a b Γ Γ') (c : Block) (n : Int) :
    CtxAtoms σ a b (Ctx.only Γ c n) (Ctx.only Γ' c n) := ⟨hΓ.names, hΓ.layout, hΓ.call, rfl⟩

theorem recolor_further {Γ Γ' : Ctx} (hΓ : CtxAtoms σ a b Γ Γ') (t : Ctypes.type) (args : List C.exp) :
    Γ'.further (recolor σ t) args = (Γ.further t args).map (recolorList σ) := by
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

section
variable {Γ Γ' : Ctx} (hr : Recoloring σ a b) (hΓ : CtxAtoms σ a b Γ Γ')
include hr hΓ

mutual
theorem recolor_eval : ∀ (e : C.exp) (m : Mem), eval Γ' m e = eval Γ m e
  | .mk (.EConst c) t, m => by simp only [eval, Objects.recolor_eval hr hΓ]
  | .mk (.ESizeof u) t, m => by simp only [eval, Objects.recolor_eval hr hΓ]
  | .mk (.EAlignof u) t, m => by simp only [eval, Objects.recolor_eval hr hΓ]
  | .mk (.EVar id) t, m => by simp only [eval, Objects.recolor_eval hr hΓ]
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
  | .mk (.ECall f args) u, m => by
      simp only [eval, hΓ.type, hΓ.names.type, recolor_eval f]
      cases Γ.type f with
      | none => rfl
      | some t =>
        simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, recolor_result]
        cases result t with
        | none =>
          simp only [Option.map_none, recolor_further hΓ]
          cases Γ.further t args with
          | none => rfl
          | some us =>
            exact recolor_evalCall hr hΓ.names.comps hΓ.call t _ fun m ts => by
              rw [← recolorList_append]; exact recolor_evalArgs args m (ts ++ us)
        | some s =>
          have : ((Γ.names.type u).map (recolor σ) == some (recolor σ s)) = (Γ.names.type u == some s) := by
            cases Γ.names.type u with
            | none => rfl
            | some v => exact recolor_beq hr v s
          simp only [Option.map_some, this, recolor_content hr hΓ.names.comps,
            recolor_fill hr hΓ.names.comps hΓ.call t s _ fun m ts => recolor_evalArgs args m ts]
  | .mk (.ECompound t i) _, m => by
      simp only [eval, hΓ.names.type]
      cases Γ.names.type t with
      | none => rfl
      | some u =>
        simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, recolor_size hΓ.names.comps]
        simp only [recolor_initial i (only_atoms hΓ _ _)]

theorem recolor_evalArgs : ∀ (as : List C.exp) (m : Mem) (ts : List Ctypes.type),
    evalArgs Γ' m as (recolorList σ ts) = evalArgs Γ m as ts
  | [], m, [] => rfl
  | [], m, _ :: _ => rfl
  | _ :: _, m, [] => rfl
  | x :: as, m, t :: ts => by
      simp only [recolorList, evalArgs, hΓ.type, recolor_eval x, recolor_evalArgs as]
      cases Γ.type x <;> simp [recolor_converted hr hΓ.names.comps]

theorem recolor_initial : ∀ (i : C.init) {Γ₀ Γ₀' : Ctx}, CtxAtoms σ a b Γ₀ Γ₀' →
    ∀ (m : Mem) (path : C.exp), initial Γ' Γ₀' m path i = initial Γ Γ₀ m path i
  | .Init_single e, Γ₀, Γ₀', h₀, m, path => by
      simp only [initial, h₀.type, hΓ.type, recolor_eval e, Objects.recolor_eval hr h₀]
      cases Γ₀.type path with
      | none => rfl
      | some s =>
        cases Γ.type e with
        | none => rfl
        | some t =>
          simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]
          have := recolor_evalBinary hr hΓ.names.comps .Oassign s t (some s) (Objects.eval Γ₀ m path)
            fun m => eval Γ m e
          rw [Option.map_some] at this
          rw [this]
  | .Init_array is, Γ₀, Γ₀', h₀, m, path => by
      simp only [initial, hΓ.names.unroll]
      cases Γ.names.unroll path.etyp with
      | TArray t n x => cases n <;> simp only [recolor_elements is h₀]
      | _ => rfl
  | .Init_struct _ fs, Γ₀, Γ₀', h₀, m, path => by simp only [initial, recolor_fields fs h₀]
  | .Init_union _ f i, Γ₀, Γ₀', h₀, m, path => by simp only [initial, recolor_initial i h₀]

theorem recolor_elements : ∀ (is : List C.init) {Γ₀ Γ₀' : Ctx}, CtxAtoms σ a b Γ₀ Γ₀' →
    ∀ (m : Mem) (path : C.exp) (t : C.typ) (n k : Nat),
      elements Γ' Γ₀' m path t n k is = elements Γ Γ₀ m path t n k is
  | [], Γ₀, Γ₀', h₀, m, path, t, n, k => by
      simp only [elements, hΓ.names.zero, Objects.recolor_perform hr h₀]
  | i :: is, Γ₀, Γ₀', h₀, m, path, t, n, k => by
      simp only [elements, recolor_initial i h₀, recolor_elements is h₀]

theorem recolor_fields : ∀ (fs : List (C.field × C.init)) {Γ₀ Γ₀' : Ctx}, CtxAtoms σ a b Γ₀ Γ₀' →
    ∀ (m : Mem) (path : C.exp), fields Γ' Γ₀' m path fs = fields Γ Γ₀ m path fs
  | [], Γ₀, Γ₀', h₀, m, path => rfl
  | (f, i) :: fs, Γ₀, Γ₀', h₀, m, path => by
      simp only [fields, recolor_initial i h₀, recolor_fields fs h₀]
end

theorem recolor_value (m : Mem) (e : C.exp) : value Γ' m e = value Γ m e := by
  simp only [value, hΓ.type, recolor_eval hr hΓ]
  cases Γ.type e <;> simp [recolor_load hr hΓ.names.comps]

theorem recolor_discard (m : Mem) (e : C.exp) : discard Γ' m e = discard Γ m e := by
  simp only [discard, recolor_value hr hΓ, Objects.CtxAtoms.counts hr hΓ]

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

theorem recolor_declare (m : Mem) (d : C.decl) : declare Γ' m d = declare Γ m d := by
  obtain ⟨s, id, t, i⟩ := d
  cases i <;> simp only [declare, hΓ.slots, hΓ.names.steps, recolor_perform hr hΓ, Objects.CtxAtoms.counts hr hΓ]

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

end

/-! ## Functions and units -/

section
variable {N N' : Names} (hr : Recoloring σ a b) (hN : NamesRel σ a b N N')
include hr hN

/-- The part of an activation after the types. -/
def activate (N : Names) (Λ : Layout) (φ : Oracle) (n : Nat) (f : C.fundef) (vs : List Val) (m : Mem)
    (R : Ctypes.type) : Option (Out Val) := do
  let ds ← sizes N true (frame f)
  let is ← sizes N false (nested f.fd_body)
  let (E, m₁) := allocate (ds ++ is) m
  let m₂ ← bindParams N f.fd_params E vs m₁
  let Γ : Ctx := ⟨N, Λ, φ, E⟩
  let (v, m₃, X) ← finish R (fun l m => enclose (resume Γ R n (.label l) m f.fd_body)) n
    (← enclose (run Γ R n m₂ f.fd_body))
  let m₄ ← Mem.free_list (exit ((E.drop ds.length).map (·.2.1)) m₃)
    ((E.take ds.length).map fun s => (s.2.1, 0, s.2.2))
  return (v, m₄, settle (before m.nextblock (paramReads N f.fd_params vs ++ X)))

omit hr hN in
theorem runFun_eq (N : Names) (Λ : Layout) (φ : Oracle) (n : Nat) (f : C.fundef) (vs : List Val)
    (m : Mem) : runFun N Λ φ n f vs m = (guard (header f) : Option Unit).bind fun _ =>
      (N.type f.fd_ret).bind (activate N Λ φ n f vs m) := rfl

theorem activate_atoms (Λ : Layout) {φ ψ : Oracle} (hφ : OracleEq σ φ ψ) (n : Nat) (f : C.fundef)
    (vs : List Val) (m : Mem) (R : Ctypes.type) :
    activate N' Λ ψ n f vs m (recolor σ R) = activate N Λ φ n f vs m R := by
  have hΓ : ∀ E, CtxAtoms σ a b ⟨N, Λ, φ, E⟩ ⟨N', Λ, ψ, E⟩ := fun E => ⟨hN, rfl, hφ, rfl⟩
  unfold activate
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

theorem runFun_atoms (Λ : Layout) {φ ψ : Oracle} (hφ : OracleEq σ φ ψ) (n : Nat) (f : C.fundef)
    (vs : List Val) (m : Mem) : runFun N' Λ ψ n f vs m = runFun N Λ φ n f vs m := by
  have key : (N'.type f.fd_ret).bind (activate N' Λ ψ n f vs m) =
      (N.type f.fd_ret).bind (activate N Λ φ n f vs m) := by
    rw [hN.type]
    cases N.type f.fd_ret with
    | none => rw [Option.map_none, Option.bind_none, Option.bind_none]
    | some R =>
      rw [Option.map_some, Option.bind_some, Option.bind_some]
      exact activate_atoms hr hN Λ hφ n f vs m R
  rw [runFun_eq, runFun_eq, key]

theorem callWith_atoms (X : Model) (Λ : Layout) (code : Block → Option Callee) :
    ∀ n, OracleEq σ (callWith X N Λ code n) (callWith X N' Λ code n)
  | 0 => fun _ _ _ _ => rfl
  | n + 1 => fun c t vs m => by
      refine bind_next fun f => ?_
      cases f with
      | defined f =>
          have : (funType N' f == some (recolor σ t)) = (funType N f == some t) := by
            rw [funType, hN.type, ← funType]
            cases funType N f with
            | none => rfl
            | some u => exact recolor_beq hr u t
          simp only [this, runFun_atoms hr hN Λ (callWith_atoms X Λ code n)]
      | external x u =>
          have : (N'.type u == some (recolor σ t)) = (N.type u == some t) := by
            rw [hN.type]
            cases N.type u with
            | none => rfl
            | some u => exact recolor_beq hr u t
          simp only [this]
          cases t <;> try rfl
          simp only [recolor, recolor_signature]

theorem runHidden_atoms (X : Model) (n : Nat) (p : C.program) :
    runHidden X n p N' = runHidden X n p N := by
  have := hN.names hr p
  simp only [runHidden, link]
  revert this
  generalize Objects.names p N = x
  generalize Objects.names p N' = y
  rintro (_ | h)
  · rfl
  · simp only [Option.bind_eq_bind, Option.bind_some, h.place hr, Option.bind_assoc]
    congr 1; funext os
    congr 1; funext r
    simp only [Option.pure_def, Option.bind_some, runLinkedMain,
      runFun_atoms hr h _ (callWith_atoms hr h _ _ _ _)]

omit hr in
/-- Which functions have a structure result does not depend on the atoms. -/
theorem hide_atoms (p : C.program) : hide N' p = hide N p := by
  simp only [hide, hN.unroll]

theorem runLinked_rel (X : Model) (n : Nat) (p : C.program) :
    runLinked X n p N' = runLinked X n p N := by
  have := hN.names hr p
  simp only [runLinked, runHidden_atoms hr hN]
  revert this
  generalize Objects.names p N = x
  generalize Objects.names p N' = y
  rintro (_ | h)
  · rfl
  · simp only [Option.bind_eq_bind, Option.bind_some, hide_atoms h]

end

variable {N N' : Names}

/-- **Two choices of distinct atoms give the same value and events.** -/
theorem runLinked_atoms (h : Distinct N) (h' : Distinct N') (X : Model) (n : Nat) (p : C.program) :
    runLinked X n p N = runLinked X n p N' :=
  h.invariant (F := fun N => runLinked X n p N) (fun hN hr => runLinked_rel hr hN X n p) h'

theorem Behaves.atoms (h : Distinct N) (h' : Distinct N') {X : Model} {p : C.program} {t : Trace}
    {r : Int32} : Behaves X p t r N ↔ Behaves X p t r N' := by
  simp only [Behaves, runLinked_atoms h h']

end LCC.Cparser.CSemantics.Objects.Temp
