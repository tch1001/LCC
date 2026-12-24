/-
  Typed expressions have the same value, memory and accesses on both
  sides. The two semantics use the same blocks, so the results are equal
  and need no relation between memories.
-/
import LCC.Cparser.ElabObjectCheck
import LCC.Cparser.ObjectMode
import LCC.Cparser.ObjectTempLiteral

namespace LCC.Cparser.ElabProof.Objects

open Scalars (number)
open CSemantics.Objects (Names Out Item Composites after apart effects evalBinary evalUnary load rvalue
  converted store member)
open CSemantics.Objects.Temp (origin only_find)
open CSemantics.Objects.Temp.Literal (Part setAll parts_initial)

variable {W : World} {ρ : Scope} {Γ : Ctx} {Γ' : CSemantics.Objects.Ctx}

/-- The two sides know the same objects, literals and functions. -/
structure Linked (W : World) (Γ : Ctx) (Γ' : CSemantics.Objects.Ctx) : Prop where
  env : W.env = Γ.env
  names : Γ'.names = W.names
  layout : W.names.toComposites = layout Γ.env
  literal : Γ'.layout.literal = Γ.literal
  call : Γ'.call = Γ.call
  find : ∀ {r k}, W.links.Refers r k → Γ'.find k = Γ.object r

theorem Linked.size (L : Linked W Γ Γ') (t : Ty) :
    W.names.size t = Ctypes.sizeof Γ.env t := by
  change Ctypes.sizeof W.names.toComposites.env t = _
  rw [L.layout]
  rfl

theorem Linked.names_env (L : Linked W Γ Γ') : Γ'.names.env = Γ.env := by
  rw [L.names]
  change W.names.toComposites.env = _
  rw [L.layout]
  rfl

/-! ## Parts of objects -/

section
variable {N : Names} {τ : Bool}

/-- The place of a member does not depend on the block. -/
theorem member_block {K : Composites} {f t b c o i} (h : member K f t b o = some i) :
    ∃ q, spotOf i = some q ∧ member K f t c o = some (q.item c) := by
  cases t <;> simp only [member] at h ⊢ <;> try contradiction
  all_goals
    simp only [bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨co, hc, h⟩ := h
    split at h <;> cases h <;> rename_i hd
    all_goals exact ⟨_, rfl, co, hc, by rw [hd]; rfl⟩

theorem locate_eval (hN : Γ'.names = N) {p k o b} (h : locate N p = some (k, o))
    (hb : Γ'.find k = some b) (m : Mem) :
    CSemantics.Mode.eval τ Γ' m p = some (o.item b, m, []) := by
  induction p using locate.induct generalizing k o with
  | case1 i ty =>
      cases h
      rw [CSemantics.Mode.eval_var, CSemantics.Objects.eval, hb]; rfl
  | case2 p n s u ty ih =>
      rw [locate] at h
      simp only [bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨k', o'⟩, hp, h⟩ := h
      split at h
      case h_2 => cases h
      rename_i eq
      cases eq
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨t, ht, h⟩ := h
      split at h <;> cases h
      rw [CSemantics.Mode.eval_binop, ih hp hb]
      simp only [CSemantics.Objects.Ctx.type, hN, ht, CSemantics.Mode.eval_const]
      rfl
  | case3 f p ty ih =>
      rw [locate] at h
      simp only [bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨k', o'⟩, hp, h⟩ := h
      split at h
      case h_2 => cases h
      rename_i eq
      cases eq
      simp only [Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨t, ht, i, hi, q, hs, rfl, rfl⟩ := h
      obtain ⟨q', eq, hq⟩ := member_block (c := b) hi
      cases hs.symm.trans eq
      rw [CSemantics.Mode.eval_unop, ih hp hb]
      simp only [CSemantics.Objects.Ctx.type, hN, ht]
      simp [CSemantics.Objects.evalUnary, CSemantics.Objects.Item.base, Spot.item, hq]
  | case4 => simp [locate] at h

/-- The value and the effect of an assignment to a known place. -/
theorem assign_item {K : Composites} {s t : Ty} {u i m} {r : Mem → Option (Out Item)} :
    evalBinary K .Oassign t s u (some (i, m, [])) r = do
      let (v, m, X) ← assigned K s (i.type t) (r m)
      let (w, m, Y) ← store K t i v m
      guard (apart (effects X) Y)
      return (.value w, m, X ++ Y) := by
  change (do
      let (v, m, Y) ← rvalue K s (r m)
      let w ← Cop.sem_cast v s (i.type t) m
      let (w, m, Z) ← store K t i w m
      guard (apart (effects Y) Z)
      return (Item.value w, m, Y ++ Z)) = _
  simp only [assigned, bind, pure, Option.bind_assoc, Option.bind_some]

/-- A step converts to the same type and stores in the same way as an
    assignment to the path that it aims at. -/
theorem Aims.goal {k s p} (h : Aims N k s p) (b : Block) : ∃ t, N.type p.etyp = some t ∧
    (s.spot.item b).type t = s.goal ∧
    ∀ K, store K t (s.spot.item b) = store K s.type (s.spot.item b) := by
  have ht := h.type
  obtain ⟨⟨o, _ | _⟩, u, e⟩ := s
  · exact ⟨u, by simpa using ht, rfl, fun _ => rfl⟩
  · simp only [reduceCtorEq, if_false, Option.isSome_iff_exists] at ht
    obtain ⟨t, ht⟩ := ht
    exact ⟨t, ht, rfl, fun _ => rfl⟩

theorem eval_null (hN : Γ'.names.toComposites = layout Γ.env) (m : Mem) :
    CSemantics.Mode.eval τ Γ' m CSemantics.Objects.null = nullItem (layout Γ.env) m := by
  rw [← hN, CSemantics.Objects.null, CSemantics.Mode.eval_cast,
    CSemantics.Objects.number, CSemantics.Mode.eval_const]
  rfl

/-- The right side `e` of an assignment to an object of type `t`. -/
def assignedAt (τ : Bool) (Γ : CSemantics.Objects.Ctx) (t : Ty) (m : Mem) (e : C.exp) : Option (Out Val) := do
  assigned Γ.names.toComposites (← Γ.type e) t (CSemantics.Mode.eval τ Γ m e)

theorem TypedConstant.valueAt {s e} (h : TypedConstant s e) (hN : Γ'.names = N)
    (hK : N.toComposites = layout Γ.env) (t : Ty) (m : Mem) :
    assignedAt τ Γ' t m e = s.constantAt (layout Γ.env) t m := by
  subst hN
  cases h with
  | number h =>
      rw [assignedAt, Source.constantAt, hK, ← h,
        CSemantics.Objects.number, CSemantics.Mode.eval_const]
      rfl
  | real =>
      rw [assignedAt, Source.constantAt, hK, CSemantics.Objects.zeroReal,
        CSemantics.Mode.eval_const, CSemantics.Objects.eval]
      cases CSemantics.Objects.real _ _ <;> rfl
  | null =>
      rw [assignedAt, Source.constantAt, hK, eval_null hK]
      rfl

theorem TypedConstant.source {s e} (h : TypedConstant s e) (t : Ty) (m : Mem) :
    s.valueAt Γ ρ t m = s.constantAt (layout Γ.env) t m := by
  cases h <;> rfl

/-- An assignment to a part of the object `b`. -/
theorem Aims.value {k b s p} (h : Aims N k s p) (hN : Γ'.names = N) (hb : Γ'.find k = some b)
    {ty} (hy : (N.type ty).isSome) (e : C.exp) (u : C.typ) (m : Mem) :
    CSemantics.Mode.value τ Γ' m (.mk (.EBinop .Oassign p e u) ty) = do
      let (v, m, X) ← assignedAt τ Γ' s.goal m e
      let (w, m, Y) ← store N.toComposites s.type (s.spot.item b) v m
      guard (apart (effects X) Y)
      return (w, m, X ++ Y) := by
  subst hN
  obtain ⟨v, hy⟩ := Option.isSome_iff_exists.mp hy
  have hy : Γ'.names.type (C.exp.mk (.EBinop .Oassign p e u) ty).etyp = some v := hy
  obtain ⟨t, ht, hg, hs⟩ := h.goal b
  rw [CSemantics.Mode.value, CSemantics.Mode.eval_binop, locate_eval rfl h.place hb]
  simp only [CSemantics.Objects.Ctx.type, ht, hy, bind, Option.bind_some,
    assignedAt]
  cases Γ'.names.type e.etyp with
  | none => rfl
  | some =>
      simp only [Option.bind_some, assign_item, hg, hs, bind, pure, load, Option.bind_assoc,
        CSemantics.Objects.fetch, List.append_nil]
end

/-! ## Types -/

theorem TypedExpr.type {e t} (h : TypedExpr W ρ e t) : W.names.type t.etyp = typeOf W.env ρ e :=
  match e, t, h with
  | _, _, .const _ _ h | _, _, .char _ _ h | _, _, .real _ _ h | _, _, .string _ h | _, _, .var _ _ h
  | _, _, .enumerator _ _ h | _, _, .sizeofExpr _ h | _, _, .sizeofType _ h | _, _, .alignof _ h
  | _, _, .unary _ _ _ h | _, _, .binary _ _ _ _ _ h | _, _, .index _ _ h | _, _, .offsetof _ _ h
  | _, _, .cast _ _ h | _, _, .call _ _ h => h.symm
  | _, _, .member ht ho h | _, _, .arrow ht ho h => by
      rw [typeOf, ht]
      simp only [bind, Option.bind_some, ho]
      cases h with
      | nil h => rw [h.type, ht]; rfl
      | cons _ hy => exact hy.symm
  | _, _, .literal ht _ hy _ _ _ => hy.trans ht.symm
  | _, _, .generic hs h =>
      have := selection_size hs
      h.type.trans (typeOf_generic hs).symm
  | _, _, .function ht hf h => by
      obtain ⟨rfl, hd⟩ := isDeref_type hf
      rw [h.type, typeOf, ht]
      exact hd.symm
  | _, _, .cond hs ht hr hy _ _ _ => by
      rw [typeOf, hs, ht]
      exact hy.trans hr.symm
termination_by sizeOf e
decreasing_by all_goals (simp_wf <;> omega)

theorem TypedAccess.type {a t ops e} (h : TypedAccess W ρ a t ops e) (ht : typeOf W.env ρ a = some t) :
    W.names.type e.etyp = accessedType W.env t ops := by
  cases h with
  | nil h => exact h.type.trans ht
  | cons _ hy => exact hy.symm

theorem TypedArgs.promoted {as ts} (h : TypedArgs W ρ as ts) (L : Linked W Γ Γ') (n : Nat) :
    ((ts.drop n).mapM fun e => (Γ'.type e).map Ctypes.default_argument_conversion) =
      (as.drop n).mapM fun a => (typeOf Γ.env ρ a).map Ctypes.default_argument_conversion := by
  induction as generalizing ts n with
  | nil => cases h; simp only [List.drop_nil]; rfl
  | cons a as ih =>
      obtain _ | ⟨h, hs⟩ := h
      cases n with
      | zero =>
          have ih := ih hs 0
          simp only [List.drop_zero] at ih ⊢
          rw [List.mapM_cons, List.mapM_cons, ih, CSemantics.Objects.Ctx.type, L.names, h.type, L.env]
      | succ n => exact ih hs n

/-- The further arguments of a call have the same types on both sides. -/
theorem TypedArgs.further {as ts} (h : TypedArgs W ρ as ts) (L : Linked W Γ Γ') (t : Ty) :
    Γ'.further t ts = Objects.further Γ.env ρ t as := by
  rw [CSemantics.Objects.Ctx.further, Objects.further]
  cases Cop.classify_fun t with
  | fun_default => rfl
  | fun_case_f ps => simp only [h.promoted L]

theorem null_type (N : Names) : N.type CSemantics.Objects.null.etyp = some pointerToVoid := rfl

theorem TypedOperand.type {n e t s} (h : TypedOperand W ρ n e t)
    (hs : typeOf W.env ρ e = some s) : W.names.type t.etyp = some (orNullType n s) := by
  cases h with
  | null => rfl
  | expr h => rw [h.type, hs]; rfl

/-! ## Operators -/

/-- Only a compound assignment uses the type in which it computes. -/
theorem evalBinary_type {K : CSemantics.Objects.Composites} {op s t u v l r}
    (h : isUpdate op = true → u = v) :
    evalBinary K (binaryTo op) s t u l r = evalBinary K (binaryTo op) s t v l r := by
  cases op <;> first | rfl | rw [h rfl]

theorem TypedOperand.split {n e t} (h : TypedOperand W ρ n e t) :
    n = true ∧ t = CSemantics.Objects.null ∨ n = false ∧ TypedExpr W ρ e t := by
  cases h with
  | null => exact .inl ⟨rfl, rfl⟩
  | expr h => exact .inr ⟨rfl, h⟩

/-! ## Calls -/

theorem mode_result (t : Ty) : CSemantics.Mode.result Γ.temps t = Γ.result t := rfl

theorem resultType_some {t s : Ty} (h : Γ.result t = some s) : resultType t = some s := by
  unfold Ctx.result at h
  split at h
  · rw [resultType, h]
  · cases h

/-! ## Values -/

mutual
theorem TypedExpr.eval {e t} (h : TypedExpr W ρ e t) (L : Linked W Γ Γ') (m : Mem) :
    CSemantics.Mode.eval Γ.temps Γ' m t = eval Γ ρ m e := by
  cases h with
  | const hl hn => rw [CSemantics.Mode.eval_const, CSemantics.Objects.eval, Objects.eval, hl, hn]; rfl
  | char hc hn => rw [CSemantics.Mode.eval_const, CSemantics.Objects.eval, Objects.eval, hc, hn]; rfl
  | real hf hr => rw [CSemantics.Mode.eval_const, CSemantics.Objects.eval, Objects.eval, hf, hr]; rfl
  | string hs =>
      rw [CSemantics.Mode.eval_const, CSemantics.Objects.eval, Objects.eval, hs, L.literal] <;> intros <;> contradiction
  | var hx hr => rw [CSemantics.Mode.eval_var, CSemantics.Objects.eval, Objects.eval, hx, L.find hr]
  | enumerator hx hn => rw [CSemantics.Mode.eval_const, CSemantics.Objects.eval, Objects.eval, hx, hn]
  | sizeofExpr hu =>
      rw [CSemantics.Mode.eval_sizeof, CSemantics.Objects.eval, Objects.eval, ← L.env, hu]
      simp only [L.names, L.size, L.env]
  | sizeofType hu =>
      rw [CSemantics.Mode.eval_sizeof, CSemantics.Objects.eval, Objects.eval, ← L.env, hu]
      simp only [L.names, L.size, L.env]
  | alignof hu =>
      rw [CSemantics.Mode.eval_alignof, CSemantics.Objects.eval, Objects.eval, ← L.env, hu, L.env, L.names_env, L.names]
  | function ht hf h =>
      rw [Objects.eval, ← L.env, ht]
      simp only [bind, Option.bind_some]
      rw [if_pos hf, h.eval L]
  | unary ht hf h =>
      rw [Objects.eval, CSemantics.Mode.eval_unop, CSemantics.Objects.Ctx.type, L.names,
        h.type, L.env, h.eval L, ← L.layout, ← L.env, ht]
      simp only [bind, Option.bind_some]
      rw [if_neg (by simp [hf])]
  | binary hs ht ha hb hu =>
      rw [Objects.eval, CSemantics.Mode.eval_binop, CSemantics.Objects.Ctx.type,
        CSemantics.Objects.Ctx.type, L.names, ha.type hs, hb.type ht, ha.eval L, ← L.layout,
        ← L.env, hs, ht]
      simp only [bind, Option.bind_some, hb.eval L]
      rw [evalBinary_type (fun h => (hu h).symm)]
  | index ha hb =>
      rw [Objects.eval, CSemantics.Mode.eval_binop, CSemantics.Objects.Ctx.type,
        CSemantics.Objects.Ctx.type, L.names, ha.type, hb.type, ha.eval L, ← L.layout, ← L.env]
      simp only [hb.eval L]
      rfl
  | offsetof hl hn => rw [CSemantics.Mode.eval_const, CSemantics.Objects.eval, Objects.eval, hl, hn]; rfl
  | member ht ho h | arrow ht ho h =>
      rw [Objects.eval, h.eval L ht m, ← L.env, ht]
      simp only [bind, Option.bind_some, ho]
  | cond hs ht hr hy hc ha hb =>
      rw [Objects.eval, CSemantics.Mode.eval_conditional, CSemantics.Objects.Ctx.type,
        CSemantics.Objects.Ctx.type, CSemantics.Objects.Ctx.type, L.names, ha.type hs, hb.type ht,
        hc.type, hc.eval L, ← L.layout, ← L.env, hs, ht, hy]
      simp only [bind, Option.bind_some, hr, ha.eval L, hb.eval L]
  | cast hu ha =>
      rw [Objects.eval, CSemantics.Mode.eval_cast, CSemantics.Objects.Ctx.type, L.names, ha.type, hu,
        ha.eval L, L.env, L.layout]
  | literal ht hu hy hs hp h =>
      rw [eval_literal, CSemantics.Mode.eval_compound, L.names, hu, ← L.env, ht]
      cases hτ : Γ.temps with
      | false => rfl
      | true =>
          simp only [bind, Option.bind_some, L.size, L.env]
          rw [parts_initial (Γ := Γ') (Γ₀ := CSemantics.Objects.Temp.Ctx.only Γ' _ _) rfl _ _
              (by rw [L.names]; exact hp),
            h.setAll (Γ₀ := CSemantics.Objects.Temp.Ctx.only Γ' _ _) L hτ L.names (only_find ..)
              (plan_within hs), ← L.env, hs]
          rfl
  | call hf hs hy =>
      rw [Objects.eval, CSemantics.Mode.eval_call, CSemantics.Objects.Ctx.type, L.names, hf.type,
        hf.eval L, L.env, L.layout, L.call]
      simp only [hs.further L, hs.eval L]
      rw [typeOf, L.env] at hy
      cases ht : typeOf Γ.env ρ _ with
      | none => rfl
      | some t =>
          rw [ht] at hy
          simp only [bind, Option.bind_some, mode_result] at hy ⊢
          cases hr : Γ.result t with
          | none => rfl
          | some s => simp [← hy, resultType_some hr, guard]
  | generic hs h =>
      have := selection_size hs
      rw [h.eval L, eval_generic (L.env ▸ hs)]
termination_by (sizeOf e, 0)
decreasing_by all_goals (simp_wf <;> omega)

theorem TypedAccess.eval {a t ops e} (h : TypedAccess W ρ a t ops e) (L : Linked W Γ Γ')
    (ht : typeOf W.env ρ a = some t) (m : Mem) :
    CSemantics.Mode.eval Γ.temps Γ' m e = evalAccesses (layout Γ.env) t (eval Γ ρ m a) ops := by
  match ops, h with
  | [], .nil h => exact h.eval L m
  | _ :: _, .cons h hy =>
      rw [CSemantics.Mode.eval_unop, CSemantics.Objects.Ctx.type, L.names, h.type ht, h.eval L ht m,
        L.env, L.layout]
      rfl
termination_by (sizeOf a, ops.length + 1)
decreasing_by all_goals (simp_wf <;> omega)

theorem TypedOperand.eval {n e t} (h : TypedOperand W ρ n e t) (L : Linked W Γ Γ') (m : Mem) :
    CSemantics.Mode.eval Γ.temps Γ' m t = orNull W.names.toComposites n m (eval Γ ρ m e) := by
  rcases h.split with ⟨rfl, rfl⟩ | ⟨rfl, he⟩
  · rw [eval_null (L.names ▸ L.layout), L.layout]; rfl
  · exact he.eval L m
termination_by (sizeOf e, 1)
decreasing_by all_goals (simp_wf <;> omega)

theorem TypedArgs.eval {es ts} (h : TypedArgs W ρ es ts) (L : Linked W Γ Γ') (m : Mem)
    (us : List Ty) : CSemantics.Mode.evalArgs Γ.temps Γ' m ts us = evalArgs Γ ρ m es us := by
  cases h with
  | nil =>
      cases us <;> rw [CSemantics.Mode.evalArgs_nil, evalArgs] <;> first | rfl | (intros; contradiction)
  | cons h hs =>
      cases us with
      | nil => rw [CSemantics.Mode.evalArgs_none, evalArgs] <;> intros <;> contradiction
      | cons u us =>
          rw [CSemantics.Mode.evalArgs_cons, evalArgs, CSemantics.Objects.Ctx.type, L.names, h.type,
            h.eval L, L.env, L.layout]
          simp only [hs.eval L]
termination_by (sizeOf es, 0)
decreasing_by all_goals (simp_wf <;> omega)

/-- The parts of a new object `b`, which only `Γ₀` knows. -/
theorem TypedParts.setAll {ss ps b} {Γ₀ : CSemantics.Objects.Ctx} (h : TypedParts W ρ ss ps)
    (L : Linked W Γ Γ') (hτ : Γ.temps = true) (hN : Γ₀.names = W.names)
    (hb : Γ₀.find origin.stamp = some b) {i : init_expression}
    (within : ∀ s ∈ ss, s.Within (sizeOf i)) (m : Mem) :
    setAll Γ' Γ₀ ps m = assignAll Γ ρ b ss m := by
  have eval₀ : ∀ {s p}, Aims W.names origin.stamp s p → ∀ m,
      CSemantics.Objects.eval Γ₀ m p = some (s.spot.item b, m, []) :=
    fun h => locate_eval (τ := false) hN h.place hb
  match ss, ps, h, within with
  | _, _, .nil, _ => rfl
  | _ :: ss, _ :: ps, .expr ha he hs, within =>
      have ih := hs.setAll L hτ hN hb (i := i) (fun s hs => within s (List.mem_cons_of_mem _ hs))
      have := within _ List.mem_cons_self _ rfl
      have he' := he.eval L
      rw [hτ] at he'
      change ∀ m, CSemantics.Objects.Temp.eval Γ' m _ = _ at he'
      obtain ⟨u, hu, hg, hst⟩ := ha.goal b
      rw [setAll, assignAll, Part.set,
        Source.valueAt, CSemantics.Objects.Ctx.type, CSemantics.Objects.Ctx.type,
        hN, L.names, hu, he.type, L.env, eval₀ ha, L.layout]
      simp only [bind, pure, Option.bind_assoc, Option.bind_some, assign_item, hg, hst, he', ih]
  | s :: ss, .give p e :: ps, .constant ha hc hs, within =>
      have ih := hs.setAll L hτ hN hb (i := i) (fun s hs => within s (List.mem_cons_of_mem _ hs))
      obtain ⟨u, hu, hg, hst⟩ := ha.goal b
      have hv := hc.valueAt (τ := true) L.names L.layout s.goal
      simp only [assignedAt, CSemantics.Objects.Ctx.type, L.names, L.layout] at hv
      change ∀ m, (W.names.type e.etyp).bind (fun t => assigned _ t s.goal (CSemantics.Objects.Temp.eval Γ' m e)) = _ at hv
      rw [CSemantics.Objects.Temp.Literal.setAll, assignAll, Part.set, CSemantics.Objects.Ctx.type, CSemantics.Objects.Ctx.type,
        hN, L.names, hu, eval₀ ha, L.layout, hc.source, ← hv]
      simp only [bind, pure, Option.bind_assoc, Option.bind_some, assign_item, hg, hst, ih]
  | s :: ss, .zero (.mk (.EBinop .Oassign p e u) ty) :: ps, .zero ha hy hc hs, within =>
      have ih := hs.setAll L hτ hN hb (i := i) (fun s hs => within s (List.mem_cons_of_mem _ hs))
      have hv := ha.value (τ := false) hN hb hy e u
      rw [CSemantics.Mode.value_false] at hv
      rw [CSemantics.Objects.Temp.Literal.setAll, assignAll, Part.set, hv, hc.valueAt hN L.layout, hc.source, L.layout]
      simp only [bind, pure, Option.bind_assoc, Option.bind_some, ih]
termination_by (sizeOf i, ss.length)
decreasing_by
  all_goals first
    | (simp_wf; omega)
    | simp_wf
end

/-! ## Values, conversions and tests -/

theorem TypedExpr.value {e t} (h : TypedExpr W ρ e t) (L : Linked W Γ Γ') (m : Mem) :
    CSemantics.Mode.value Γ.temps Γ' m t = value Γ ρ m e := by
  rw [CSemantics.Mode.value, Objects.value, CSemantics.Objects.Ctx.type, L.names, h.type,
    h.eval L, L.env, L.layout]

theorem TypedExpr.valueAt {e t} (h : TypedExpr W ρ e t) (L : Linked W Γ Γ') (u : Ty) (m : Mem) :
    CSemantics.Mode.valueAt Γ.temps Γ' u m t = valueAt Γ ρ u m e := by
  rw [CSemantics.Mode.valueAt, Objects.valueAt, CSemantics.Objects.Ctx.type, L.names, h.type,
    h.eval L, L.env, L.layout]

theorem TypedExpr.test {e t} (h : TypedExpr W ρ e t) (L : Linked W Γ Γ') (m : Mem) :
    CSemantics.Mode.test Γ.temps Γ' m t = test Γ ρ m (some e) := by
  rw [CSemantics.Mode.test, Objects.test, CSemantics.Objects.Ctx.type, L.names, h.type,
    h.eval L, L.env, L.layout]

end LCC.Cparser.ElabProof.Objects
