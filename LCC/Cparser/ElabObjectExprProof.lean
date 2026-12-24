/-
  Typed expressions have the same value, memory and accesses on both
  sides. The two semantics use the same blocks, so the results are equal
  and need no relation between memories.
-/
import LCC.Cparser.ElabObjectCheck
import LCC.Cparser.ObjectMode

namespace LCC.Cparser.ElabProof.Objects

open Scalars (number)
open CSemantics.Objects (Names evalBinary evalUnary)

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

/-! ## Types -/

theorem TypedExpr.type : ∀ {e t}, TypedExpr W ρ e t → W.names.type t.etyp = typeOf W.env ρ e
  | _, _, .const _ _ h | _, _, .char _ _ h | _, _, .real _ _ h | _, _, .string _ h | _, _, .var _ _ h
  | _, _, .enumerator _ _ h | _, _, .sizeofExpr _ h | _, _, .sizeofType _ h | _, _, .alignof _ h
  | _, _, .unary _ _ _ h | _, _, .binary _ _ _ _ _ h | _, _, .index _ _ h | _, _, .member _ h
  | _, _, .arrow _ h | _, _, .cast _ _ h | _, _, .call _ _ h => h.symm
  | _, _, .function ht hf h => by
      obtain ⟨rfl, hd⟩ := isDeref_type hf
      rw [h.type, typeOf, ht]
      exact hd.symm
  | _, _, .cond hs ht hr hy _ _ _ => by
      rw [typeOf, hs, ht]
      exact hy.trans hr.symm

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

theorem eval_null (L : Linked W Γ Γ') (m : Mem) :
    CSemantics.Mode.eval Γ.temps Γ' m CSemantics.Objects.null = nullItem (layout Γ.env) m := by
  rw [← L.layout, ← L.names, CSemantics.Objects.null, CSemantics.Mode.eval_cast,
    CSemantics.Objects.number, CSemantics.Mode.eval_const]
  rfl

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
  | member ha =>
      rw [Objects.eval, CSemantics.Mode.eval_unop, CSemantics.Objects.Ctx.type, L.names,
        ha.type, L.env, ha.eval L, L.layout]
  | arrow ha =>
      rw [Objects.eval, CSemantics.Mode.eval_unop, CSemantics.Objects.Ctx.type, L.names,
        ha.type, L.env, ha.eval L, L.layout]
  | cond hs ht hr hy hc ha hb =>
      rw [Objects.eval, CSemantics.Mode.eval_conditional, CSemantics.Objects.Ctx.type,
        CSemantics.Objects.Ctx.type, CSemantics.Objects.Ctx.type, L.names, ha.type hs, hb.type ht,
        hc.type, hc.eval L, ← L.layout, ← L.env, hs, ht, hy]
      simp only [bind, Option.bind_some, hr, ha.eval L, hb.eval L]
  | cast hu ha =>
      rw [Objects.eval, CSemantics.Mode.eval_cast, CSemantics.Objects.Ctx.type, L.names, ha.type, hu,
        ha.eval L, L.env, L.layout]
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
termination_by (sizeOf e, 0)
decreasing_by all_goals (simp_wf <;> omega)

theorem TypedOperand.eval {n e t} (h : TypedOperand W ρ n e t) (L : Linked W Γ Γ') (m : Mem) :
    CSemantics.Mode.eval Γ.temps Γ' m t = orNull W.names.toComposites n m (eval Γ ρ m e) := by
  rcases h.split with ⟨rfl, rfl⟩ | ⟨rfl, he⟩
  · rw [eval_null L, L.layout]; rfl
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
    h.value L, L.env]

end LCC.Cparser.ElabProof.Objects
