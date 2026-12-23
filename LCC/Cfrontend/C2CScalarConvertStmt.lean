/-
  C2C converts every statement of the scalar fragment to the tree which
  `trS` gives. Switch bodies have to be normalized.
-/
import LCC.Cfrontend.C2CScalarConvert

namespace LCC.Cfrontend.C2CProof.Scalars
open Cparser Cparser.CSemantics Ctypes Csyntax Cop Direct C2C.Proof
open Cparser.CSemantics.Scalars

theorem swrap_ok {x : Res statement} {y : statement} (h : x = .ok y) :
    C2C.swrap x = Pure.pure y := by
  rw [h]; rfl

theorem is_int64_wide (env : Env.t) {t : C.typ} (h : ∃ k, t = .TInt k []) :
    C2C.is_int64 env t = wideType t := by
  obtain ⟨k, rfl⟩ := h
  cases k <;> rfl

variable {Γ : Sigs} {ls : List String} {ids : Vars}

theorem clause_ok {s : C.stmt} (h : clauseOk Γ ids s) :
    (∃ l, s = .mk .Sskip l) ∨ ∃ e l, s = .mk (.Sdo e) l ∧ expOk Γ ids e := by
  unfold clauseOk at h
  split at h
  · exact .inl ⟨_, rfl⟩
  · exact .inr ⟨_, _, rfl, h⟩
  · contradiction

theorem convert_do {a : C.exp} (ha : Expr a) (env : Env.t) (loc : C.location) :
    Conv (C2C.convertStmt env (.mk (.Sdo a) loc)) fun F => .Sdo (trE F a) :=
  .stmt loc (c := C2C.convertExpr env a >>= fun y => C2C.swrap (Ctyping.sdo y))
    (fun st d => by rw [C2C.convertStmt]; rfl)
    (by
      refine (ha.convert env).bind (h := fun y _ => statement.Sdo y) fun G => ?_
      rw [swrap_ok (y := .Sdo (trE G a)) (by unfold Ctyping.sdo; rw [ha.rval]; rfl)]
      exact .pure _)

theorem convert_skip (env : Env.t) (loc : C.location) :
    Conv (C2C.convertStmt env (.mk .Sskip loc)) fun _ => .Sskip :=
  .stmt loc (c := Pure.pure .Sskip) (fun st d => by rw [C2C.convertStmt]; rfl) (.pure _)

theorem convert_clause (hΓ : Ordinary Γ) {s : C.stmt} (h : clauseOk Γ ids s) (env : Env.t) :
    Conv (C2C.convertStmt env s) (trS · s) := by
  rcases clause_ok h with ⟨l, rfl⟩ | ⟨e, l, rfl, he⟩
  · simp only [trS]; exact convert_skip env l
  · simp only [trS]; exact convert_do ((Expr.ofCheck hΓ).1 e he) env l

theorem convert_case {s : C.stmt} {env : Env.t} (h : Conv (C2C.convertStmt env s) (trS · s))
    {l : C.slabel} (hl : isCase l) (wide : Bool) (k : labeled_statements) :
    Conv (C2C.convertSwitchCase env wide l s k) fun F => .LScons (caseKey wide l) (trS F s) k := by
  have : C2C.convertSwitchCase env wide l s k =
      (C2C.convertStmt env s >>= fun u => Pure.pure (.LScons (caseKey wide l) u k)) := by
    cases l with
    | Slabel _ => contradiction
    | Scase _ v => rw [C2C.convertSwitchCase]; cases wide <;> rfl
    | Sdefault => rw [C2C.convertSwitchCase]; rfl
  rw [this]
  exact h.map fun u => labeled_statements.LScons (caseKey wide l) u k

mutual
theorem convert_stmt (hΓ : Ordinary Γ) : ∀ s, stmtOk Γ ls ids s → normal s → ∀ env,
    Conv (C2C.convertStmt env s) (trS · s)
  | .mk .Sskip l, _, _, env => by simp only [trS]; exact convert_skip env l
  | .mk .Sbreak l, _, _, env => by
      simp only [trS]
      exact .stmt l (c := Pure.pure .Sbreak) (fun st d => by rw [C2C.convertStmt]; rfl) (.pure _)
  | .mk .Scontinue l, _, _, env => by
      simp only [trS]
      exact .stmt l (c := Pure.pure .Scontinue) (fun st d => by rw [C2C.convertStmt]; rfl) (.pure _)
  | .mk (.Sdo e) l, h, _, env => by
      simp only [trS]
      exact convert_do ((Expr.ofCheck hΓ).1 e (by simpa only [stmtOk] using h)) env l
  | .mk (.Sreturn (some e)) l, h, _, env => by
      simp only [trS]
      have he := (Expr.ofCheck hΓ).1 e (by simpa only [stmtOk] using h)
      exact .stmt l (c := C2C.convertExpr env e >>= fun y => Pure.pure (.Sreturn (some y)))
        (fun st d => by rw [C2C.convertStmt]; rfl)
        ((he.convert env).map fun y => statement.Sreturn (some y))
  | .mk (.Sgoto l) loc, _, _, env => by
      simp only [trS]
      exact .stmt loc (c := C2C.intern_string l >>= fun i => Pure.pure (.Sgoto i))
        (fun st d => by rw [C2C.convertStmt]; rfl) ((Conv.intern l).map fun i => statement.Sgoto i)
  | .mk (.Slabeled (.Slabel l) s) loc, h, hn, env => by
      simp only [stmtOk] at h
      simp only [normal, Bool.and_eq_true] at hn
      simp only [trS]
      exact .stmt loc (c := do
          let u ← C2C.convertStmt env s
          return .Slabel (← C2C.intern_string l) u)
        (fun st d => by rw [C2C.convertStmt]; rfl)
        ((convert_stmt hΓ s h hn.2 env).bind (h := fun u F => statement.Slabel (F l) u)
          fun G => (Conv.intern l).map fun i => statement.Slabel i (trS G s))
  | .mk (.Slabeled (.Scase _ _) s) loc, _, hn, _ | .mk (.Slabeled .Sdefault s) loc, _, hn, _ => by
      simp only [normal, isCase, Bool.and_eq_true] at hn
      cases hn.1
  | .mk (.Sseq s t) loc, h, hn, env => by
      simp only [stmtOk, Bool.and_eq_true] at h
      simp only [normal, Bool.and_eq_true] at hn
      simp only [trS]
      exact .stmt loc (c := do
          let u ← C2C.convertStmt env s
          let v ← C2C.convertStmt env t
          Pure.pure (.Ssequence u v))
        (fun st d => by rw [C2C.convertStmt]; rfl)
        ((convert_stmt hΓ s h.1 hn.1 env).bind (h := fun u F => statement.Ssequence u (trS F t))
          fun G => (convert_stmt hΓ t h.2 hn.2 env).map fun v => statement.Ssequence (trS G s) v)
  | .mk (.Sif e s t) loc, h, hn, env => by
      simp only [stmtOk, Bool.and_eq_true] at h
      simp only [normal, Bool.and_eq_true] at hn
      simp only [trS]
      have he := (Expr.ofCheck hΓ).1 e h.1.1
      refine .stmt loc (c := do
          let x ← C2C.convertExpr env e
          let v ← C2C.convertStmt env t
          let u ← C2C.convertStmt env s
          C2C.swrap (Ctyping.sifthenelse x u v))
        (fun st d => by rw [C2C.convertStmt]; rfl) ?_
      refine (he.convert env).bind (h := fun x F => statement.Sifthenelse x (trS F s) (trS F t)) fun G => ?_
      refine (convert_stmt hΓ t h.2 hn.2 env).bind
        (h := fun v F => statement.Sifthenelse (trE G e) (trS F s) v) fun G' => ?_
      refine (convert_stmt hΓ s h.1.2 hn.1 env).bind
        (h := fun u F => statement.Sifthenelse (trE G e) u (trS G' t)) fun K => ?_
      rw [swrap_ok (by unfold Ctyping.sifthenelse; rw [he.rval, he.ty, check_bool_int he.int]; rfl)]
      exact .pure _
  | .mk (.Swhile e s) loc, h, hn, env => by
      simp only [stmtOk, Bool.and_eq_true] at h
      simp only [normal] at hn
      simp only [trS]
      have he := (Expr.ofCheck hΓ).1 e h.1
      refine .stmt loc (c := do
          let x ← C2C.convertExpr env e
          let u ← C2C.convertStmt env s
          C2C.swrap (Ctyping.swhile x u))
        (fun st d => by rw [C2C.convertStmt]; rfl) ?_
      refine (he.convert env).bind (h := fun x F => statement.Swhile x (trS F s)) fun G => ?_
      refine (convert_stmt hΓ s h.2 hn env).bind (h := fun u F => statement.Swhile (trE G e) u) fun K => ?_
      rw [swrap_ok (by unfold Ctyping.swhile; rw [he.rval, he.ty, check_bool_int he.int]; rfl)]
      exact .pure _
  | .mk (.Sdowhile s e) loc, h, hn, env => by
      simp only [stmtOk, Bool.and_eq_true] at h
      simp only [normal] at hn
      simp only [trS]
      have he := (Expr.ofCheck hΓ).1 e h.1
      refine .stmt loc (c := do
          let x ← C2C.convertExpr env e
          let u ← C2C.convertStmt env s
          C2C.swrap (Ctyping.sdowhile x u))
        (fun st d => by rw [C2C.convertStmt]; rfl) ?_
      refine (he.convert env).bind (h := fun x F => statement.Sdowhile x (trS F s)) fun G => ?_
      refine (convert_stmt hΓ s h.2 hn env).bind (h := fun u F => statement.Sdowhile (trE G e) u) fun K => ?_
      rw [swrap_ok (by unfold Ctyping.sdowhile; rw [he.rval, he.ty, check_bool_int he.int]; rfl)]
      exact .pure _
  | .mk (.Sfor i e j s) loc, h, hn, env => by
      simp only [stmtOk, Bool.and_eq_true] at h
      simp only [normal] at hn
      simp only [trS]
      have he := (Expr.ofCheck hΓ).1 e h.1.1.2
      refine .stmt loc (c := do
          let x ← C2C.convertExpr env e
          let u ← C2C.convertStmt env s
          let v ← C2C.convertStmt env j
          let w ← C2C.convertStmt env i
          C2C.swrap (Ctyping.sfor w x v u))
        (fun st d => by rw [C2C.convertStmt]; rfl) ?_
      refine (he.convert env).bind (h := fun x F => statement.Sfor (trS F i) x (trS F j) (trS F s)) fun G => ?_
      refine (convert_stmt hΓ s h.2 hn env).bind
        (h := fun u F => statement.Sfor (trS F i) (trE G e) (trS F j) u) fun K => ?_
      refine (convert_clause hΓ h.1.2 env).bind
        (h := fun v F => statement.Sfor (trS F i) (trE G e) v (trS K s)) fun L => ?_
      refine (convert_clause hΓ h.1.1.1 env).bind
        (h := fun w F => statement.Sfor w (trE G e) (trS L j) (trS K s)) fun M => ?_
      rw [swrap_ok (by unfold Ctyping.sfor; rw [he.rval, he.ty, check_bool_int he.int]; rfl)]
      exact .pure _
  | .mk (.Sswitch e b) loc, h, hn, env => by
      simp only [stmtOk, Bool.and_eq_true] at h
      simp only [normal] at hn
      simp only [trS]
      have he := (Expr.ofCheck hΓ).1 e h.1
      refine .stmt loc (c := do
          let x ← C2C.convertExpr env e
          let u ← C2C.convertSwitch env (C2C.is_int64 env e.etyp) b
          C2C.swrap (Ctyping.sswitch x u))
        (fun st d => by rw [C2C.convertStmt]; rfl) ?_
      rw [is_int64_wide env he.kind]
      refine (he.convert env).bind (h := fun x F => statement.Sswitch x (trC F _ b)) fun G => ?_
      refine (convert_cases hΓ b h.2 hn env _).bind (h := fun u F => statement.Sswitch (trE G e) u) fun K => ?_
      rw [swrap_ok (y := .Sswitch (trE G e) (trC K (wideType e.etyp) b)) (by
        unfold Ctyping.sswitch
        rw [he.rval, he.ty]
        have hi := he.int
        revert hi
        generalize cty e.etyp = u
        intro hi
        cases hi <;> rfl)]
      exact .pure _
  | .mk (.Sreturn none) _, h, _, _ | .mk (.Sblock _) _, h, _, _ | .mk (.Sdecl _) _, h, _, _
  | .mk (.Sasm ..) _, h, _, _ => by
      simp only [normal, stmtOk] at *
      contradiction

theorem convert_cases (hΓ : Ordinary Γ) : ∀ b, stmtOk Γ ls ids b → normalCases b → ∀ env wide,
    Conv (C2C.convertSwitch env wide b) (trC · wide b)
  | .mk .Sskip l, _, _, env, wide => by
      rw [C2C.convertSwitch]
      simp only [trC]
      exact .pure _
  | .mk (.Slabeled l s) _, h, hn, env, wide => by
      simp only [stmtOk] at h
      simp only [normalCases, Bool.and_eq_true] at hn
      rw [C2C.convertSwitch]
      simp only [trC]
      exact convert_case (convert_stmt hΓ s h hn.2 env) hn.1 wide _
  | .mk (.Sseq (.mk (.Slabeled l s) _) rest) _, h, hn, env, wide => by
      simp only [stmtOk, Bool.and_eq_true] at h
      simp only [normalCases, Bool.and_eq_true] at hn
      rw [C2C.convertSwitch]
      simp only [trC]
      exact (convert_cases hΓ rest h.2 hn.2 env wide).bind
        (h := fun k F => labeled_statements.LScons (caseKey wide l) (trS F s) k) fun G =>
          convert_case (convert_stmt hΓ s h.1 hn.1.2 env) hn.1.1 wide _
end

end LCC.Cfrontend.C2CProof.Scalars
