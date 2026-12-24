/-
  Typed functions behave alike at every budget: the result, the memory and
  the accesses that the caller sees are equal.
-/
import LCC.Cparser.ElabObjectStmtProof
import LCC.Cparser.ObjectFlat

namespace LCC.Cparser.ElabProof.Objects

open CSemantics.Objects (Out Flow Log Names Layout Oracle after andThen allocate assign)
open CSemantics.Scalars (Target)

variable {W : World} {ρ : Scope} {Γ : Ctx} {Γ' : CSemantics.Objects.Ctx}

/-! ## Allocation -/

theorem allocate_keys (ds : List (Nat × Int × Bool)) (m : Mem) :
    (allocate ds m).1.map Prod.fst = ds.map Prod.fst := by
  induction ds generalizing m with
  | nil => rfl
  | cons d ds ih => obtain ⟨i, n, l⟩ := d; simp [allocate, ih]

/-- The keys of the objects make no difference to their blocks. -/
theorem allocate_same {ds ds' : List (Nat × Int × Bool)} (h : ds.map Prod.snd = ds'.map Prod.snd)
    (m : Mem) : (allocate ds m).1.map Prod.snd = (allocate ds' m).1.map Prod.snd ∧
      (allocate ds m).2 = (allocate ds' m).2 := by
  induction ds generalizing ds' m with
  | nil => cases ds' <;> first | exact ⟨rfl, rfl⟩ | cases h
  | cons d ds ih =>
      cases ds' with
      | nil => cases h
      | cons e ds' =>
          obtain ⟨i, n, l⟩ := d
          obtain ⟨j, n', l'⟩ := e
          simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
          obtain ⟨⟨rfl, rfl⟩, h⟩ := h
          have := ih h (Mem.alloc m 0 (if l then n else 0)).1
          simp only [allocate, List.map_cons, this]
          trivial

/-! ## Corresponding keys -/

theorem mem_of_lookup {α β} [DecidableEq α] {xs : List (α × β)} {a b}
    (h : xs.lookup a = some b) : (a, b) ∈ xs := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
      obtain ⟨c, d⟩ := x
      rw [List.lookup_cons] at h
      by_cases eq : a = c
      · subst eq; simp at h; simp [h]
      · rw [beq_false_of_ne eq] at h
        exact List.mem_cons_of_mem _ (ih h)

/-- Paired keys lead to the same entry of a third list. -/
theorem lookup_paired {α β γ} [DecidableEq α] [DecidableEq β] {as : List α} {bs : List β}
    {cs : List γ} (h₁ : as.length = bs.length) (h₂ : cs.length = bs.length) (distinct : bs.Nodup)
    {a b} (h : (as.zip bs).lookup a = some b) :
    ∃ c, (as.zip cs).lookup a = some c ∧ (bs.zip cs).lookup b = some c := by
  induction as generalizing bs cs with
  | nil => cases h
  | cons a' as ih =>
      obtain _ | ⟨b', bs⟩ := bs
      · cases h
      obtain _ | ⟨c', cs⟩ := cs
      · cases h₂
      rw [List.nodup_cons] at distinct
      simp only [List.zip_cons_cons, List.lookup_cons] at h ⊢
      by_cases eq : a = a'
      · subst eq
        simp at h
        subst h
        simp
      · rw [beq_false_of_ne eq] at h ⊢
        have : b ≠ b' := fun e => distinct.1 (e ▸ (List.of_mem_zip (mem_of_lookup h)).2)
        rw [beq_false_of_ne this]
        exact ih (by simpa using h₁) (by simpa using h₂) distinct.2 h

theorem lookup_absent {α β} [DecidableEq α] {xs : List (α × β)} {a}
    (h : a ∉ xs.map Prod.fst) : xs.lookup a = none := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons, List.mem_cons, not_or] at h
      rw [List.lookup_cons, beq_false_of_ne h.1]
      exact ih h.2

theorem zip_entries {α β} (xs : List (α × β)) :
    (xs.map Prod.fst).zip (xs.map Prod.snd) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-! ## Activations -/

/-- The two sides place the objects of the unit alike. `W` is the world of
    the unit. -/
structure Placed (W : World) (symbol : Symbol → Option Block)
    (literal : C.constant → Option Block) (Λ : Layout) : Prop where
  layout : W.names.toComposites = Objects.layout W.env
  literal : Λ.literal = literal
  symbol : ∀ {s k}, W.links.symbols.lookup s = some k ∨
    W.links.symbols.lookup s = none ∧ k ∉ W.links.symbols.map Prod.snd → Λ.symbol k = symbol s

/-- The objects of an activation, by position and by stamp. -/
theorem Placed.active {symbol literal Λ} (h : Placed W symbol literal Λ) {φ : Oracle}
    {E E' : List (Nat × Block × Int)} {τ : Bool} (same : E.map Prod.snd = E'.map Prod.snd)
    (distinct : (E'.map Prod.fst).Nodup) :
    Active (W.enter (E.map Prod.fst) (E'.map Prod.fst)) ⟨W.env, symbol, literal, φ, E, τ⟩
      ⟨W.names, Λ, φ, E'⟩ := by
  have len : E.length = E'.length := by simpa using congrArg List.length same
  have slot : ∀ {i k}, ((E.map Prod.fst).zip (E'.map Prod.fst)).lookup i = some k →
      ∃ p, E.lookup i = some p ∧ E'.lookup k = some p := by
    intro i k hk
    have := lookup_paired (cs := E.map Prod.snd) (by simp [len]) (by simp [len]) distinct hk
    rw [zip_entries, same, zip_entries] at this
    exact this
  refine ⟨⟨rfl, rfl, h.layout, h.literal, rfl, ?_⟩, slot⟩
  intro r k hr
  cases r with
  | slot i =>
      obtain ⟨⟨b, n⟩, hp, hq⟩ := slot hr
      simp only [CSemantics.Objects.Ctx.find, Ctx.object, hp, hq]
      rfl
  | symbol s =>
      obtain ⟨out, hs⟩ := hr
      have : k ∉ E'.map Prod.fst := by
        intro inside
        apply out
        simp only [World.enter]
        rw [List.map_snd_zip (by simp [len])]
        exact inside
      simp only [CSemantics.Objects.Ctx.find, Ctx.object, lookup_absent this]
      exact h.symbol hs

/-- The parameters get the same values. -/
theorem bindParams_eq {N : Names} {ce} (layout : N.toComposites = layout ce)
    {ps : List (C.ident × C.typ)} {ts : List Ty} (types : ps.mapM (fun p => N.type p.2) = some ts)
    {E E' : List (Nat × Block × Int)} (same : E.map Prod.snd = E'.map Prod.snd) (vs : List Val)
    (m : Mem) : CSemantics.Objects.bindParams N ps E' vs m = bindParams ce ts E vs m := by
  induction ps generalizing ts E E' vs m with
  | nil =>
      cases types
      cases vs <;> cases E <;> cases E' <;> first | rfl | cases same
  | cons p ps ih =>
      rw [List.mapM_cons] at types
      simp only [bind, Option.bind_eq_some_iff] at types
      obtain ⟨t, ht, ts, hts, eq⟩ := types
      cases eq
      cases E <;> cases E' <;> cases vs <;> try first | rfl | cases same
      rename_i x E y E' v vs
      simp only [List.map_cons, List.cons.injEq] at same
      obtain ⟨i, b, n⟩ := x
      obtain ⟨j, c, l⟩ := y
      cases same.1
      rw [CSemantics.Objects.bindParams, bindParams, ht, layout]
      simp only [bind, Option.bind_some, ih hts same.2]

theorem paramReads_eq {N : Names} {ce} (layout : N.toComposites = layout ce)
    {ps : List (C.ident × C.typ)} {ts : List Ty} (types : ps.mapM (fun p => N.type p.2) = some ts)
    (vs : List Val) : CSemantics.Objects.paramReads N ps vs = paramReads ce ts vs := by
  induction ps generalizing ts vs with
  | nil => cases types; cases vs <;> rfl
  | cons p ps ih =>
      rw [List.mapM_cons] at types
      simp only [bind, Option.bind_eq_some_iff] at types
      obtain ⟨t, ht, ts, hts, eq⟩ := types
      cases eq
      cases vs with
      | nil => rfl
      | cons v vs => rw [CSemantics.Objects.paramReads, paramReads, ht, layout, ih hts]

/-! ## The end of an activation -/

theorem finish_other {d : Function} (h : d.name ≠ "main") {enter enter' : String → Mem → Option (Out Flow)}
    (same : ∀ l m, enter' l m = enter l m) (n : Nat) (o : Out Flow) :
    CSemantics.Objects.finish d.ret enter' n o = finish enter d.atEnd n o := by
  obtain rfl : enter' = enter := funext fun l => funext fun m => same l m
  induction n generalizing o with
  | zero =>
      obtain ⟨_ | _ | _ | _ | _, m, X⟩ := o <;>
        simp only [CSemantics.Objects.finish, finish, Function.atEnd, if_neg h, beq_iff_eq]
      split <;> rfl
  | succ n ih =>
      obtain ⟨_ | _ | _ | _ | _, m, X⟩ := o <;>
        simp only [CSemantics.Objects.finish, finish, Function.atEnd, if_neg h, beq_iff_eq, ih]
      split <;> rfl

/-- What `return 0` does after a normal end. -/
def zeroEnd (o : Out Flow) : Option (Out Flow) :=
  andThen o fun m => some (.returned (.Vint I32.zero), m, [])

theorem finish_main {d : Function} (h : d.name = "main") {R} {enter enter' : String → Mem → Option (Out Flow)}
    (same : ∀ l m, enter' l m = enter l m >>= zeroEnd) (n : Nat) (o : Out Flow) :
    (zeroEnd o >>= CSemantics.Objects.finish R enter' n) = finish enter d.atEnd n o := by
  induction n generalizing o with
  | zero =>
      obtain ⟨_ | _ | _ | _ | _, m, X⟩ := o <;>
        simp [zeroEnd, andThen, after, CSemantics.Objects.finish, finish, Function.atEnd, h]
  | succ n ih =>
      obtain ⟨_ | _ | _ | _ | l, m, X⟩ := o
      case jumped =>
          change CSemantics.Objects.finish R enter' (n+1) (.jumped l, m, X) = _
          rw [CSemantics.Objects.finish, finish, same]
          rcases enter l m with _ | o
          · rfl
          · change _ = after X (finish enter d.atEnd n o)
            rw [← ih o]
            change (zeroEnd o >>= _) = _
            cases zeroEnd o <;> rfl
      all_goals simp [zeroEnd, andThen, after, CSemantics.Objects.finish, finish, Function.atEnd, h]

theorem enclose_none : Γ.enclose none = none := by unfold Ctx.enclose; split <;> rfl

/-- The objects of a body have ended when `return 0` runs. -/
theorem enclose_zeroEnd (r : Option (Out Flow)) :
    Γ.enclose (r >>= zeroEnd) = Γ.enclose r >>= zeroEnd := by
  unfold Ctx.enclose
  split
  · rcases r with _ | ⟨_ | _ | _ | v | _, m, X⟩ <;> try rfl
    · simp [zeroEnd, andThen, after, leave]
    · cases v <;> try rfl
      simp only [bind, Option.bind_some, zeroEnd, andThen, leave]
      split <;> rfl
  · rfl

/-- A body with the end that Elab adds to it. -/
theorem TypedBody.finish {d : Function} {t b} (h : TypedBody d t b) {Γ' : CSemantics.Objects.Ctx}
    (n k : Nat) {enter : String → Mem → Option (Out Flow)} (m : Mem)
    (same : ∀ l m, CSemantics.Mode.resume Γ.temps Γ' d.ret n (.label l) m t = enter l m) :
    (Γ.enclose (CSemantics.Mode.run Γ.temps Γ' d.ret n m b) >>= CSemantics.Objects.finish d.ret
      (fun l m => Γ.enclose (CSemantics.Mode.resume Γ.temps Γ' d.ret n (.label l) m b)) k) =
    Γ.enclose (CSemantics.Mode.run Γ.temps Γ' d.ret n m t) >>=
      Objects.finish (fun l m => Γ.enclose (enter l m)) d.atEnd k := by
  cases h with
  | other h =>
      congr 1
      exact funext fun o => finish_other h (fun l m => congrArg Γ.enclose (same l m)) k o
  | main h hr =>
      have zero : ∀ m l, CSemantics.Mode.run Γ.temps Γ' d.ret n m
          (.mk (.Sreturn (some (CSemantics.Objects.number 0))) l) =
            some (.returned (.Vint I32.zero), m, []) := by
        intro m l
        rw [hr, CSemantics.Mode.run_return, CSemantics.Mode.valueAt, CSemantics.Objects.number,
          CSemantics.Mode.eval_const]
        rfl
      rw [CSemantics.Mode.run_seq]
      simp only [zero]
      change Γ.enclose (_ >>= zeroEnd) >>= _ = _
      rw [enclose_zeroEnd]
      rcases Γ.enclose (CSemantics.Mode.run Γ.temps Γ' d.ret n m t) with _ | o
      · rfl
      · refine finish_main h (fun l m => ?_) k o
        rw [CSemantics.Mode.resume_seq, ← same, ← enclose_zeroEnd]
        simp only [zero]
        congr 1
        split
        · rfl
        · rename_i absent
          rw [CSemantics.Mode.resume_none (s := t) (by simpa using absent),
            CSemantics.Mode.resume_none (by simp [CSemantics.Scalars.holds])]
          rfl

/-- A checked function has equal behaviour in equal placements. -/
theorem TypedFunction.run {d f} (h : TypedFunction W d f) {symbol literal Λ}
    (P : Placed W symbol literal Λ) (φ : Oracle) (n : Nat) (vs : List Val) (m : Mem) :
    CSemantics.Mode.runFun W.temps W.names Λ φ n f vs m =
      runFunction W.env symbol literal φ n d vs m := by
  obtain @⟨t, ls, ps, is, temps, header, _, ret, _, params, hl, hp, hi, len, sizes, distinct, hb, body⟩ := h
  rw [CSemantics.Mode.runFun_eq, runFunction, temps, header, ret, hp, hi, hl]
  obtain ⟨same, mem⟩ := allocate_same sizes m
  have keys := allocate_keys (d.objects W.env ls) m
  have keys' := allocate_keys (ps ++ is) m
  simp only [bind, pure, guard, if_true, Option.bind_some]
  generalize allocate (d.objects W.env ls) m = r at same mem keys ⊢
  generalize allocate (ps ++ is) m = r' at same mem keys' ⊢
  obtain ⟨E, m₁⟩ := r
  obtain ⟨E', m₁'⟩ := r'
  cases mem
  dsimp only at same keys keys' ⊢
  rw [← keys, ← keys'] at body
  rw [← keys'] at distinct
  have A := P.active (φ := φ) (τ := W.temps) same distinct
  have ends := hb.finish n n (Γ := ⟨W.env, symbol, literal, φ, E, W.temps⟩)
    (Γ' := ⟨W.names, Λ, φ, E'⟩)
    (enter := fun l m => resume ⟨W.env, symbol, literal, φ, E, W.temps⟩ d.ret n (.label l) d.scope m d.body)
    (same := fun l m => body.resume A d.ret n Fits.label m)
  simp only [body.run A] at ends
  have drop : (E.drop d.params.length).map (·.2.1) = (E'.drop ps.length).map (·.2.1) := by
    have := congrArg (fun x => (x.drop d.params.length).map Prod.fst) same
    simpa [len, ← List.map_drop, Function.comp_def] using this
  have take : (E.take d.params.length).map (fun s => (s.2.1, (0 : Int), s.2.2)) =
      (E'.take ps.length).map (fun s => (s.2.1, (0 : Int), s.2.2)) := by
    have := congrArg (fun x => (x.take d.params.length).map fun s => (s.1, (0 : Int), s.2)) same
    simpa [len, ← List.map_take, Function.comp_def] using this
  rw [bindParams_eq P.layout params same, paramReads_eq P.layout params]
  cases bindParams W.env d.params E vs m₁ with
  | none => rfl
  | some m₂ =>
      have ends := ends m₂
      have enclose := mode_enclose (Γ := ⟨W.env, symbol, literal, φ, E, W.temps⟩)
      simp only [bind, Option.bind_some, drop, take, enclose] at ends ⊢
      rw [← Option.bind_assoc, ← Option.bind_assoc, ends]

/-- What a block holds on the two sides. -/
inductive SameCallee (W : World) : Option Callee → Option CSemantics.Objects.Callee → Prop where
  | none : SameCallee W none none
  | defined {d f} : TypedFunction W d f → SameCallee W (some (.defined d)) (some (.defined f))
  | external {x t ty} : W.names.type ty = some t →
      SameCallee W (some (.external x t)) (some (.external x ty))

/-- Calls behave alike at every budget if every block has corresponding
    functions. -/
theorem call_eq (X : CSemantics.Objects.Model) {symbol literal Λ} (P : Placed W symbol literal Λ)
    {code : Block → Option Callee} {code' : Block → Option CSemantics.Objects.Callee}
    (same : ∀ b, SameCallee W (code b) (code' b)) (n : Nat) :
    CSemantics.Mode.callWith W.temps X W.names Λ code' n = call X W.env symbol literal code n := by
  induction n with
  | zero => exact CSemantics.Mode.callWith_zero
  | succ n ih =>
      funext b t vs m
      rw [CSemantics.Mode.callWith_succ, call, ih]
      have := same b
      generalize code b = c at this ⊢
      generalize code' b = c' at this ⊢
      cases this with
      | none => rfl
      | @defined d f typed =>
          have type : CSemantics.Objects.funType W.names f = some d.type := by
            obtain ⟨_, _, _, _, h, _⟩ := typed; exact h
          simp only [bind, Option.bind_some, typed.run P, type]
          by_cases eq : d.type = t <;> simp [eq, guard]
      | @external x u ty type =>
          simp only [bind, Option.bind_some, type]
          by_cases eq : u = t <;> simp [eq, guard] <;> cases t <;> rfl

end LCC.Cparser.ElabProof.Objects
