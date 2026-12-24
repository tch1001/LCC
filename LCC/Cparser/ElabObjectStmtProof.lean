/-
  Typed statements run alike from the start and from every target inside
  them, at every budget: the flow, the memory and the accesses are equal.
-/
import LCC.Cparser.ElabObjectInitProof

namespace LCC.Cparser.ElabProof.Objects

open CSemantics.Objects (Out Flow Log after andThen again switched loop enter join locals)
open CSemantics.Scalars (Target)

variable {W : World} {ρ : Scope} {Γ : Ctx} {Γ' : CSemantics.Objects.Ctx}

/-- The two sides also agree on the local objects of an activation. -/
structure Active (W : World) (Γ : Ctx) (Γ' : CSemantics.Objects.Ctx) : Prop
    extends Linked W Γ Γ' where
  slot : ∀ {i k}, W.links.slots.lookup i = some k →
    ∃ p, Γ.slots.lookup i = some p ∧ Γ'.slots.lookup k = some p

/-! ## Local objects -/

theorem TypedLocal.stamp {l d} (h : TypedLocal W l d) :
    W.links.slots.lookup l.index = some d.id.stamp := by
  cases h <;> assumption

/-- The blocks of the declared objects. -/
def Blocks (Γ : Ctx) (Γ' : CSemantics.Objects.Ctx) (ls : List Local)
    (ds : List (C.ident × C.typ)) : Prop :=
  ds.mapM (fun d => Γ'.slots.lookup d.1.stamp) = blocks Γ ls

theorem Blocks.append {ls ls' ds ds'} (h : Blocks Γ Γ' ls ds) (h' : Blocks Γ Γ' ls' ds') :
    Blocks Γ Γ' (ls ++ ls') (ds ++ ds') := by
  unfold Blocks blocks automatic at *
  rw [List.mapM_append, h, h', List.filter_append, List.mapM_append]

/-- The declarations of a group: nothing to jump to. -/
theorem TypedLocals.still {ls ds} (h : TypedLocals W ls ds) :
    (∀ ts, locals (ds ++ ts) = locals ds ++ locals ts) ∧
    ∀ u ts, CSemantics.Scalars.holdsList u (ds ++ ts) = CSemantics.Scalars.holdsList u ts := by
  induction h with
  | nil => exact ⟨fun _ => rfl, fun _ _ => rfl⟩
  | static _ _ ih => exact ih
  | auto _ _ _ ih =>
      refine ⟨fun ts => ?_, fun u ts => ?_⟩
      · simp only [List.cons_append, locals, ih.1 ts]
      · simp [CSemantics.Scalars.holdsList, CSemantics.Scalars.holds, ih.2]

theorem TypedLocals.blocks {ls ds} (h : TypedLocals W ls ds) (A : Active W Γ Γ') :
    Blocks Γ Γ' ls (locals ds) := by
  induction h with
  | nil => rfl
  | static hs _ ih =>
      unfold Blocks Objects.blocks automatic at *
      rw [List.filter_cons_of_neg (by simp [hs]), ih]
  | auto hs hl _ ih =>
      obtain ⟨p, hp, hq⟩ := A.slot hl.stamp
      unfold Blocks Objects.blocks automatic at *
      rw [List.filter_cons_of_pos (by simp [hs]), locals, List.mapM_cons, List.mapM_cons, ih, hp, hq]

theorem declare_init {sto : C.storage} (h : CSemantics.Objects.automatic sto = true) (m : Mem)
    (id : C.ident) (ty : C.typ) (i : C.init) :
    CSemantics.Mode.declare Γ.temps Γ' m (.mk sto id ty (some i)) = (do
      let es ← CSemantics.Objects.steps Γ'.names true (.mk (.EVar id) ty) i
      CSemantics.Mode.perform Γ.temps Γ' es m) := by
  rw [CSemantics.Mode.declare, h]
  rfl

theorem TypedLocal.start {l d} (h : TypedLocal W l d) (hs : l.static = false) (A : Active W Γ Γ')
    (ls : List Local) (m : Mem) : start Γ (l :: ls) m = (do
      let (_, m, X) ← CSemantics.Mode.declare Γ.temps Γ' m d
      after X (start Γ ls m)) := by
  obtain ⟨⟨b, n⟩, hp, hq⟩ := A.slot h.stamp
  rw [Objects.start, if_neg (by simp [hs]), hp]
  cases h with
  | plain sto _ hi =>
      simp only [C.decl.id] at hq
      rw [CSemantics.Mode.declare, hq, hi, sto]
      exact (after_nil _).symm
  | init sto hr hi =>
      have found : Γ'.find _ = some b := (A.find (r := .slot l.index) hr).trans (by
        rw [Ctx.object, hp]; rfl)
      rw [declare_init sto, hi.perform A.toLinked found]
      have : l.init ≠ .NO_INIT := by
        intro none
        obtain ⟨hs, _, _⟩ := hi
        rw [none, plan] at hs
        cases hs
      simp only [bind, Option.bind_some, Option.bind_assoc]

theorem TypedLocals.run {ls ds} (h : TypedLocals W ls ds) (A : Active W Γ Γ') (R : Ty) (n : Nat)
    (ts : List C.stmt) (m : Mem) : CSemantics.Mode.runList Γ.temps Γ' R n m (ds ++ ts) = (do
      let (_, m, X) ← start Γ ls m
      after X (CSemantics.Mode.runList Γ.temps Γ' R n m ts)) := by
  induction h generalizing m with
  | nil => exact (after_nil _).symm
  | static hs _ ih =>
      rw [ih, start, if_pos hs]
  | auto hs hl _ ih =>
      rw [hl.start hs A, List.cons_append, CSemantics.Mode.runList_cons, CSemantics.Mode.run_decl]
      simp only [bind]
      rcases CSemantics.Mode.declare Γ.temps Γ' m _ with _ | ⟨_, m, X⟩
      · rfl
      · simp only [Option.bind_some, pure, andThen, ih]
        rcases start Γ _ m with _ | ⟨_, m, Y⟩
        · rfl
        · exact after_after ..

theorem TypedLocals.skip {ls ds} (h : TypedLocals W ls ds) (R : Ty) (n : Nat) (u : Target)
    (ts : List C.stmt) (m : Mem) : CSemantics.Mode.resumeList Γ.temps Γ' R n u m (ds ++ ts) =
      CSemantics.Mode.resumeList Γ.temps Γ' R n u m ts := by
  induction h with
  | nil => rfl
  | static _ _ ih => exact ih
  | auto _ _ _ ih => simp [CSemantics.Mode.resumeList_cons, CSemantics.Scalars.holds, ih]

/-! ## Targets -/

/-- A case target has the width of the enclosing switch. -/
def Fits (sw : Option Bool) (u : Target) : Prop := ∀ w z, u = .case w z → sw = some w

theorem Fits.label {sw l} : Fits sw (.label l) := by rintro _ _ ⟨⟩

theorem Fits.deep {sw sw' u} (h : u.deep = true) (_ : Fits sw u) : Fits sw' u := by
  rintro w z rfl
  simp [Target.deep] at h

theorem hits_case {u : Target} {w e e' m} (fits : Fits (some w) u)
    (h : caseValue ρ w e = some (CSemantics.Scalars.caseValue w m)) :
    u.hits (.Scase e' m) = hitsCase u ρ e := by
  cases u with
  | label | default => rfl
  | case w' z =>
      cases fits w' z rfl
      simp only [Target.hits, hitsCase, h]
      rfl

mutual
theorem TypedStmt.holds {sw ρ s t} (h : TypedStmt W sw ρ s t) {u} (fits : Fits sw u) :
    CSemantics.Scalars.holds u t = holds u ρ s := by
  cases h with
  | skip | computation | ret | give | leave | stop | next | goto =>
      simp [Objects.holds, CSemantics.Scalars.holds]
  | label h | default h => rw [Objects.holds, CSemantics.Scalars.holds, h.holds fits]
  | «case» v h => rw [Objects.holds, CSemantics.Scalars.holds, hits_case fits v, h.holds fits]
  | «while» _ h | doWhile _ h => rw [Objects.holds, CSemantics.Scalars.holds, h.holds fits]
  | @«for» _ _ i _ _ _ _ _ _ _ _ _ _ _ _ h =>
      cases i <;> rw [Option.map, Objects.holds, CSemantics.Scalars.holds, h.holds fits] <;>
        intros <;> simp_all
  | ifThen _ h => simp [Objects.holds, CSemantics.Scalars.holds, h.holds fits]
  | ifElse _ ha hb => rw [Objects.holds, CSemantics.Scalars.holds, ha.holds fits, hb.holds fits]
  | forDecl hi hd _ _ h =>
      rw [Objects.holds, CSemantics.Scalars.holds, hd.still.2, hi]
      simp [CSemantics.Scalars.holdsList, CSemantics.Scalars.holds, h.holds fits]
  | switch _ _ h =>
      rw [Objects.holds, CSemantics.Scalars.holds]
      cases d : u.deep
      · rfl
      · rw [h.holds (fits.deep d)]
  | block h => rw [Objects.holds, CSemantics.Scalars.holds, h.holds fits]

theorem TypedList.holds {sw ρ ss ts} (h : TypedList W sw ρ ss ts) {u} (fits : Fits sw u) :
    CSemantics.Scalars.holdsList u ts = holdsList u ρ ss := by
  cases h with
  | nil => rw [holdsList, CSemantics.Scalars.holdsList]
  | decl hi hd hs => rw [hd.still.2, hs.holds fits, holdsList, hi]
  | cons h hs =>
      rw [holdsList, CSemantics.Scalars.holdsList, h.holds fits, hs.holds fits]
      rintro _ rfl
      cases h
end

theorem select_eq {w z ρ b b'} (h : TypedStmt W (some w) ρ b b') :
    CSemantics.Scalars.select w z b' = select w z ρ b := by
  rw [CSemantics.Scalars.select, select, h.holds (by rintro _ _ ⟨⟩; rfl),
    h.holds (by rintro _ _ ⟨⟩)]

theorem select_fits {w z ρ b u} (h : select w z ρ b = some u) : Fits (some w) u := by
  rw [select] at h
  split at h
  · cases h; rintro _ _ ⟨⟩; rfl
  · split at h <;> cases h
    rintro _ _ ⟨⟩

theorem selector_wide {v : Val} {t : Ty} {w z} (h : CSemantics.Objects.selector v t = some (w, z)) :
    w = wide t := by
  simp only [CSemantics.Objects.selector, bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, h⟩ := h
  cases h
  rfl

/-! ## Clauses and blocks -/

theorem TypedAction.run {ρ a t} (h : TypedAction W ρ a t) (L : Linked W Γ Γ') (m : Mem) :
    CSemantics.Mode.action Γ.temps Γ' m t = action Γ ρ m a := by
  cases h with
  | skip => rfl
  | expr h =>
      rw [CSemantics.Mode.action, action, CSemantics.Mode.perform, h.value L]
      rcases value Γ ρ m _ with _ | ⟨_, m, X⟩
      · rfl
      · exact congrArg (fun X => some ((), m, X)) (List.append_nil X)

theorem TypedTest.run {ρ a t} (h : TypedTest W ρ a t) (L : Linked W Γ Γ') (m : Mem) :
    CSemantics.Mode.test Γ.temps Γ' m t = test Γ ρ m a := by
  cases h with
  | always =>
      rw [CSemantics.Mode.test, CSemantics.Mode.value, CSemantics.Objects.number,
        CSemantics.Mode.eval_const]
      rfl
  | expr h => exact h.test L m

theorem leave_eq (bs : List Block) (ts : List C.stmt) (o : Out Flow) :
    CSemantics.Objects.leave bs ts o =
      leave bs (fun l => CSemantics.Scalars.holdsList (.label l) ts) o := by
  rcases o with ⟨_ | _ | _ | v | _, m, X⟩ <;> try rfl

theorem mode_confine {α} (r : Option (Out α)) : CSemantics.Mode.confine Γ.temps r = Γ.confine r := rfl

theorem mode_enclose (r : Option (Out Flow)) : CSemantics.Mode.enclose Γ.temps r = Γ.enclose r := by
  unfold CSemantics.Mode.enclose Ctx.enclose
  split
  · rcases r with _ | o
    · rfl
    · exact (leave_eq _ [] o).trans (by simp [CSemantics.Scalars.holdsList])
  · rfl

/-- The loops of the two sides, whose parts are compared later. -/
theorem cycle_eq (R : Ty) (n : Nat) {c b next} :
    CSemantics.Mode.cycle Γ.temps Γ' R n c b next =
      loop (fun m => Γ.confine (CSemantics.Mode.test Γ.temps Γ' m c))
        (fun m => Γ.enclose (CSemantics.Mode.run Γ.temps Γ' R n m b)) next := by
  unfold CSemantics.Mode.cycle
  simp only [mode_confine, mode_enclose]

/-- Storing the result of a function that returns a structure. -/
theorem deliver_eq {s i r r' u v e t} (hi : W.links.Refers (.slot 0) i.stamp)
    (hr : W.names.type r = some (.Tpointer s Ctypes.noattr)) (hr' : W.names.type r' = some s)
    (hv : W.names.type v = some s) (h : TypedExpr W ρ e t) (L : Linked W Γ Γ') (m : Mem) :
    CSemantics.Mode.value Γ.temps Γ' m (.mk (.EBinop .Oassign
      (.mk (.EUnop .Oderef (.mk (.EVar i) r)) r') t u) v) = deliver Γ ρ s m e := by
  rw [CSemantics.Mode.value, CSemantics.Mode.eval_binop, CSemantics.Mode.eval_unop,
    CSemantics.Mode.eval_var, CSemantics.Objects.eval, L.find hi, deliver]
  have etyp : ∀ d t, (C.exp.mk d t).etyp = t := fun _ _ => rfl
  simp only [CSemantics.Objects.Ctx.type, L.names, etyp, hr, hr', hv, h.type, h.eval L,
    L.env, L.layout, bind, Option.bind_some]
  cases typeOf Γ.env ρ e <;> rfl

/-- The declarations directly in a block have the blocks of its variables. -/
theorem TypedList.blocks {sw ρ ss ts} (h : TypedList W sw ρ ss ts) (A : Active W Γ Γ') :
    ∃ ls, direct ρ ss = some ls ∧ Blocks Γ Γ' ls (locals ts) := by
  induction ss generalizing ρ ts with
  | nil => cases h; exact ⟨[], rfl, rfl⟩
  | cons s ss ih =>
      cases h with
      | decl hi hd hs =>
          obtain ⟨ls, eq, same⟩ := ih hs
          refine ⟨_ ++ ls, by rw [direct, hi]; simp only [bind, Option.bind_some, eq]; rfl, ?_⟩
          rw [hd.still.1]
          exact (hd.blocks A).append same
      | @cons _ _ _ t _ ts h hs =>
          obtain ⟨ls, eq, same⟩ := ih hs
          have left : direct ρ (s :: ss) = direct (ρ.past (extent s)) ss := by
            cases h <;> simp [direct]
          have right : locals (t :: ts) = locals ts := by
            cases h <;> simp [locals]
          exact ⟨ls, left ▸ eq, right ▸ same⟩

/-- Nothing happens after the last statement. -/
theorem andThen_end (o : Out Flow) : andThen o (fun m => some (.normal, m, [])) = some o := by
  rcases o with ⟨_ | _ | _ | _ | _, m, X⟩ <;> simp [andThen, after]

theorem run_loop (R : Ty) (n : Nat) (m : Mem) {c j b l l'} :
    CSemantics.Mode.run Γ.temps Γ' R n m (.mk (.Sfor (.mk .Sskip l) c j b) l') =
      loop (fun m => Γ.confine (CSemantics.Mode.test Γ.temps Γ' m c))
        (fun m => Γ.enclose (CSemantics.Mode.run Γ.temps Γ' R n m b))
        (fun m => Γ.confine (CSemantics.Mode.action Γ.temps Γ' m j)) n m := by
  rw [CSemantics.Mode.run_for, CSemantics.Mode.action]
  simp only [bind, Option.bind_some, cycle_eq]
  exact after_nil _

theorem runList_single (R : Ty) (n : Nat) (m : Mem) (t : C.stmt) :
    CSemantics.Mode.runList Γ.temps Γ' R n m [t] = CSemantics.Mode.run Γ.temps Γ' R n m t := by
  rw [CSemantics.Mode.runList_cons]
  simp only [CSemantics.Mode.runList_nil]
  rcases CSemantics.Mode.run Γ.temps Γ' R n m t with _ | o
  · rfl
  · exact andThen_end o

theorem resume_skip (R : Ty) (n : Nat) (u : Target) (m : Mem) (l : C.location) :
    CSemantics.Mode.resume Γ.temps Γ' R n u m (.mk .Sskip l) = none := by
  exact CSemantics.Mode.resume_simple trivial

theorem resumeList_single (R : Ty) (n : Nat) (u : Target) (m : Mem) (t : C.stmt) :
    CSemantics.Mode.resumeList Γ.temps Γ' R n u m [t] =
      if CSemantics.Scalars.holds u t then CSemantics.Mode.resume Γ.temps Γ' R n u m t else none := by
  rw [CSemantics.Mode.resumeList_cons]
  simp only [CSemantics.Mode.runList_nil, CSemantics.Mode.resumeList_nil]
  split
  · rcases CSemantics.Mode.resume Γ.temps Γ' R n u m t with _ | o
    · rfl
    · exact andThen_end o
  · rfl

/-- The block that Elab makes of a loop with declarations. -/
theorem forBlock {sw σ ls ds b c' j' b' m₁ m₂} (hd : TypedLocals W ls ds) (A : Active W Γ Γ')
    (h : TypedStmt W sw σ b b') :
    let f := C.stmt.mk (.Sfor (.mk .Sskip m₁) c' j' b') m₂
    ((locals (ds ++ [f])).mapM fun d => Γ'.slots.lookup d.1.stamp) = blocks Γ ls ∧
    (fun l => CSemantics.Scalars.holdsList (.label l) (ds ++ [f])) =
      fun l => holds (.label l) σ b := by
  refine ⟨?_, funext fun l => ?_⟩
  · rw [hd.still.1]
    simpa [locals, Blocks] using hd.blocks A
  · rw [hd.still.2]
    simp [CSemantics.Scalars.holdsList, CSemantics.Scalars.holds, h.holds Fits.label]

theorem listBlock {sw ρ ss ts} (h : TypedList W sw ρ ss ts) (A : Active W Γ Γ') :
    ((locals ts).mapM fun d => Γ'.slots.lookup d.1.stamp) = (do blocks Γ (← direct ρ ss)) ∧
    (fun l => CSemantics.Scalars.holdsList (.label l) ts) = fun l => holdsList (.label l) ρ ss := by
  obtain ⟨ls, eq, same⟩ := h.blocks A
  exact ⟨by rw [eq]; exact same, funext fun l => h.holds Fits.label⟩

/-! ## Simulation -/

mutual
theorem TypedStmt.run {sw ρ s t} (h : TypedStmt W sw ρ s t) (A : Active W Γ Γ') (R : Ty) (n : Nat)
    (m : Mem) : CSemantics.Mode.run Γ.temps Γ' R n m t = run Γ R n ρ m s := by
  have L := A.toLinked
  cases h with
  | skip => rw [CSemantics.Mode.run_skip, Objects.run]
  | stop => rw [CSemantics.Mode.run_break, Objects.run]
  | next => rw [CSemantics.Mode.run_continue, Objects.run]
  | goto => rw [CSemantics.Mode.run_goto, Objects.run]
  | leave =>
      rw [CSemantics.Mode.run_leave, Objects.run]
      simp
  | computation h => rw [CSemantics.Mode.run_do, Objects.run, h.value L]
  | ret ho h => rw [CSemantics.Mode.run_return, Objects.run, ho, h.valueAt L]
  | give ho hi hr hr' hv h =>
      rw [CSemantics.Mode.run_seq, CSemantics.Mode.run_do, Objects.run, ho]
      simp only [deliver_eq hi hr hr' hv h L, CSemantics.Mode.run_leave, bind, Option.bind_assoc]
      rcases deliver Γ ρ _ m _ with _ | ⟨_, m, X⟩
      · rfl
      · by_cases void : R = .Tvoid <;> simp [void, andThen, after, guard, failure]
  | label h | «case» _ h | default h => rw [CSemantics.Mode.run_labeled, Objects.run, h.run A]
  | ifThen hc h =>
      rw [CSemantics.Mode.run_if, Objects.run, hc.test L]
      simp only [h.run A, CSemantics.Mode.run_skip]
  | ifElse hc ha hb =>
      rw [CSemantics.Mode.run_if, Objects.run, hc.test L]
      simp only [ha.run A, hb.run A]
  | «while» hc h =>
      rw [CSemantics.Mode.run_while, Objects.run]
      simp only [hc.test L, h.run A, action, cycle_eq]
  | doWhile hc h =>
      rw [CSemantics.Mode.run_doWhile, Objects.run]
      simp only [hc.test L, h.run A, action, cycle_eq, mode_enclose]
  | @«for» _ _ i _ _ _ _ _ _ _ _ _ hi hc hj h =>
      cases i with
      | none =>
          cases hi
          rw [CSemantics.Mode.run_for, Option.map, Objects.run, CSemantics.Mode.action]
          simp only [hc.run L, hj.run L, h.run A, bind, Option.bind_some, after_nil, cycle_eq, mode_confine]
      | some i =>
          rw [CSemantics.Mode.run_for, Option.map, Objects.run]
          simp only [hi.run L, hc.run L, hj.run L, h.run A, cycle_eq, mode_confine]
  | forDecl hi hd hc hj h =>
      obtain ⟨bs, inside⟩ := forBlock hd A h
      rw [CSemantics.Mode.run_block, Objects.run, bs, hi]
      simp only [bind, Option.bind_some, hd.run A, runList_single, run_loop, leave_eq, inside,
        hc.run L, hj.run L, h.run A, Option.bind_assoc]
  | switch he ht h =>
      rw [CSemantics.Mode.run_switch, Objects.run, he.value L, CSemantics.Objects.Ctx.type, L.names,
        he.type, ← L.env, ht]
      simp only [bind, Option.bind_some]
      rcases value Γ ρ m _ with _ | ⟨v, m, X⟩
      · rfl
      simp only [Option.bind_some]
      cases hs : CSemantics.Objects.selector v _ with
      | none => rfl
      | some p =>
          obtain ⟨w, z⟩ := p
          cases selector_wide hs
          simp only [Option.bind_some]
          rw [select_eq h]
          cases chosen : select _ z ρ _ with
          | none => rfl
          | some u => simp only [h.resume A R n (select_fits chosen)]
  | block h =>
      obtain ⟨bs, inside⟩ := listBlock h A
      rw [CSemantics.Mode.run_block, Objects.run, bs]
      simp only [h.run A, leave_eq, inside, bind, Option.bind_assoc]

theorem TypedList.run {sw ρ ss ts} (h : TypedList W sw ρ ss ts) (A : Active W Γ Γ') (R : Ty)
    (n : Nat) (m : Mem) : CSemantics.Mode.runList Γ.temps Γ' R n m ts = runList Γ R n ρ m ss := by
  cases h with
  | nil => rw [CSemantics.Mode.runList_nil, runList]
  | decl hi hd hs =>
      rw [hd.run A, runList, hi]
      simp only [hs.run A, bind, Option.bind_some]
  | cons h hs =>
      rw [CSemantics.Mode.runList_cons, runList, h.run A]
      · simp only [hs.run A]
      · rintro _ rfl
        cases h

theorem TypedStmt.resume {sw ρ s t} (h : TypedStmt W sw ρ s t) (A : Active W Γ Γ') (R : Ty)
    (n : Nat) {u : Target} (fits : Fits sw u) (m : Mem) :
    CSemantics.Mode.resume Γ.temps Γ' R n u m t = resume Γ R n u ρ m s := by
  have L := A.toLinked
  cases h with
  | skip | stop | next | goto | leave | computation | ret =>
      rw [CSemantics.Mode.resume_simple trivial]
      simp [Objects.resume]
  | give =>
      rw [CSemantics.Mode.resume_seq, CSemantics.Mode.resume_simple trivial]
      rw [CSemantics.Mode.resume_simple trivial]
      simp [CSemantics.Scalars.holds, Objects.resume]
  | label h => rw [CSemantics.Mode.resume_labeled, Objects.resume, h.run A, h.resume A R n fits]
  | «case» hv h =>
      rw [CSemantics.Mode.resume_labeled, Objects.resume, h.run A, h.resume A R n fits, hits_case fits hv]
  | default h => rw [CSemantics.Mode.resume_labeled, Objects.resume, h.run A, h.resume A R n fits]
  | ifThen hc h =>
      rw [CSemantics.Mode.resume_if, Objects.resume, h.holds fits, h.resume A R n fits, resume_skip]
  | ifElse hc ha hb =>
      rw [CSemantics.Mode.resume_if, Objects.resume, ha.holds fits, ha.resume A R n fits,
        hb.resume A R n fits]
  | «while» hc h =>
      rw [CSemantics.Mode.resume_while, Objects.resume, h.resume A R n fits]
      simp only [hc.test L, h.run A, action, cycle_eq, mode_enclose]
  | doWhile hc h =>
      rw [CSemantics.Mode.resume_doWhile, Objects.resume, h.resume A R n fits]
      simp only [hc.test L, h.run A, action, cycle_eq, mode_enclose]
  | @«for» _ _ i _ _ _ _ _ _ _ _ _ hi hc hj h =>
      rw [CSemantics.Mode.resume_for, h.resume A R n fits]
      simp only [hc.run L, hj.run L, h.run A, cycle_eq, mode_enclose, mode_confine]
      cases i <;> rw [Option.map, Objects.resume] <;> simp
  | forDecl hi hd hc hj h =>
      obtain ⟨bs, inside⟩ := forBlock hd A h
      have held : CSemantics.Scalars.holds u _ = _ := h.holds fits
      rw [CSemantics.Mode.resume_block, Objects.resume, bs, hi]
      simp only [bind, Option.bind_some, hd.skip, resumeList_single, leave_eq, inside,
        CSemantics.Scalars.holds, held, CSemantics.Mode.resume_for, cycle_eq, mode_enclose, mode_confine, h.resume A R n fits]
      cases blocks Γ _ with
      | none => rfl
      | some bs =>
          cases Objects.holds u _ _ with
          | false => rfl
          | true => simp [guard, hc.run L, hj.run L, h.run A, Option.bind_assoc]
  | switch he ht h =>
      rw [CSemantics.Mode.resume_switch, Objects.resume]
      cases d : u.deep
      · rfl
      · rw [h.resume A R n (fits.deep d)]
  | block h =>
      obtain ⟨bs, inside⟩ := listBlock h A
      rw [CSemantics.Mode.resume_block, Objects.resume, bs]
      simp only [h.resume A R n fits, leave_eq, inside, bind, Option.bind_assoc]

theorem TypedList.resume {sw ρ ss ts} (h : TypedList W sw ρ ss ts) (A : Active W Γ Γ') (R : Ty)
    (n : Nat) {u : Target} (fits : Fits sw u) (m : Mem) :
    CSemantics.Mode.resumeList Γ.temps Γ' R n u m ts = resumeList Γ R n u ρ m ss := by
  cases h with
  | nil => rw [CSemantics.Mode.resumeList_nil, resumeList]
  | decl hi hd hs =>
      rw [hd.skip, resumeList, hi, hs.resume A R n fits]
      rfl
  | cons h hs =>
      rw [CSemantics.Mode.resumeList_cons, resumeList, h.holds fits, h.resume A R n fits,
        hs.resume A R n fits]
      · simp only [hs.run A]
      · rintro _ rfl
        cases h
end

end LCC.Cparser.ElabProof.Objects
