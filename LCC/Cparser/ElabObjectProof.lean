/-
  Soundness of the validator for units with objects in memory: the parsed
  source and the checked tree from Elab have the same exit value at every
  budget. If external functions behave alike, the events are the same too.
-/
import LCC.Cparser.ElabObjectFunProof
import LCC.Cparser.ObjectLinkAtoms
import LCC.Cparser.ObjectLinkProof
import LCC.Cparser.ObjectTempAtoms

namespace LCC.Cparser.ElabProof.Objects

open CSemantics.Objects (Out Names Layout Oracle reserve protect bytes distinct)

variable {W : World}

/-! ## Initial memory -/

theorem TypedObjects.length {as bs} (h : TypedObjects W as bs) : as.length = bs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- The initializers make the same memory. -/
theorem TypedObjects.setUp {as bs} (h : TypedObjects W as bs) {symbol literal Λ}
    (P : Placed W symbol literal Λ) (slots : W.links.slots = [])
    (found : ∀ a ∈ as, ∃ b, symbol a.symbol = some b) (m : Mem) :
    CSemantics.Objects.setUp W.names Λ bs m =
      setUp ⟨W.env, symbol, literal, fun _ _ _ _ => none, [], false⟩ as m := by
  have A := P.active (φ := fun _ _ _ _ => none) (E := []) (E' := []) (τ := false) rfl List.nodup_nil
  have same : W.enter [] [] = W := by
    obtain ⟨N, ce, ⟨_, _⟩, _⟩ := W
    cases slots; rfl
  simp only [List.map_nil, same] at A
  induction h generalizing m with
  | nil => rfl
  | cons h _ ih =>
      have ih := ih fun a ha => found a (List.mem_cons_of_mem _ ha)
      have found := found _ List.mem_cons_self
      cases h with
      | function | zero | external => exact ih m
      | @«variable» s t c i ρ id ty i' hr hi =>
          obtain ⟨b, hb⟩ := found
          have hb : symbol s = some b := hb
          have at_ : CSemantics.Objects.Ctx.find ⟨W.names, Λ, fun _ _ _ _ => none, []⟩ id.stamp =
              some b := (A.find hr).trans hb
          have key := hi.perform A.toLinked at_ m
          simp only [CSemantics.Mode.perform_false] at key
          have : i ≠ .NO_INIT := by
            rintro rfl
            obtain ⟨hs, _, _⟩ := hi
            rw [plan] at hs
            cases hs
          rw [CSemantics.Objects.setUp, Objects.setUp]
          · simp only [hb, bind, Option.bind_some, ← Option.bind_assoc] at key ⊢
            rw [key]
            simp only [ih]
          · exact this

/-! ## Definitions -/

/-- Blocks lead to corresponding definitions. -/
theorem TypedObjects.lookup {as bs} (h : TypedObjects W as bs) (gs : List Block) (b : Block) :
    (gs.zip as).lookup b = none ∧ (gs.zip bs).lookup b = none ∨
      ∃ x y, (gs.zip as).lookup b = some x ∧ (gs.zip bs).lookup b = some y ∧ TypedObject W x y := by
  induction h generalizing gs with
  | nil => exact .inl (by simp)
  | cons h _ ih =>
      cases gs with
      | nil => exact .inl ⟨rfl, rfl⟩
      | cons g gs =>
          simp only [List.zip_cons_cons, List.lookup_cons]
          cases b == g
          · exact ih gs
          · exact .inr ⟨_, _, rfl, rfl, h⟩

theorem TypedObjects.code {as bs} (h : TypedObjects W as bs) (gs : List Block) (b : Block) :
    SameCallee W (calleeAt (gs.zip as) b) (CSemantics.Objects.calleeAt (gs.zip bs) b) := by
  unfold calleeAt CSemantics.Objects.calleeAt
  rcases h.lookup gs b with ⟨h, h'⟩ | ⟨x, y, h, h', typed⟩
  · rw [h, h']; exact .none
  · rw [h, h']
    cases typed with
    | function typed => exact .defined typed
    | zero | «variable» => exact .none
    | external name type => cases name; exact .external type

theorem TypedObjects.append {as bs xs ys} (h : TypedObjects W as bs) (h' : TypedObjects W xs ys) :
    TypedObjects W (as ++ xs) (bs ++ ys) := by
  induction h with
  | nil => exact h'
  | cons h _ ih => exact .cons h ih

/-- The definitions of a unit contain no external function. -/
theorem defined_objects {p os} (h : CSemantics.Objects.objects p = some os) :
    ∀ id t, .external id t ∉ os :=
  fun id t ho => CSemantics.Objects.objects_defined h _ ho id t rfl

theorem calleeAt_defined {p os} (h : CSemantics.Objects.objects p = some os) (gs : List Block) :
    CSemantics.Objects.calleeAt (gs.zip os) =
      fun b => (CSemantics.Objects.functionAt (gs.zip os) b).map .defined := by
  funext b
  unfold CSemantics.Objects.calleeAt CSemantics.Objects.functionAt
  cases eq : (gs.zip os).lookup b with
  | none => rfl
  | some o =>
      cases o with
      | function | «variable» => rfl
      | external id t =>
          exact absurd (List.of_mem_zip (mem_of_lookup eq)).2 (defined_objects h id t)

/-- The functions of a unit are among its definitions. -/
def bodies (os : List CSemantics.Objects.Object) : List C.fundef := os.filterMap fun
  | .function f => some f
  | _ => none

theorem functions_definitions {p os} (h : CSemantics.Objects.definitions p = some os) :
    CSemantics.Objects.functions p = bodies os := by
  induction p generalizing os with
  | nil => cases h; rfl
  | cons g p ih =>
      obtain ⟨g, l⟩ := g
      rw [CSemantics.Objects.functions, List.filterMap_cons]
      change _ = _ at h
      unfold CSemantics.Objects.definitions at h
      split at h
      all_goals rename_i eq
      all_goals first
        | contradiction
        | (cases eq; exact ih h; done)
        | (cases eq
           simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
           first
             | (obtain ⟨_, _, os', h, rfl⟩ := h
                simpa [bodies, CSemantics.Objects.functions] using ih h)
             | (obtain ⟨os', h, rfl⟩ := h
                exact congrArg (_ :: ·) (ih h)))

/-- Only tentative definitions of variables are dropped. -/
theorem bodies_unite (strong : List Nat) : ∀ os, bodies (CSemantics.Objects.unite strong os) = bodies os
  | [] => rfl
  | o :: os => by
      have ih := bodies_unite strong os
      unfold CSemantics.Objects.unite
      cases o with
      | function f => exact congrArg (f :: ·) ih
      | external id t => exact ih
      | «variable» id t i => split <;> exact ih

theorem functions_objects {p os} (h : CSemantics.Objects.objects p = some os) :
    CSemantics.Objects.functions p = bodies os := by
  obtain ⟨xs, hd, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  rw [functions_definitions hd, bodies_unite]

theorem TypedObjects.mains {as bs} (h : TypedObjects W as bs) (x : String) :
    (functions as).filter (·.name == x) = [] ∧ (bodies bs).filter (·.fd_name.name == x) = [] ∨
    (∃ d f, (functions as).filter (·.name == x) = [d] ∧
      (bodies bs).filter (·.fd_name.name == x) = [f] ∧ TypedFunction W d f) ∨
    ∃ d e ds f g fs, (functions as).filter (·.name == x) = d :: e :: ds ∧
      (bodies bs).filter (·.fd_name.name == x) = f :: g :: fs := by
  induction h with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons h _ ih =>
      cases h with
      | zero | «variable» | external => exact ih
      | @function d f h =>
          have name : f.fd_name.name = d.name := by obtain ⟨_, _, h, _⟩ := h; exact h
          simp only [functions, bodies, List.filterMap_cons] at ih ⊢
          simp only [List.filter_cons, name]
          split
          · rcases ih with ⟨h₁, h₂⟩ | ⟨_, _, h₁, h₂, _⟩ | ⟨_, _, _, _, _, _, h₁, h₂⟩ <;>
              rw [h₁, h₂]
            · exact .inr (.inl ⟨_, _, rfl, rfl, h⟩)
            · exact .inr (.inr ⟨_, _, _, _, _, _, rfl, rfl⟩)
            · exact .inr (.inr ⟨_, _, _, _, _, _, rfl, rfl⟩)
          · exact ih

/-! ## Placement -/

theorem reserve_length {ns m bs m'} (h : reserve ns m = some (bs, m')) : bs.length = ns.length := by
  induction ns generalizing m bs with
  | nil => cases h; rfl
  | cons n ns ih =>
      rw [reserve] at h
      simp only [bind, Option.bind_eq_some_iff] at h
      obtain ⟨m₁, _, ⟨cs, m₂⟩, h, eq⟩ := h
      cases eq
      simp [ih h]

theorem lookup_of_mem {α β} [DecidableEq α] {as : List α} {bs : List β} (h : as.length ≤ bs.length)
    {a} (ha : a ∈ as) : ∃ b, (as.zip bs).lookup a = some b := by
  induction as generalizing bs with
  | nil => cases ha
  | cons a' as ih =>
      obtain _ | ⟨b, bs⟩ := bs
      · simp at h
      rw [List.zip_cons_cons, List.lookup_cons]
      by_cases eq : a = a'
      · subst eq; exact ⟨b, by simp⟩
      · rw [beq_false_of_ne eq]
        exact ih (by simpa using h) (by simpa [eq] using ha)

/-- Symbols and stamps of the same definitions have the same blocks. -/
theorem placed_symbol {xs : List Symbol} {ks : List Nat} (gs : List Block)
    (len : xs.length = ks.length) (distinct : ks.Nodup) {s k}
    (h : (xs.zip ks).lookup s = some k ∨
      (xs.zip ks).lookup s = none ∧ k ∉ (xs.zip ks).map Prod.snd) :
    (ks.zip gs).lookup k = (xs.zip gs).lookup s := by
  induction xs generalizing ks gs with
  | nil => cases ks <;> simp_all
  | cons x xs ih =>
      obtain _ | ⟨k', ks⟩ := ks
      · cases len
      obtain _ | ⟨g, gs⟩ := gs
      · simp
      rw [List.nodup_cons] at distinct
      simp only [List.zip_cons_cons, List.lookup_cons, List.map_cons, List.mem_cons, not_or] at h ⊢
      by_cases eq : s = x
      · subst eq
        simp only [beq_self_eq_true, Option.some.injEq, reduceCtorEq, false_and, or_false] at h
        simp [h]
      · rw [beq_false_of_ne eq] at h ⊢
        have : k ≠ k' := by
          rcases h with h | h
          · exact fun e => distinct.1 (e ▸ (List.of_mem_zip (mem_of_lookup h)).2)
          · exact h.2.1
        rw [beq_false_of_ne this]
        exact ih gs (by simpa using len) distinct.2 (h.imp_right fun h => ⟨h.1, h.2.2⟩)

/-- The rest of a list plays no role once the blocks run out. -/
theorem zip_append {α β} (as xs : List α) (gs : List β) (h : gs.length ≤ as.length) :
    (as ++ xs).zip gs = as.zip gs := by
  induction as generalizing gs with
  | nil => cases gs <;> simp_all
  | cons a as ih =>
      cases gs with
      | nil => simp
      | cons g gs => simpa using ih gs (by simpa using h)

/-- The two sides place a unit alike. -/
inductive SameImage (W : World) :
    Option Image → Option CSemantics.Objects.Linked → Prop where
  | none : SameImage W none none
  | some {I J} : W.names = J.names → W.env = I.env → Placed W I.symbol I.literal J.layout →
      (∀ b, SameCallee W (I.code b) (J.code b)) → I.mem = J.mem → SameImage W (some I) (some J)

theorem names_atom {p N N'} (h : CSemantics.Objects.names p N = some N') : N'.atom = N.atom := by
  induction p generalizing N with
  | nil => cases h; rfl
  | cons g p ih =>
      simp only [CSemantics.Objects.names, List.foldlM_cons, bind, Option.bind_eq_some_iff] at h ih
      obtain ⟨N₁, h₁, h⟩ := h
      rw [ih h]
      unfold Names.add at h₁
      split at h₁
      · simp only [bind, Option.bind_eq_some_iff] at h₁
        obtain ⟨_, _, h₁⟩ := h₁
        cases h₁; rfl
      · simp only [bind, Option.bind_eq_some_iff] at h₁
        obtain ⟨_, _, _, _, h₁⟩ := h₁
        split at h₁ <;> cases h₁
        rfl
      · cases h₁; rfl
      · split at h₁ <;> cases h₁
        rfl
      · cases h₁; rfl

/-- The objects `os` of a unit in their places. -/
def linked (N : Names) (os : List CSemantics.Objects.Object) : Option CSemantics.Objects.Linked :=
  (CSemantics.Objects.place N os).map fun r =>
    ⟨N, r.2.1, CSemantics.Objects.calleeAt (r.1.zip os), r.2.2⟩

/-- The names of further objects may be known. -/
theorem image_same {N : Names} {T : Table} {as xs bs ys} {τ : Bool}
    (typed : TypedObjects ⟨N, N.env, unitLinks (as ++ xs) (bs ++ ys), τ⟩ as bs)
    (len' : xs.length = ys.length) (env : ok (Ctypes.build_composite_env T.defs) = some N.env)
    (atoms : N.toComposites = layout N.env) (symbols : ((as ++ xs).map Object.symbol).Nodup)
    (stamps : ((bs ++ ys).map CSemantics.Objects.Object.stamp).Nodup)
    (literals : as.flatMap (Object.literals N.env) = bs.flatMap CSemantics.Objects.objectLiterals)
    (extents : bs.mapM (CSemantics.Objects.Object.extent N) = some (as.map (Object.extent N.env))) :
    SameImage ⟨N, N.env, unitLinks (as ++ xs) (bs ++ ys), τ⟩ (T.image as) (linked N bs) := by
  have len := typed.length
  have symbols' : (as.map Object.symbol).Nodup := by
    rw [List.map_append] at symbols; exact (List.nodup_append.mp symbols).1
  have stamps' : (bs.map CSemantics.Objects.Object.stamp).Nodup := by
    rw [List.map_append] at stamps; exact (List.nodup_append.mp stamps).1
  rw [linked, CSemantics.Objects.place, Table.image, env, extents, ← literals]
  simp only [symbols', stamps', bind, pure, Option.bind_some, guard, if_true, ← len]
  cases List.mapM bytes _ with
  | none => exact .none
  | some ts =>
  simp only [Option.bind_some]
  cases placed : reserve _ _ with
  | none => exact .none
  | some r =>
  obtain ⟨gs, m⟩ := r
  simp only [Option.bind_some]
  cases List.foldlM (m := Option) _ m _ with
  | none => exact .none
  | some m =>
  have size : (gs.take as.length).length = as.length := by
    have := reserve_length placed
    simp only [List.length_append, List.length_map] at this
    rw [List.length_take]
    omega
  have P : Placed ⟨N, N.env, unitLinks (as ++ xs) (bs ++ ys), τ⟩
      (fun s => ((as.map Object.symbol).zip (gs.take as.length)).lookup s)
      (fun c => ((distinct (as.flatMap (Object.literals N.env))).zip (gs.drop as.length)).lookup c)
      ⟨fun i => ((bs.map CSemantics.Objects.Object.stamp).zip (gs.take as.length)).lookup i,
        fun c => ((distinct (as.flatMap (Object.literals N.env))).zip
          (gs.drop as.length)).lookup c⟩ := by
    refine ⟨atoms, rfl, fun {s k} h => ?_⟩
    have := placed_symbol (gs.take as.length) (by simp [len, len']) stamps h
    rw [List.map_append, List.map_append, zip_append _ _ _ (by rw [size, List.length_map, len]; exact Nat.le_refl _),
      zip_append _ _ _ (by simp [size])] at this
    exact this
  have found : ∀ a ∈ as, ∃ b, ((as.map Object.symbol).zip
      (gs.take as.length)).lookup a.symbol = some b := fun a ha =>
    lookup_of_mem (by simp [size]) (List.mem_map_of_mem ha)
  simp only [Option.bind_some, typed.setUp P rfl found]
  cases Objects.setUp _ _ m with
  | none => exact .none
  | some m =>
  simp only [Option.bind_some]
  cases protect _ m with
  | none => exact .none
  | some m => exact .some rfl rfl P (typed.code _) rfl

/-! ## Units -/

/-- The run of the unique main. -/
def started (X : CSemantics.Objects.Model) (n : Nat) (p : C.program)
    (I : Option CSemantics.Objects.Linked) (temps : Bool := false) : Option (Out Val) := do
  let I ← I
  let [f] := CSemantics.Objects.mains p | none
  CSemantics.Mode.runFun temps I.names I.layout
    (CSemantics.Mode.callWith temps X I.names I.layout I.code n) n f [] I.mem

theorem runProgram_started {p N N' os} (hn : CSemantics.Objects.names p N = some N')
    (ho : CSemantics.Objects.objects p = some os) (n : Nat) :
    CSemantics.Objects.runProgram n p N = (do
      let (.Vint r, _) ← started .none n p (linked N' os) | none
      return r) := by
  rw [CSemantics.Objects.runProgram, CSemantics.Objects.image, hn, ho, linked, started]
  simp only [bind, Option.bind_some]
  cases CSemantics.Objects.place N' os with
  | none => rfl
  | some r =>
      simp only [Option.bind_some, Option.map_some, pure]
      cases CSemantics.Objects.mains p with
      | nil => rfl
      | cons f fs =>
          cases fs with
          | nil =>
              simp only [calleeAt_defined ho, CSemantics.Mode.callWith_false,
                CSemantics.Objects.callWith_defined]
              rfl
          | cons => rfl

theorem runLinked_started {p N N' os} (hn : CSemantics.Objects.names p N = some N')
    (ho : CSemantics.Objects.objects p = some os) (X : CSemantics.Objects.Model) (n : Nat) :
    CSemantics.Objects.runLinked X n p N = (do
      let (.Vint r, _, L) ←
        started X n p (linked N' (os ++ CSemantics.Objects.externals p os)) | none
      return (r, CSemantics.Objects.events L)) := by
  rw [CSemantics.Objects.runLinked, CSemantics.Objects.link, hn, ho, linked, started]
  simp only [bind, Option.bind_some]
  cases CSemantics.Objects.place N' _ with
  | none => rfl
  | some r =>
      simp only [Option.bind_some, Option.map_some, pure]
      cases CSemantics.Objects.mains p with
      | nil => rfl
      | cons f fs => cases fs <;> rfl

theorem runHidden_started {p N N' os} (hn : CSemantics.Objects.names p N = some N')
    (ho : CSemantics.Objects.objects p = some os) (X : CSemantics.Objects.Model) (n : Nat) :
    CSemantics.Objects.Temp.runHidden X n p N = (do
      let (.Vint r, _, L) ←
        started X n p (linked N' (os ++ CSemantics.Objects.externals p os)) true | none
      return (r, CSemantics.Objects.events L)) := by
  rw [CSemantics.Objects.Temp.runHidden, CSemantics.Objects.link, hn, ho, linked, started]
  simp only [bind, Option.bind_some]
  cases CSemantics.Objects.place N' _ with
  | none => rfl
  | some r =>
      simp only [Option.bind_some, Option.map_some, pure]
      cases CSemantics.Objects.mains p with
      | nil => rfl
      | cons f fs => cases fs <;> rfl

theorem image_start {W : World} {T : Table} {as p os I} (h : SameImage W (T.image as) I)
    (ho : CSemantics.Objects.objects p = some os) (typed : TypedObjects W T.objects os)
    (X : CSemantics.Objects.Model) (n : Nat) : T.start X n as = started X n p I W.temps := by
  rw [Table.start, started]
  simp only [bind, CSemantics.Objects.mains, functions_objects ho]
  generalize T.image as = x at h ⊢
  cases h with
  | none => rfl
  | @some I J names env P code mem =>
      simp only [Option.bind_some]
      rcases typed.mains "main" with ⟨h₁, h₂⟩ | ⟨d, f, h₁, h₂, h⟩ | ⟨_, _, _, _, _, _, h₁, h₂⟩
      · rw [h₁, h₂]
      · rw [h₁, h₂]
        dsimp only
        rw [← names, ← mem, call_eq X P code, h.run P, env]
      · rw [h₁, h₂]

theorem TypedObjects.linkedParts {as bs} (h : TypedObjects W as bs)
    (external : ∀ a ∈ as, ∃ x t, a = .external x t) :
    as.flatMap (Object.literals W.env) = bs.flatMap CSemantics.Objects.objectLiterals ∧
    bs.mapM (CSemantics.Objects.Object.extent W.names) = some (as.map (Object.extent W.env)) := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons h _ ih =>
      obtain ⟨h₁, h₂⟩ := ih fun a ha => external a (List.mem_cons_of_mem _ ha)
      obtain ⟨x, t, rfl⟩ := external _ List.mem_cons_self
      cases h
      constructor
      · simpa [Object.literals, CSemantics.Objects.objectLiterals] using h₁
      · rw [List.mapM_cons, h₂]; rfl

theorem table_externals {src T τ} (h : table src τ = some T) :
    ∀ a ∈ T.externals, ∃ x t, a = .external x t := by
  simp only [table, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨T, _, rfl⟩ := h
  intro a ha
  simp only [Table.prune, List.mem_append, List.mem_filterMap] at ha
  rcases ha with ⟨⟨x, t⟩, _, h⟩ | ⟨x, _, h⟩ <;> split at h
  · cases h; exact ⟨x, t, rfl⟩
  · cases h
  · obtain ⟨t, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨x, t, rfl⟩
  · cases h

theorem TypedProgram.sound {src p N τ} (h : TypedProgram src p N τ)
    (atom : N.atom = (layout (PTree.empty _)).atom) (n : Nat) :
    (τ = false → evalProgram n src τ = CSemantics.Objects.runProgram n p N) ∧
      ∀ X, behave X n src τ = if τ then CSemantics.Objects.Temp.runHidden X n p N
        else CSemantics.Objects.runLinked X n p N := by
  obtain @⟨T, N', os, ht, hn, env, ho, symbols, stamps, literals, extents, typed, typed'⟩ := h
  have atoms : N'.toComposites = layout N'.env := by
    have := names_atom hn
    rw [atom] at this
    cases N' with
    | mk K => cases K; cases this; rfl
  constructor
  · rintro rfl
    have same := image_same (T := T) typed typed'.length env atoms symbols stamps literals extents
    rw [evalProgram, ht, runProgram_started hn ho, ← image_start same ho typed]
    rfl
  · intro X
    obtain ⟨literals', extents'⟩ := typed'.linkedParts (table_externals ht)
    have same := image_same (T := T) (xs := []) (ys := []) (τ := τ)
      (as := T.objects ++ T.externals) (bs := os ++ CSemantics.Objects.externals p os)
      (by simpa only [List.append_nil] using typed.append typed') rfl env atoms
      (by simpa only [List.append_nil] using symbols) (by simpa only [List.append_nil] using stamps)
      (by rw [List.flatMap_append, List.flatMap_append, literals, literals'])
      (by rw [List.mapM_append, extents, extents', List.map_append]; rfl)
    simp only [List.append_nil] at same
    have start := image_start same ho typed X n
    rw [behave, ht]
    cases τ
    · rw [if_neg (by simp), runLinked_started hn ho, ← start]
      rfl
    · rw [if_pos rfl, runHidden_started hn ho, ← start]
      rfl

theorem lookup_mem {α β} [BEq α] [LawfulBEq α] {l : List (α × β)} {a : α} {b : β}
    (h : l.lookup a = some b) : (a, b) ∈ l := by
  induction l with
  | nil => cases h
  | cons x l ih =>
      obtain ⟨c, d⟩ := x
      rw [List.lookup_cons] at h
      split at h
      · rename_i e; cases h; rw [beq_iff_eq.mp e]; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih h)

theorem nodup_snd {α β} {l : List (α × β)} (h : (l.map Prod.snd).Nodup) {x y : α × β}
    (hx : x ∈ l) (hy : y ∈ l) (e : x.2 = y.2) : x = y := by
  induction l with
  | nil => cases hx
  | cons z l ih =>
      rw [List.map_cons, List.nodup_cons] at h
      rcases List.mem_cons.mp hx with ex | hx <;> rcases List.mem_cons.mp hy with ey | hy
      · exact ex.trans ey.symm
      · exact absurd (List.mem_map_of_mem hy) (e ▸ ex ▸ h.1)
      · exact absurd (List.mem_map_of_mem hx) (e ▸ ey ▸ h.1)
      · exact ih h.2 hx hy

theorem le_foldl_max (l : List (Nat × Ident)) (n : Nat) :
    n ≤ l.foldl (fun n p => max n (Pos.toNat p.2)) n ∧
      ∀ x ∈ l, Pos.toNat x.2 ≤ l.foldl (fun n p => max n (Pos.toNat p.2)) n := by
  induction l generalizing n with
  | nil => exact ⟨Nat.le_refl _, fun _ h => nomatch h⟩
  | cons x l ih =>
      obtain ⟨h₁, h₂⟩ := ih (max n (Pos.toNat x.2))
      refine ⟨Nat.le_trans (Nat.le_max_left ..) h₁, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact Nat.le_trans (Nat.le_max_right ..) h₁
      · exact h₂ y hy

/-- Different tags have different atoms. -/
theorem numbered_distinct (src : List definition) (p : C.program) :
    CSemantics.Objects.Distinct (numbered src p) := by
  unfold numbered
  dsimp only
  split
  · rename_i nodup
    refine ⟨fun {i j} h => ?_, CSemantics.Objects.Distinct.default.atom, rfl, rfl, rfl, rfl, rfl⟩
    have bound := (le_foldl_max (knownTags src p) 0).2
    dsimp only at h
    cases hi : (knownTags src p).lookup i with
    | none =>
      cases hj : (knownTags src p).lookup j with
      | none =>
          rw [hi, hj] at h
          have := congrArg Pos.toNat h
          simp only [Option.getD_none] at this
          rw [Pos.toNat_ofNat2 _ (by omega), Pos.toNat_ofNat2 _ (by omega)] at this
          omega
      | some b =>
          rw [hi, hj] at h
          have := congrArg Pos.toNat h
          simp only [Option.getD_none, Option.getD_some] at this
          rw [Pos.toNat_ofNat2 _ (by omega)] at this
          have := bound _ (lookup_mem hj)
          dsimp only at this
          omega
    | some a =>
      cases hj : (knownTags src p).lookup j with
      | none =>
          rw [hi, hj] at h
          have := congrArg Pos.toNat h
          simp only [Option.getD_none, Option.getD_some] at this
          rw [Pos.toNat_ofNat2 _ (by omega)] at this
          have := bound _ (lookup_mem hi)
          dsimp only at this
          omega
      | some b =>
          rw [hi, hj] at h
          cases (h : a = b)
          exact congrArg Prod.fst (nodup_snd nodup (lookup_mem hi) (lookup_mem hj) rfl)
  · exact .default

theorem numbered_atom (src : List definition) (p : C.program) :
    (numbered src p).atom = (layout (PTree.empty _)).atom := by
  unfold numbered; dsimp only; split <;> rfl

/-- Soundness of the validator. A unit that it accepts has the same exit
    value on both sides, at every budget. -/
theorem validate_sound {src : List definition} {p : C.program} (h : validate src p = true) :
    TypedProgram src p (numbered src p) ∧
      ∀ n, evalProgram n src = CSemantics.Objects.runProgram n p :=
  ⟨validate_typed h, fun n =>
    (((validate_typed h).sound (numbered_atom src p) n).1 rfl).trans
      (CSemantics.Objects.runProgram_atoms (numbered_distinct src p) .default n p)⟩

/-- Soundness for units that call external functions. If these behave like
    `X`, whatever that is, a unit that the validator accepts has the same
    exit value and the same events on both sides, at every budget. -/
theorem validate_behave {src : List definition} {p : C.program} (h : validate src p = true)
    (X : CSemantics.Objects.Model) (n : Nat) :
    behave X n src = CSemantics.Objects.runLinked X n p :=
  (((validate_typed h).sound (numbered_atom src p) n).2 X).trans
    (CSemantics.Objects.runLinked_atoms (numbered_distinct src p) .default X n p)

/-- **Soundness for units with functions that return structures.** Such a
    unit from Elab has the same exit value and the same events on both sides,
    at every budget. -/
theorem validateTemps_behave {src : List definition} {p : C.program}
    (h : validateTemps src p = true) (X : CSemantics.Objects.Model) (n : Nat) :
    behave X n src true = CSemantics.Objects.Temp.runLinked X n p := by
  rw [← CSemantics.Objects.Temp.runLinked_atoms (numbered_distinct src p) .default]
  obtain ⟨N, hn, typed⟩ := validateTemps_typed h
  rw [CSemantics.Objects.Temp.runLinked, hn]
  exact (typed.sound (numbered_atom src p) n).2 X

end LCC.Cparser.ElabProof.Objects
