/-
  Soundness of the validator for units with objects in memory: the parsed
  source and the checked tree from Elab have the same exit value at every
  budget.
-/
import LCC.Cparser.ElabObjectFunProof
import LCC.Cparser.ObjectAtomsRun

namespace LCC.Cparser.ElabProof.Objects

open CSemantics.Objects (Out Names Layout Oracle reserve protect bytes)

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
      setUp ⟨W.env, symbol, literal, fun _ _ _ _ => none, []⟩ as m := by
  have A := P.active (φ := fun _ _ _ _ => none) (E := []) (E' := []) rfl List.nodup_nil
  have same : W.enter [] [] = W := by
    obtain ⟨N, ce, ⟨_, _⟩⟩ := W
    cases slots; rfl
  simp only [List.map_nil, same] at A
  induction h generalizing m with
  | nil => rfl
  | cons h _ ih =>
      have ih := ih fun a ha => found a (List.mem_cons_of_mem _ ha)
      have found := found _ List.mem_cons_self
      cases h with
      | function => exact ih m
      | zero => exact ih m
      | @«variable» s t c i ρ id ty i' hr hi =>
          obtain ⟨b, hb⟩ := found
          have hb : symbol s = some b := hb
          have at_ : CSemantics.Objects.Ctx.find ⟨W.names, Λ, fun _ _ _ _ => none, []⟩ id.stamp =
              some b := (A.find hr).trans hb
          have key := hi.perform A.toLinked at_ m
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
    functionAt (gs.zip as) b = none ∧ CSemantics.Objects.functionAt (gs.zip bs) b = none ∨
      ∃ d f, functionAt (gs.zip as) b = some d ∧
        CSemantics.Objects.functionAt (gs.zip bs) b = some f ∧ TypedFunction W d f := by
  unfold functionAt CSemantics.Objects.functionAt
  rcases h.lookup gs b with ⟨h, h'⟩ | ⟨x, y, h, h', typed⟩
  · rw [h, h']; exact .inl ⟨rfl, rfl⟩
  · rw [h, h']
    cases typed with
    | function typed => exact .inr ⟨_, _, rfl, rfl, typed⟩
    | zero | «variable» => exact .inl ⟨rfl, rfl⟩

/-- The functions of a unit are among its definitions. -/
def bodies (os : List CSemantics.Objects.Object) : List C.fundef := os.filterMap fun
  | .function f => some f
  | _ => none

theorem functions_objects {p os} (h : CSemantics.Objects.objects p = some os) :
    CSemantics.Objects.functions p = bodies os := by
  induction p generalizing os with
  | nil => cases h; rfl
  | cons g p ih =>
      obtain ⟨g, l⟩ := g
      rw [CSemantics.Objects.functions, List.filterMap_cons]
      change _ = _ at h
      unfold CSemantics.Objects.objects at h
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
      | zero | «variable» => exact ih
      | @function d f h =>
          have name : f.fd_name.name = d.name := by obtain ⟨_, h, _⟩ := h; exact h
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
theorem placed_symbol {xs : List Symbol} {ks : List Nat} {gs : List Block}
    (h₁ : xs.length = ks.length) (h₂ : gs.length = ks.length) (distinct : ks.Nodup) {s k}
    (h : (xs.zip ks).lookup s = some k ∨
      (xs.zip ks).lookup s = none ∧ k ∉ (xs.zip ks).map Prod.snd) :
    (ks.zip gs).lookup k = (xs.zip gs).lookup s := by
  rcases h with h | ⟨h, out⟩
  · obtain ⟨g, h₁, h₂⟩ := lookup_paired h₁ h₂ distinct h
    rw [h₁, h₂]
  · rw [List.map_snd_zip (by omega)] at out
    rw [lookup_absent, lookup_absent]
    · rw [List.map_fst_zip (by omega)]
      intro hs
      obtain ⟨b, hb⟩ := lookup_of_mem (by omega : xs.length ≤ ks.length) hs
      rw [hb] at h
      cases h
    · rw [List.map_fst_zip (by omega)]
      exact out

/-- The two sides place a unit alike. -/
inductive SameImage (W : World) :
    Option Image → Option CSemantics.Objects.Image → Prop where
  | none : SameImage W none none
  | some {I J} : W.names = J.names → W.env = I.env → Placed W I.symbol I.literal J.layout →
      (∀ b, I.code b = Option.none ∧ J.code b = Option.none ∨
        ∃ d f, I.code b = Option.some d ∧ J.code b = Option.some f ∧ TypedFunction W d f) →
      I.mem = J.mem → SameImage W (some I) (some J)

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
        obtain ⟨_, _, h₁⟩ := h₁
        split at h₁ <;> cases h₁
        rfl
      · cases h₁
      · cases h₁; rfl

theorem image_same {src p N T} (h : TypedProgram src p N) (atom : N.atom = (layout (PTree.empty _)).atom)
    (ht : table src = some T) : ∃ W os, CSemantics.Objects.objects p = some os ∧
      TypedObjects W T.objects os ∧ SameImage W T.image (CSemantics.Objects.image p N) := by
  obtain @⟨T', N', os, ht', hn, env, ho, symbols, stamps, literals, extents, typed⟩ := h
  cases ht.symm.trans ht'
  refine ⟨_, os, ho, typed, ?_⟩
  have len := typed.length
  rw [CSemantics.Objects.image, hn, ho]
  simp only [bind, Option.bind_some]
  rw [CSemantics.Objects.place, Table.image, env, extents, ← literals]
  simp only [symbols, stamps, bind, pure, Option.bind_some, Option.bind_assoc, guard, if_true, ← len]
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
  have size : (gs.take T.objects.length).length = T.objects.length := by
    have := reserve_length placed
    simp only [List.length_append, List.length_map] at this
    rw [List.length_take]
    omega
  have layout : N'.toComposites = layout N'.env := by
    have := names_atom hn
    rw [atom] at this
    cases N' with
    | mk K => cases K; cases this; rfl
  have P : Placed ⟨N', N'.env, ⟨[], (T.objects.map Object.symbol).zip
      (os.map CSemantics.Objects.Object.stamp)⟩⟩
      (fun s => ((T.objects.map Object.symbol).zip (gs.take T.objects.length)).lookup s)
      (fun c => ((T.objects.flatMap (Object.literals N'.env)).eraseDups.zip
        (gs.drop T.objects.length)).lookup c)
      ⟨fun i => ((os.map CSemantics.Objects.Object.stamp).zip (gs.take T.objects.length)).lookup i,
        fun c => ((T.objects.flatMap (Object.literals N'.env)).eraseDups.zip
          (gs.drop T.objects.length)).lookup c⟩ :=
    ⟨layout, rfl, placed_symbol (by simp [len]) (by rw [size, List.length_map, len]) stamps⟩
  have found : ∀ a ∈ T.objects, ∃ b, ((T.objects.map Object.symbol).zip
      (gs.take T.objects.length)).lookup a.symbol = some b := fun a ha =>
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

theorem TypedProgram.sound {src p N} (h : TypedProgram src p N)
    (atom : N.atom = (layout (PTree.empty _)).atom) (n : Nat) :
    evalProgram n src = CSemantics.Objects.runProgram n p N := by
  obtain ⟨T, ht⟩ : ∃ T, table src = some T := by obtain ⟨ht, _⟩ := h; exact ⟨_, ht⟩
  obtain ⟨W, os, ho, typed, same⟩ := image_same h atom ht
  rw [evalProgram, ht, CSemantics.Objects.runProgram]
  simp only [bind, Option.bind_some, CSemantics.Objects.mains, functions_objects ho]
  generalize T.image = x at same ⊢
  generalize CSemantics.Objects.image p N = y at same ⊢
  cases same with
  | none => rfl
  | @some I J names env P code mem =>
      simp only [Option.bind_some]
      rcases typed.mains "main" with ⟨h₁, h₂⟩ | ⟨d, f, h₁, h₂, h⟩ | ⟨_, _, _, _, _, _, h₁, h₂⟩
      · rw [h₁, h₂]
      · rw [h₁, h₂]
        dsimp only
        rw [CSemantics.Objects.runMain, ← names, ← mem, call_eq P code, h.run P, env]
        rfl
      · rw [h₁, h₂]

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
    refine ⟨fun {i j} h => ?_, CSemantics.Objects.Distinct.default.atom, rfl, rfl, rfl⟩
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

/-- Soundness of the validator. A unit that it accepts has the same exit
    value on both sides, at every budget. -/
theorem validate_sound {src : List definition} {p : C.program} (h : validate src p = true) :
    TypedProgram src p (numbered src p) ∧
      ∀ n, evalProgram n src = CSemantics.Objects.runProgram n p :=
  ⟨validate_typed h, fun n => by
    have atom : (numbered src p).atom = (layout (PTree.empty _)).atom := by
      unfold numbered; dsimp only; split <;> rfl
    rw [(validate_typed h).sound atom n]
    exact CSemantics.Objects.runProgram_atoms (numbered_distinct src p) .default n p⟩

end LCC.Cparser.ElabProof.Objects
