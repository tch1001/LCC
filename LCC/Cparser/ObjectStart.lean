/-
  Runs of whole units for the semantics of objects. The memory in which
  main starts is related to itself, so `call_sim` applies: the lowered
  form of a unit has the results of the unit at any larger budget. It
  follows that a unit has at most one result.
-/
import LCC.Cparser.ObjectCall
import LCC.Cparser.ObjectProgram

namespace LCC.Cparser.CSemantics.Objects
open Mem (Renaming perm valid_block)
open Scalars (Fits)

/-- A memory is related to itself, and the blocks `bs` to themselves. -/
def Steady (bs : List Block) (m : Mem) : Prop :=
  ∃ w : World, w.left = m ∧ w.right = m ∧ ∀ b ∈ bs, w.maps b b

theorem steady_empty : Steady [] Mem.empty :=
  ⟨⟨fun _ => none, Mem.empty, Mem.empty, .empty,
    Renaming.empty.inject (fun _ _ _ _ _ h => nomatch h) (fun _ _ _ h => nomatch h) (fun _ _ => rfl)
      (fun _ _ _ h => nomatch h) fun _ _ _ _ _ h => nomatch h⟩, rfl, rfl, by simp⟩

variable {bs : List Block} {m m' : Mem}

/-- One world for a memory whose new state on the right is the one on the
    left. -/
theorem Steady.write (h : Steady bs m) {P : Mem → Mem → Prop}
    (hs : ∀ w : World, w.left = m → w.right = m → (∀ b ∈ bs, w.maps b b) →
      ∃ m₂, P m m₂ ∧ Mem.inject w.map m' m₂)
    (hp : ∀ m₂, P m m₂ → m₂ = m') : Steady bs m' := by
  obtain ⟨w, hl, hr, hb⟩ := h
  obtain ⟨m₂, h, hi⟩ := hs w hl hr hb
  cases hp m₂ h
  exact ⟨⟨w.map, m', m', w.ren, hi⟩, rfl, rfl, hb⟩

theorem forall2_bytes {j : Val.Meminj} : ∀ {bytes : List Memval},
    (∀ x ∈ bytes, ∃ n, x = .Byte n) → ListForall2 (memval_inject j) bytes bytes
  | [], _ => .nil
  | x :: xs, h => by
      obtain ⟨n, rfl⟩ := h x (by simp)
      exact .cons (.byte n) (forall2_bytes fun y hy => h y (by simp [hy]))

theorem Steady.storebytes (h : Steady bs m) {b : Block} (hb : b ∈ bs) {o : Int} {xs : List Memval}
    (hx : ∀ x ∈ xs, ∃ n, x = .Byte n) (hs : Mem.storebytes m b o xs = some m') : Steady bs m' := by
  refine h.write (P := fun m m₂ => Mem.storebytes m b o xs = some m₂) (fun w hl hr hw => ?_)
    fun m₂ h => by rw [hs] at h; cases h; rfl
  subst hl
  obtain ⟨m₂, h, hi⟩ := Mem.storebytes_mapped_inject w.inj hs (hw b hb) (forall2_bytes hx)
  rw [Int.add_zero] at h
  exact ⟨m₂, hr ▸ h, hi⟩

theorem Steady.drop (h : Steady bs m) {b : Block} (hb : b ∈ bs) {lo hi : Int} {p : Permission}
    (hs : Mem.drop_perm m b lo hi p = some m') : Steady bs m' := by
  refine h.write (P := fun m m₂ => Mem.drop_perm m b lo hi p = some m₂) (fun w hl hr hw => ?_)
    fun m₂ h => by rw [hs] at h; cases h; rfl
  subst hl
  obtain ⟨m₂, h, hi⟩ := Mem.drop_parallel_inject w.inj hs (hw b hb)
  rw [Int.add_zero, Int.add_zero] at h
  exact ⟨m₂, hr ▸ h, hi⟩

theorem Steady.alloc (h : Steady bs m) (n : Int) :
    Steady ((Mem.alloc m 0 n).2 :: bs) (Mem.alloc m 0 n).1 := by
  obtain ⟨w, rfl, hr, hb⟩ := h
  obtain ⟨u, hu, h₁, h₂, h₃⟩ := alloc_sim w 0 (Int.le_refl n)
  rw [hr] at h₂ h₃
  refine ⟨u, h₁.symm, h₂.symm, fun b hb' => ?_⟩
  rcases List.mem_cons.mp hb' with rfl | hb'
  · exact h₃
  · exact (hb b hb').mono hu

theorem Steady.subset (h : Steady bs m) {cs : List Block} (hs : ∀ b ∈ cs, b ∈ bs) : Steady cs m :=
  let ⟨w, hl, hr, hb⟩ := h
  ⟨w, hl, hr, fun b h => hb b (hs b h)⟩

theorem reserve_steady : ∀ (ns : List Int) {bs cs : List Block} {m m' : Mem}, Steady bs m →
    reserve ns m = some (cs, m') → Steady (cs ++ bs) m'
  | [], bs, cs, m, m', h, hr => by cases hr; exact h
  | n :: ns, bs, cs, m, m', h, hr => by
      simp only [reserve] at hr
      obtain ⟨m₁, h₁, hr⟩ := Option.bind_eq_some_iff.mp hr
      obtain ⟨⟨cs', m₂⟩, h₂, hr⟩ := Option.bind_eq_some_iff.mp hr
      cases hr
      have h := (h.alloc n).storebytes (by simp)
        (fun x hx => ⟨_, List.eq_of_mem_replicate hx⟩) h₁
      exact (reserve_steady ns h h₂).subset fun b hb => by
        simp only [List.cons_append, List.mem_cons, List.mem_append] at hb ⊢
        rcases hb with rfl | hb | hb
        · exact .inr (.inl rfl)
        · exact .inl hb
        · exact .inr (.inr hb)

theorem protect_steady : ∀ (xs : List (Block × (Int × Permission))) {m m' : Mem}, Steady bs m →
    (∀ x ∈ xs, x.1 ∈ bs) → protect xs m = some m' → Steady bs m'
  | [], m, m', h, _, hr => by cases hr; exact h
  | (b, (n, p)) :: xs, m, m', h, hx, hr => by
      simp only [protect] at hr
      obtain ⟨m₁, h₁, hr⟩ := Option.bind_eq_some_iff.mp hr
      exact protect_steady xs (h.drop (hx (b, (n, p)) (by simp)) h₁) (fun x h => hx x (by simp [h])) hr

/-! ## Initializers -/

theorem layout_self {Λ : Layout} {w : World} (hs : ∀ i b, Λ.symbol i = some b → w.maps b b)
    (hl : ∀ c b, Λ.literal c = some b → w.maps b b) : LayoutRel w Λ Λ :=
  ⟨fun i b h => ⟨b, h, hs i b h⟩, fun c b h => ⟨b, h, hl c b h⟩⟩

theorem setUp_steady {N : Names} {Λ : Layout} (hs : ∀ i b, Λ.symbol i = some b → b ∈ bs)
    (hl : ∀ c b, Λ.literal c = some b → b ∈ bs) : ∀ (os : List Object) {m m' : Mem},
    Steady bs m → setUp N Λ os m = some m' → Steady bs m'
  | [], m, m', h, hr => by cases hr; exact h
  | .function _ :: os, m, m', h, hr | .external .. :: os, m, m', h, hr => by
      simp only [setUp] at hr
      exact setUp_steady hs hl os h hr
  | .variable x t none :: os, m, m', h, hr => by
      simp only [setUp] at hr
      exact setUp_steady hs hl os h hr
  | .variable x t (some i) :: os, m, m', h, hr => by
      simp only [setUp] at hr
      obtain ⟨es, _, hr⟩ := Option.bind_eq_some_iff.mp hr
      obtain ⟨⟨_, m₁, X⟩, he, hr⟩ := Option.bind_eq_some_iff.mp hr
      refine setUp_steady hs hl os ?_ hr
      obtain ⟨w, rfl, hr', hb⟩ := h
      have hΓ : CtxRel w ⟨N, Λ, fun _ _ _ _ => none, []⟩ ⟨N, Λ, fun _ _ _ _ => none, []⟩ :=
        ⟨rfl, layout_self (fun i b h => hb b (hs i b h)) (fun c b h => hb b (hl c b h)),
          fun _ _ _ _ _ _ _ _ _ => .none, .nil⟩
      obtain ⟨⟨_, m₂, Y⟩, he', u, hu, h₁, h₂, _⟩ := perform_sim es w hΓ _ he
      rw [hr', he] at he'
      cases he'
      exact ⟨u, h₁.symm, h₂.symm, fun b h => (hb b h).mono hu⟩

theorem foldlM_steady : ∀ (xs : List (Block × List Memval)) {m m' : Mem}, Steady bs m →
    (∀ x ∈ xs, x.1 ∈ bs ∧ ∀ y ∈ x.2, ∃ n, y = .Byte n) →
    xs.foldlM (fun m x => Mem.storebytes m x.1 0 x.2) m = some m' → Steady bs m'
  | [], m, m', h, _, hr => by cases hr; exact h
  | x :: xs, m, m', h, hx, hr => by
      simp only [List.foldlM_cons] at hr
      obtain ⟨m₁, h₁, hr⟩ := Option.bind_eq_some_iff.mp hr
      exact foldlM_steady xs (h.storebytes (hx x (by simp)).1 (hx x (by simp)).2 h₁)
        (fun y hy => hx y (by simp [hy])) hr

theorem lookup_zip {α β} [BEq α] [LawfulBEq α] : ∀ {xs : List α} {ys : List β} {x : α} {y : β},
    (xs.zip ys).lookup x = some y → y ∈ ys
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: xs, b :: ys, x, y, h => by
      simp only [List.zip_cons_cons, List.lookup_cons] at h
      split at h
      · cases h; simp
      · exact List.mem_cons_of_mem _ (lookup_zip h)

theorem mapM_some {α β} {f : α → Option β} : ∀ {xs : List α} {ys : List β},
    xs.mapM f = some ys → ∀ y ∈ ys, ∃ x ∈ xs, f x = some y
  | [], _, h => by cases h; simp
  | x :: xs, _, h => by
      simp only [List.mapM_cons] at h
      obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨ys, hys, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨x, by simp, hy⟩
      · obtain ⟨a, ha, h⟩ := mapM_some hys z hz
        exact ⟨a, by simp [ha], h⟩

/-- The start memory, with the blocks of all names and literals. -/
theorem place_steady {N : Names} {os : List Object} {gs : List Block} {Λ : Layout} {m : Mem}
    (h : place N os = some (gs, Λ, m)) : ∃ bs, Steady bs m ∧ (∀ b ∈ gs, b ∈ bs) ∧
      (∀ i b, Λ.symbol i = some b → b ∈ bs) ∧ ∀ c b, Λ.literal c = some b → b ∈ bs := by
  simp only [place] at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ts, hts, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ps, hps, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨bs, m₁⟩, hr, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨m₂, hl, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨m₃, hs, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨m₄, hp, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  have hsym : ∀ i b, ((os.map Object.stamp).zip (bs.take os.length)).lookup i = some b → b ∈ bs :=
    fun i b h => List.mem_of_mem_take (lookup_zip h)
  have hlit : ∀ c b, (((os.flatMap objectLiterals).eraseDups).zip (bs.drop os.length)).lookup c =
      some b → b ∈ bs := fun c b h => List.mem_of_mem_drop (lookup_zip h)
  have h₁ : Steady bs m₁ :=
    (reserve_steady _ steady_empty hr).subset fun b h => by simpa using h
  have h₂ : Steady bs m₂ := by
    refine foldlM_steady _ h₁ (fun x hx => ?_) hl
    have hx := List.of_mem_zip hx
    refine ⟨List.mem_of_mem_drop hx.1, fun y hy => ?_⟩
    obtain ⟨c, _, hc⟩ := mapM_some hts _ hx.2
    cases c <;> try contradiction
    rw [← Option.some.inj hc] at hy
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hy
    rcases hy with ⟨a, _, rfl⟩ | rfl <;> exact ⟨_, rfl⟩
  have h₃ : Steady bs m₃ := setUp_steady hsym hlit _ h₂ hs
  refine ⟨bs, protect_steady _ h₃ (fun x hx => ?_) hp, fun b h => List.mem_of_mem_take h, hsym, hlit⟩
  rcases List.mem_append.mp hx with hx | hx
  · exact List.mem_of_mem_take (List.of_mem_zip hx).1
  · exact List.mem_of_mem_drop (List.of_mem_zip hx).1

/-! ## Units -/

theorem functionAt_mem {gs : List Block} {os : List Object} {b : Block} {f : C.fundef}
    (h : functionAt (gs.zip os) b = some f) : b ∈ gs := by
  unfold functionAt at h
  split at h
  · rename_i g he
    clear h
    induction gs generalizing os with
    | nil => simp at he
    | cons c gs ih =>
      cases os with
      | nil => simp at he
      | cons o os =>
        simp only [List.zip_cons_cons, List.lookup_cons] at he
        split at he
        · rename_i hc; rw [beq_iff_eq] at hc; simp [hc]
        · exact List.mem_cons_of_mem _ (ih he)
  · contradiction

/-- The functions of a unit in their lowered form. -/
def Image.lowered (I : Image) : Image := { I with code := fun b => (I.code b).map (lower I.names) }

/-- The start of a unit is related to the start of its lowered form. -/
theorem image_start {p : C.program} {N : Names} {I : Image} (h : image p N = some I) :
    ∃ w : World, w.left = I.mem ∧ w.right = I.mem ∧ LayoutRel w I.layout I.layout ∧
      CodeRel I.names w I.code I.lowered.code := by
  simp only [image] at h
  obtain ⟨N', _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨os, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨gs, Λ, m⟩, hp, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  obtain ⟨bs, ⟨w, hl, hr, hb⟩, hg, hs, hc⟩ := place_steady hp
  refine ⟨w, hl, hr, layout_self (fun i b h => hb b (hs i b h)) (fun c b h => hb b (hc c b h)),
    fun b f hf => ⟨b, hb b (hg b (functionAt_mem hf)), ?_⟩⟩
  change (functionAt (gs.zip os) b).map _ = _
  rw [show functionAt (gs.zip os) b = some f from hf]; rfl

theorem runMain_iff {n : Nat} {I : Image} {f : C.fundef} {r : Int32} :
    runMain n I f = some r ↔
      ∃ m X, runFun I.names I.layout (call I.names I.layout I.code n) n f [] I.mem =
        some (.Vint r, m, X) := by
  unfold runMain
  constructor
  · intro h
    obtain ⟨⟨v, m, X⟩, h, hr⟩ := Option.bind_eq_some_iff.mp h
    cases v <;> cases hr
    exact ⟨m, X, h⟩
  · rintro ⟨m, X, h⟩
    rw [h]; rfl

/-- A lowered unit has the results of the unit, at any larger budget. -/
theorem runMain_lowered {p : C.program} {N : Names} {I : Image} (hI : image p N = some I)
    {n n' : Nat} (hn : n ≤ n') {f : C.fundef} {r : Int32} (h : runMain n I f = some r) :
    runMain n' I.lowered (lower I.names f) = some r := by
  obtain ⟨m, X, h⟩ := runMain_iff.mp h
  obtain ⟨w, hl, hr, hΛ, hc⟩ := image_start hI
  obtain ⟨⟨v, m', X'⟩, h', u, _, _, _, _, hv⟩ :=
    runFun_sim (N := I.names) (call_sim hc hΛ hn) hΛ hn (vs := []) (vs' := []) .nil _ (hl ▸ h)
  rw [hr] at h'
  cases hv
  exact runMain_iff.mpr ⟨m', X', h'⟩

theorem runProgram_iff {n : Nat} {p : C.program} {N : Names} {r : Int32} :
    runProgram n p N = some r ↔
      ∃ I f, image p N = some I ∧ mains p = [f] ∧ runMain n I f = some r := by
  unfold runProgram
  constructor
  · intro h
    obtain ⟨I, hI, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · rename_i f hf; exact ⟨I, f, hI, hf, h⟩
    · contradiction
  · rintro ⟨I, f, hI, hf, h⟩
    rw [hI, hf]; exact h

/-- Two runs of a unit have the same result, whatever their budgets. -/
theorem runProgram_unique {n n' : Nat} {p : C.program} {N : Names} {r r' : Int32}
    (h : runProgram n p N = some r) (h' : runProgram n' p N = some r') : r = r' := by
  obtain ⟨I, f, hI, hf, h⟩ := runProgram_iff.mp h
  obtain ⟨I', f', hI', hf', h'⟩ := runProgram_iff.mp h'
  rw [hI] at hI'; cases hI'
  rw [hf] at hf'; cases hf'
  have h := runMain_lowered hI (Nat.le_max_left n n') h
  have h' := runMain_lowered hI (Nat.le_max_right n n') h'
  rw [h] at h'
  exact Option.some.inj h'

theorem Returns.unique {p : C.program} {N : Names} {r r' : Int32} (h : Returns p r N)
    (h' : Returns p r' N) : r = r' :=
  let ⟨_, h⟩ := h
  let ⟨_, h'⟩ := h'
  runProgram_unique h h'

end LCC.Cparser.CSemantics.Objects
