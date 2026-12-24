/- Separation assertions on ARM memory (common/Separation.v). The assertion
   algebra and byte ranges come from LCC.Separation. Stored values, the
   memory injection and the global environment are the ARM ones. -/
import LCC.ARM.Injection
import LCC.ARM.AsmSemantics
import LCC.Common.Separation

namespace LCC.ARM.Separation

open LCC.Separation

scoped infixr:60 " ** " => sepconj
scoped notation:25 m " ⊨ " P => Massert.m_pred P m

variable {cfg : Config} {m m' m₁ m₁' m₂ m₂' : Mem} {b b₁ b₂ : Block} {c : MemoryChunk}
  {ofs lo hi d sz₁ sz₂ : Int} {v : Val} {j j' : Meminj} {P Q R : Massert}
  {spec spec' : Val → Prop}

theorem replace (h : m ⊨ P ** R) (q : m ⊨ Q) (f : ∀ b ofs, Q.m_footprint b ofs → P.m_footprint b ofs) :
    m ⊨ Q ** R :=
  ⟨q, h.2.1, fun b ofs x => h.2.2 b ofs (f b ofs x)⟩

theorem _root_.LCC.ARM.Memory.load_range (ld : Memory.load cfg c m b ofs = some v) :
    Mem.range_perm m b ofs (ofs + size_chunk c) .Cur .Readable ∧ cfg.target.align_chunk c ∣ ofs := by
  unfold Memory.load at ld
  split at ld <;> try contradiction
  obtain ⟨l, ld, _⟩ := Option.map_eq_some_iff.mp ld
  exact ⟨Mem.loadbytes_range_perm _ _ _ _ _ ld, ‹_›⟩

theorem _root_.LCC.ARM.Memory.load_exists (cfg : Config) (c : MemoryChunk)
    (h : Mem.range_perm m b ofs (ofs + size_chunk c) .Cur .Readable)
    (a : cfg.target.align_chunk c ∣ ofs) : ∃ v, Memory.load cfg c m b ofs = some v := by
  obtain ⟨l, ld⟩ := Mem.range_perm_loadbytes _ _ _ _ h
  exact ⟨_, by rw [Memory.load, if_pos a, ld]; rfl⟩

theorem _root_.LCC.ARM.Memory.load_unchanged_on {S : Block → Int → Prop}
    (u : Mem.unchanged_on S m m') (p : ∀ i, ofs ≤ i → i < ofs + size_chunk c → S b i)
    (ld : Memory.load cfg c m b ofs = some v) : Memory.load cfg c m' b ofs = some v := by
  have r := (Memory.load_range ld).1
  have hv := Mem.perm_valid_block _ _ _ _ _ (r ofs (by have := size_chunk_pos c; omega))
  unfold Memory.load at ld ⊢
  rw [Mem.loadbytes_unchanged_on_1 u hv p]
  exact ld

theorem _root_.LCC.ARM.Memory.store_unchanged_on {S : Block → Int → Prop}
    (st : Memory.store cfg c m b ofs v = some m')
    (out : ∀ i, ofs ≤ i → i < ofs + size_chunk c → ¬ S b i) : Mem.unchanged_on S m m' := by
  unfold Memory.store at st
  split at st <;> try contradiction
  apply Mem.storebytes_unchanged_on S st
  rw [Target.encode_val_length, ← size_chunk_conv]
  exact out

/-- A freeable, aligned cell below 2^32 whose loaded value satisfies spec. -/
def contains (cfg : Config) (c : MemoryChunk) (b : Block) (ofs : Int) (spec : Val → Prop) :
    Massert where
  m_pred m := 0 ≤ ofs ∧ ofs + size_chunk c ≤ I32.modulus ∧
    Mem.range_perm m b ofs (ofs + size_chunk c) .Cur .Freeable ∧
    ∃ v, Memory.load cfg c m b ofs = some v ∧ spec v
  m_footprint b' ofs' := b' = b ∧ ofs ≤ ofs' ∧ ofs' < ofs + size_chunk c
  m_invar m m' h u := by
    obtain ⟨lo, hi, r, v, ld, s⟩ := h
    exact ⟨lo, hi, fun i h => Mem.perm_unchanged_on u ⟨rfl, h.1, h.2⟩ (r i h), v,
      Memory.load_unchanged_on u (fun i l h => ⟨rfl, l, h⟩) ld, s⟩
  m_valid m b' ofs' h f := by
    rw [f.1]
    exact Mem.perm_valid_block _ _ _ _ _ (h.2.2.1 ofs' f.2)

abbrev hasvalue (cfg : Config) (c : MemoryChunk) (b : Block) (ofs : Int) (v : Val) : Massert :=
  contains cfg c b ofs (· = v)

theorem contains_unsigned (h : m ⊨ contains cfg c b ofs spec) :
    I32.unsigned (I32.repr ofs) = ofs := by
  have := size_chunk_pos c
  exact I32.unsigned_repr _ h.1 (by have := h.2.1; unfold I32.max_unsigned I32.modulus at *; omega)

theorem loadv_rule (h : m ⊨ contains cfg c b ofs spec) :
    ∃ v, Memory.loadv cfg c m (.Vptr b (I32.repr ofs)) = some v ∧ spec v := by
  rw [Memory.loadv, contains_unsigned h]
  exact h.2.2.2

theorem store_rule (h : m ⊨ contains cfg c b ofs spec' ** P) (s : spec (Val.load_result c v)) :
    ∃ m', Memory.store cfg c m b ofs v = some m' ∧ (m' ⊨ contains cfg c b ofs spec ** P) := by
  obtain ⟨⟨lo, hi, r, w, ld, _⟩, p, ds⟩ := h
  obtain ⟨m', st⟩ := Memory.store_exists cfg c m b ofs v
    (fun i h => Mem.perm_implies _ _ _ _ _ _ (r i h) (.perm_F_any _)) (Memory.load_range ld).2
  refine ⟨m', st, ⟨lo, hi, ?_, _, Memory.load_store_same st, s⟩, ?_, ds⟩
  · intro i h
    have := r i h
    simpa only [Mem.perm, Memory.store_access st] using this
  · exact P.m_invar _ _ p (Memory.store_unchanged_on st fun i l h f => ds b i ⟨rfl, l, h⟩ f)

theorem storev_rule (h : m ⊨ contains cfg c b ofs spec' ** P) (s : spec (Val.load_result c v)) :
    ∃ m', Memory.storev cfg c m (.Vptr b (I32.repr ofs)) v = some m' ∧
      (m' ⊨ contains cfg c b ofs spec ** P) := by
  rw [Memory.storev, contains_unsigned h.1]
  exact store_rule h s

theorem range_contains (h : m ⊨ range b ofs (ofs + size_chunk c) ** P)
    (a : cfg.target.align_chunk c ∣ ofs) (top : ofs + size_chunk c ≤ I32.modulus) :
    m ⊨ contains cfg c b ofs (fun _ => True) ** P := by
  obtain ⟨r, p, ds⟩ := h
  obtain ⟨v, ld⟩ := Memory.load_exists cfg c (fun i h => r.2.2 i .Cur .Readable h.1 h.2) a
  exact ⟨⟨r.1, top, fun i h => r.2.2 i _ _ h.1 h.2, v, ld, trivial⟩, p, ds⟩

theorem contains_range (h : m ⊨ contains cfg c b ofs spec) :
    Mem.range_perm m b ofs (ofs + size_chunk c) .Cur .Freeable := h.2.2.1

theorem contains_imp (h : ∀ v, spec v → spec' v) :
    massert_imp (contains cfg c b ofs spec) (contains cfg c b ofs spec') :=
  ⟨fun _ ⟨l, u, r, v, ld, s⟩ => ⟨l, u, r, v, ld, h v s⟩, fun _ _ h => h⟩

/-- Image of the source memory. The footprint is that of LCC.Separation. -/
def minjection (j : Meminj) (m₀ : Mem) : Massert where
  m_pred m := Inject j m₀ m
  m_footprint := (LCC.Separation.minjection j m₀).m_footprint
  m_invar m m' h u := by
    refine ⟨(LCC.Separation.minjection j (blank m₀)).m_invar m m' h.shape u, ?_, h.representable⟩
    intro b ofs b' d map p
    have e := u.unchanged_on_contents b' (ofs + d)
      ⟨b, d, map, by
        rw [Int.add_sub_cancel]
        exact Mem.perm_implies _ _ _ _ _ _ (Mem.perm_cur_max _ _ _ _ p) (.perm_any_N _)⟩
      (h.perm map p)
    have := h.contents b ofs b' d map p
    simpa only [cell, e] using this
  m_valid m b ofs h f := (LCC.Separation.minjection j (blank m₀)).m_valid m b ofs h.shape f

theorem storev_parallel_rule {a a' v v' : Val} (h : m₂ ⊨ minjection j m₁ ** P)
    (st : Memory.storev cfg c m₁ a v = some m₁') (ha : Val.inject j a a') (hv : Val.inject j v v') :
    ∃ m₂', Memory.storev cfg c m₂ a' v' = some m₂' ∧ (m₂' ⊨ minjection j m₁' ** P) := by
  obtain ⟨m₂', st', i⟩ := h.1.storev st ha hv
  refine ⟨m₂', st', i, ?_, ?_⟩
  · cases ha <;> try contradiction
    next b o b' o' d map shift =>
    apply P.m_invar _ _ h.2.1
    apply Memory.store_unchanged_on (cfg := cfg) (c := c) (v := v') st'
    intro x lo hi f
    apply h.2.2 b' x _ f
    have r := Memory.store_range st
    have n : ∀ i, I32.unsigned o ≤ i → i < I32.unsigned o + size_chunk c →
        Mem.perm m₁ b i .Max .Nonempty := fun i lo hi =>
      Mem.perm_implies _ _ _ _ _ _ (Mem.perm_cur_max _ _ _ _ (r i ⟨lo, hi⟩)) (.perm_any_N _)
    have e := h.1.address map o (.inl (n _ (Int.le_refl _) (by have := size_chunk_pos c; omega)))
    rw [shift, e] at lo hi
    exact ⟨b, d, map, n _ (by omega) (by omega)⟩
  · intro x ofs f
    apply h.2.2 x ofs
    obtain ⟨b₀, d₀, map, p⟩ := f
    refine ⟨b₀, d₀, map, ?_⟩
    have acc : m₁'.mem_access = m₁.mem_access := by
      cases a <;> try contradiction
      exact Memory.store_access st
    simpa only [Mem.perm, acc] using p

private theorem alloc_blank (a : Mem.alloc m lo hi = (m', b)) :
    ∃ x, Mem.alloc (blank m) lo hi = (x, b) ∧ x.mem_access = m'.mem_access ∧
      x.nextblock = m'.nextblock := by
  cases a
  exact ⟨_, rfl, rfl, rfl⟩

theorem alloc_parallel_rule (h : m₂ ⊨ minjection j m₁ ** P)
    (a₁ : Mem.alloc m₁ 0 sz₁ = (m₁', b₁)) (a₂ : Mem.alloc m₂ 0 sz₂ = (m₂', b₂))
    (al : (8 : Int) ∣ d) (hlo : lo = d) (hhi : hi = d + max 0 sz₁)
    (sz : 0 ≤ sz₂ ∧ sz₂ ≤ I32.max_unsigned) (hd : 0 ≤ d) (top : hi ≤ sz₂) :
    ∃ j', (m₂' ⊨ range b₂ 0 lo ** range b₂ hi sz₂ ** minjection j' m₁' ** P) ∧
      inject_incr j j' ∧ inject_separated j j' m₁ m₂ ∧ j' b₁ = some (b₂, d) ∧
      ∀ b, b ≠ b₁ → j' b = j b := by
  obtain ⟨x, ax, acc, nxt⟩ := alloc_blank a₁
  obtain ⟨j', s, up, new, same⟩ := LCC.Separation.alloc_parallel_rule
    (replace (P := minjection j m₁) (Q := LCC.Separation.minjection j (blank m₁)) h h.1.shape
      fun _ _ f => f) ax a₂ al hlo hhi
    ⟨sz.1, Int.le_trans sz.2 (by decide)⟩ hd top
  have fresh₁ := Mem.fresh_block_alloc _ _ _ _ _ a₁
  have fresh₂ := Mem.fresh_block_alloc _ _ _ _ _ a₂
  have foot : ∀ b ofs, (minjection j' m₁').m_footprint b ofs →
      (LCC.Separation.minjection j' x).m_footprint b ofs := by
    rintro b ofs ⟨b₀, d₀, map, p⟩
    exact ⟨b₀, d₀, map, by simpa only [Mem.perm, acc] using p⟩
  have inj : Inject j' m₁' m₂' := by
    refine ⟨shape_congr s.2.1.2.1.1 acc.symm nxt.symm rfl rfl, ?_, ?_⟩
    · intro b ofs b' d' map p
      by_cases e : b = b₁
      · subst e
        have z : cell m₁' b ofs = .Undef := by
          rw [cell, Mem.alloc_contents _ _ _ _ _ a₁, Mem.alloc_result _ _ _ _ _ a₁, PMap.gss]
          rfl
        rw [z]; exact .undef _
      · rw [same b e] at map
        have p := Mem.perm_alloc_4 _ _ _ _ _ a₁ _ _ _ _ p e
        have ne' : b' ≠ b₂ := by
          rintro rfl
          exact fresh₂ (h.1.valid map).2
        have := (h.1.contents b ofs b' d' map p).incr up
        rw [Mem.alloc_result _ _ _ _ _ a₁] at e
        rw [Mem.alloc_result _ _ _ _ _ a₂] at ne'
        simpa only [cell, Mem.alloc_contents _ _ _ _ _ a₁, Mem.alloc_contents _ _ _ _ _ a₂,
          PMap.gso _ _ _ _ e, PMap.gso _ _ _ _ ne'] using this
    · intro b b' d' o map p
      by_cases e : b = b₁
      · subst e
        rw [new] at map; cases map
        have q := p.imp (Mem.perm_alloc_3 _ _ _ _ _ a₁ _ _ _) (Mem.perm_alloc_3 _ _ _ _ _ a₁ _ _ _)
        have u := I32.unsigned_range o
        omega
      · rw [same b e] at map
        exact h.1.representable b b' d' o map
          (p.imp (Mem.perm_alloc_4 _ _ _ _ _ a₁ _ _ _ _ · e) (Mem.perm_alloc_4 _ _ _ _ _ a₁ _ _ _ _ · e))
  refine ⟨j', ⟨s.1, ⟨s.2.1.1, replace s.2.1.2.1 inj foot, ?_⟩, ?_⟩, up, ?_, new, same⟩
  · intro b ofs f g
    exact s.2.1.2.2 b ofs f (g.imp (foot b ofs) id)
  · intro b ofs f g
    exact s.2.2 b ofs f (g.imp id (Or.imp (foot b ofs) id))
  · intro b b' d' n map
    by_cases e : b = b₁
    · subst e
      rw [new] at map; cases map
      exact ⟨fresh₁, fresh₂⟩
    · rw [same b e, n] at map; contradiction

theorem free_parallel_rule
    (h : m₂ ⊨ range b₂ 0 lo ** range b₂ hi sz₂ ** minjection j m₁ ** P)
    (f₁ : Mem.free m₁ b₁ 0 sz₁ = some m₁') (map : j b₁ = some (b₂, d))
    (hlo : lo = d) (hhi : hi = d + max 0 sz₁) :
    ∃ m₂', Mem.free m₂ b₂ 0 sz₂ = some m₂' ∧ (m₂' ⊨ minjection j m₁' ** P) := by
  have left := h.2.1.2.1.1.free_left f₁
  have e := Mem.free_result _ _ _ _ _ f₁
  have fx : Mem.free (blank m₁) b₁ 0 sz₁ = some (Mem.unchecked_free (blank m₁) b₁ 0 sz₁) :=
    if_pos (Mem.free_range_perm _ _ _ _ _ f₁)
  obtain ⟨m₂', f₂, s⟩ := LCC.Separation.free_parallel_rule (P := P) (m₁ := blank m₁)
    ⟨h.1, ⟨h.2.1.1, ⟨h.2.1.2.1.1.shape, h.2.1.2.1.2⟩, h.2.1.2.2⟩, h.2.2⟩ fx map hlo hhi
  refine ⟨m₂', f₂, ⟨?_, ?_, left.representable⟩, s.2.1, ?_⟩
  · exact shape_congr s.1 (by subst e; rfl) (by subst e; rfl) rfl rfl
  · intro b ofs b' d' map p
    have := left.contents b ofs b' d' map p
    simpa only [cell, Mem.free_contents _ _ _ _ _ f₂] using this
  · subst e; exact s.2.2

/-! ## Global environment -/

structure GlobalsPreserved {F : Type} (ge : Genv F) (j : Meminj) (bound : Block) : Prop where
  domain : ∀ b, Pos.lt b bound → j b = some (b, 0)
  image : ∀ b b' d, j b = some (b', d) → Pos.lt b' bound → b = b'
  symbols : ∀ id b, ge.symbols id = some b → Pos.lt b bound
  defs : ∀ b g, PTree.get b ge.defs = some g → Pos.lt b bound

def globals {F : Type} (ge : Genv F) (j : Meminj) : Massert where
  m_pred m := ∃ bound, Pos.le bound m.nextblock ∧ GlobalsPreserved ge j bound
  m_footprint _ _ := False
  m_invar _ _ h u := h.imp fun _ h => ⟨Pos.le_trans h.1 u.unchanged_on_nextblock, h.2⟩
  m_valid _ _ _ _ f := f.elim

theorem sep_globals {F : Type} {ge : Genv F} :
    (m ⊨ P ** globals ge j ** Q) ↔ (m ⊨ globals ge j) ∧ (m ⊨ P ** Q) :=
  ⟨fun h => ⟨h.2.1.1, h.1, h.2.1.2.1, fun b ofs p q => h.2.2 b ofs p (.inr q)⟩,
   fun ⟨g, h⟩ => ⟨h.1, ⟨g, h.2.1, fun _ _ f _ => f.elim⟩,
    fun b ofs p q => q.elim False.elim (h.2.2 b ofs p)⟩⟩

theorem globals_incr {F : Type} {ge : Genv F} (h : m ⊨ globals ge j) (up : inject_incr j j')
    (s : inject_separated j j' m₁ m) : m ⊨ globals ge j' := by
  obtain ⟨bound, le, h⟩ := h
  refine ⟨bound, le, fun b l => up _ _ _ (h.domain b l), ?_, h.symbols, h.defs⟩
  intro b b' d map l
  cases old : j b with
  | some p =>
    obtain ⟨x, y⟩ := p
    rw [up _ _ _ old] at map; cases map
    exact h.image b b' d old l
  | none => exact absurd (Pos.lt_le_trans l le) (s b b' d old map).2

/-- What an injection must satisfy for symbols and volatility to agree. -/
structure SenvInject (j : Meminj) (se : Senv) : Prop where
  symbols : ∀ id b, se.symbols id = some b → j b = some (b, 0)
  volatile : ∀ b b' d, j b = some (b', d) → se.volatile b' = se.volatile b

theorem globals_senv {F : Type} {ge : Genv F} (h : m ⊨ globals ge j) :
    SenvInject j ge.toSenv := by
  obtain ⟨bound, _, h⟩ := h
  refine ⟨fun id b s => h.domain b (h.symbols id b s), ?_⟩
  intro b b' d map
  by_cases l : Pos.lt b bound
  · rw [h.domain b l] at map; cases map; rfl
  · have n : PTree.get b ge.defs = none := by
      cases e : PTree.get b ge.defs with
      | none => rfl
      | some g => exact absurd (h.defs b g e) l
    have n' : PTree.get b' ge.defs = none := by
      cases e : PTree.get b' ge.defs with
      | none => rfl
      | some g => exact absurd (h.image b b' d map (h.defs b' g e) ▸ h.defs b' g e) l
    simp [Genv.toSenv, Genv.block_is_volatile, n, n']

/-- The injection part of extcall_properties, on the parameter `ext`. -/
structure ExternalInjects (ext : ExternalCall) : Prop where
  max_perm : ∀ {ef se args m t v m'}, ext ef se args m t v m' →
    ∀ b ofs p, Mem.valid_block m b → Mem.perm m' b ofs .Max p → Mem.perm m b ofs .Max p
  inject : ∀ {ef se args m t v m' j tm targs}, SenvInject j se → ext ef se args m t v m' →
    Inject j m tm → Val.inject_list j args targs →
    ∃ j' tv tm', ext ef se targs tm t tv tm' ∧ Val.inject j' v tv ∧ Inject j' m' tm' ∧
      Mem.unchanged_on (loc_out_of_reach j m) tm tm' ∧
      inject_incr j j' ∧ inject_separated j j' m tm

theorem external_call_parallel_rule {F : Type} {ge : Genv F} {ext : ExternalCall}
    (E : ExternalInjects ext) {ef : ExternalFunction} {args targs : List Val} {t : Trace}
    (call : ext ef ge.toSenv args m₁ t v m₁')
    (h : m₂ ⊨ minjection j m₁ ** globals ge j ** P) (ha : Val.inject_list j args targs) :
    ∃ j' v' m₂', ext ef ge.toSenv targs m₂ t v' m₂' ∧ Val.inject j' v v' ∧
      (m₂' ⊨ minjection j' m₁' ** globals ge j' ** P) ∧
      inject_incr j j' ∧ inject_separated j j' m₁ m₂ := by
  obtain ⟨g, h⟩ := sep_globals.mp h
  obtain ⟨j', v', m₂', call', hv, i, u, up, s⟩ := E.inject (globals_senv g) call h.1 ha
  refine ⟨j', v', m₂', call', hv, sep_globals.mpr ⟨?_, i, ?_, ?_⟩, up, s⟩
  · apply (globals ge j').m_invar _ _ (globals_incr g up s)
    exact Mem.unchanged_on_implies _ _ _ _ u fun _ _ f _ => f.elim
  · apply P.m_invar _ _ h.2.1
    exact Mem.unchanged_on_implies _ _ _ _ u fun b ofs f _ b₀ d map p =>
      h.2.2 b ofs ⟨b₀, d, map, p⟩ f
  · rintro b ofs ⟨b₀, d, map, p⟩ f
    cases old : j b₀ with
    | some q =>
      obtain ⟨x, y⟩ := q
      rw [up _ _ _ old] at map; cases map
      exact h.2.2 b ofs ⟨b₀, d, old, E.max_perm call _ _ _ (h.1.valid old).1 p⟩ f
    | none => exact (s b₀ b d old map).2 (P.m_valid _ _ _ h.2.1 f)

end LCC.ARM.Separation
