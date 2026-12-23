/- Facts about ARM global environments and initial memories: every symbol
   and definition lives below the next block, definitions come from the
   program, and the initial memory injects into itself. -/
import LCC.ARM.Separation

namespace LCC.ARM.Genv

variable {F : Type}

structure WF (P : Globdef F Unit → Prop) (ge : Genv F) : Prop where
  symbols : ∀ id b, ge.symbols id = some b → Pos.lt b ge.next
  defs : ∀ b g, PTree.get b ge.defs = some g → Pos.lt b ge.next ∧ P g

theorem WF.add {P : Globdef F Unit → Prop} {ge : Genv F} (h : WF P ge) {d : Ident × Globdef F Unit}
    (hd : P d.2) : WF P (ge.add_global d) := by
  constructor
  · intro id b
    change PTree.get id (PTree.set d.1 ge.next ge.names) = some b → _
    rw [PTree.gsspec]
    split
    · rintro ⟨⟩; exact Pos.lt_succ _
    · exact fun g => Pos.lt_trans_succ (h.symbols id b g)
  · intro b g
    simp only [add_global, PTree.gsspec]
    split
    · next e => rintro ⟨⟩; exact ⟨e ▸ Pos.lt_succ _, hd⟩
    · exact fun k => ⟨Pos.lt_trans_succ (h.defs b g k).1, (h.defs b g k).2⟩

theorem globalenv_wf (p : Program F Unit) (P : Globdef F Unit → Prop)
    (h : ∀ d ∈ p.prog_defs, P d.2) : WF P (globalenv p) := by
  have aux : ∀ (l : List (Ident × Globdef F Unit)) (ge : Genv F), (∀ d ∈ l, P d.2) → WF P ge →
      WF P (l.foldl add_global ge) := by
    intro l
    induction l with
    | nil => exact fun _ _ h => h
    | cons d l ih =>
      intro ge hl hg
      exact ih _ (fun d h => hl d (List.mem_cons_of_mem _ h)) (hg.add (hl d (List.mem_cons_self ..)))
  exact aux _ _ h ⟨fun id b h => by simp [symbols, empty] at h, fun b g h => by simp [empty] at h⟩

theorem funct_ptr_prop (p : Program F Unit) (P : F → Prop)
    (h : ∀ id f, (id, Globdef.Gfun f) ∈ p.prog_defs → P f) {b : Block} {f : F}
    (hf : (globalenv p).find_funct_ptr b = some f) : P f := by
  have w := globalenv_wf p (fun g => ∀ f, g = .Gfun f → P f) (by
    rintro ⟨id, g⟩ m f rfl; exact h id f m)
  unfold find_funct_ptr at hf
  split at hf <;> try contradiction
  next e => cases hf; exact (w.defs _ _ e).2 _ rfl

theorem funct_ptr_def {ge : Genv F} {b : Block} {f : F} (h : ge.find_funct_ptr b = some f) :
    PTree.get b ge.defs = some (.Gfun f) := by
  unfold find_funct_ptr at h
  split at h <;> try contradiction
  next e => cases h; exact e

/-! ## Initial memory -/

/-- Stored cells relate to themselves under the identity below thr. -/
def Neutral (thr : Block) (m : Mem) : Prop :=
  ∀ b ofs, ByteInj (Mem.flat_inj thr) (cell m b ofs) (cell m b ofs)

private theorem val_neutral {thr : Block} {v : Val} (h : ∀ b o, v = .Vptr b o → Pos.lt b thr) :
    Val.inject (Mem.flat_inj thr) v v := by
  cases v <;> try (first | exact .undef _ | exact .int _ | exact .long _ | exact .float _ | exact .single _)
  next b o =>
    exact .ptr _ _ _ _ 0 (by simp [Mem.flat_inj, h b o rfl]) (by simp [I32.add, I32.repr])

variable {cfg : Config} {thr : Block} {m m' : Mem} {b : Block} {ofs : Int}

theorem Neutral.store {c : MemoryChunk} {v : Val} (h : Neutral thr m)
    (st : Memory.store cfg c m b ofs v = some m') (hv : ∀ b o, v = .Vptr b o → Pos.lt b thr) :
    Neutral thr m' := by
  unfold Memory.store at st
  split at st <;> try contradiction
  have e := ByteInj.encode cfg c (val_neutral hv)
  intro x q
  by_cases i : x = b ∧ ofs ≤ q ∧ q < ofs + (cfg.target.encode_val c (Val.toTarget cfg v)).length
  · obtain ⟨rfl, i⟩ := i
    rw [cell_storebytes_in st q i]
    exact forall_get e _ _ _
  · rw [cell_storebytes st x q (by
      by_cases n : x = b
      · subst n
        right
        have i : ¬ (ofs ≤ q ∧ q < ofs + (cfg.target.encode_val c (Val.toTarget cfg v)).length) :=
          fun a => i ⟨rfl, a⟩
        omega
      · exact .inl n)]
    exact h x q

theorem Neutral.congr (h : Neutral thr m) (e : m'.mem_contents = m.mem_contents) :
    Neutral thr m' := by
  intro b ofs; simp only [cell, e]; exact h b ofs

theorem Neutral.alloc {lo hi : Int} (h : Neutral thr m) (a : Mem.alloc m lo hi = (m', b)) :
    Neutral thr m' := by
  intro x ofs
  simp only [cell, Mem.alloc_contents _ _ _ _ _ a, PMap.gsspec]
  split
  · exact .undef _
  · exact h x ofs

theorem store_zeros_next (n : Nat) : ∀ {m m' : Mem} {ofs : Int},
    store_zeros cfg b m ofs n = some m' → m'.nextblock = m.nextblock ∧ (Neutral thr m → Neutral thr m') := by
  induction n with
  | zero => intro m m' ofs h; cases h; exact ⟨rfl, id⟩
  | succ n ih =>
    intro m m' ofs h
    obtain ⟨x, h, g⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨e, i⟩ := ih g
    exact ⟨e.trans (Memory.store_nextblock h), fun k => i (k.store h (by intros; contradiction))⟩

theorem store_init_next {syms : Symbols} {i : InitData} (hs : ∀ id b, syms id = some b → Pos.lt b thr)
    (h : store_init_data cfg syms b m ofs i = some m') :
    m'.nextblock = m.nextblock ∧ (Neutral thr m → Neutral thr m') := by
  cases i <;> simp only [store_init_data] at h
  case Init_space => cases h; exact ⟨rfl, id⟩
  case Init_addrof s o =>
    obtain ⟨x, h, g⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨Memory.store_nextblock g, fun k => k.store g (by rintro b o ⟨⟩; exact hs _ _ h)⟩
  all_goals exact ⟨Memory.store_nextblock h, fun k => k.store h (by intros; contradiction)⟩

theorem store_init_list_next {syms : Symbols} (hs : ∀ id b, syms id = some b → Pos.lt b thr)
    (l : List InitData) : ∀ {m m' : Mem} {ofs : Int},
    store_init_data_list cfg syms b m ofs l = some m' →
      m'.nextblock = m.nextblock ∧ (Neutral thr m → Neutral thr m') := by
  induction l with
  | nil => intro m m' ofs h; cases h; exact ⟨rfl, id⟩
  | cons i l ih =>
    intro m m' ofs h
    obtain ⟨x, h, g⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨e, k⟩ := ih g
    obtain ⟨e', k'⟩ := store_init_next hs h
    exact ⟨e.trans e', k ∘ k'⟩

theorem alloc_global_next {syms : Symbols} (hs : ∀ id b, syms id = some b → Pos.lt b thr)
    {d : Ident × Globdef F Unit} (h : alloc_global cfg syms m d = some m') :
    m'.nextblock = m.nextblock.succ ∧ (Neutral thr m → Neutral thr m') := by
  unfold alloc_global at h
  split at h
  · simp only at h
    rw [Mem.nextblock_drop _ _ _ _ _ _ h]
    exact ⟨rfl, fun k => (k.alloc (rfl : Mem.alloc m 0 1 = (_, _))).congr (Mem.drop_contents _ _ _ _ _ _ h)⟩
  · simp only at h
    obtain ⟨x, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y, h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨e₁, k₁⟩ := store_zeros_next (thr := thr) _ h₁
    obtain ⟨e₂, k₂⟩ := store_init_list_next hs _ h₂
    rw [Mem.nextblock_drop _ _ _ _ _ _ h, e₂, e₁]
    exact ⟨rfl, fun k => (k₂ (k₁ (k.alloc (rfl : Mem.alloc m 0 _ = (_, _))))).congr
      (Mem.drop_contents _ _ _ _ _ _ h)⟩

theorem init_mem_next {p : Program F Unit} (h : init_mem cfg p = some m) :
    m.nextblock = (globalenv p).next ∧ Neutral (globalenv p).next m := by
  have w := (globalenv_wf p (fun _ => True) (fun _ _ => trivial)).symbols
  have aux : ∀ (l : List (Ident × Globdef F Unit)) (m m' : Mem) (ge : Genv F),
      l.foldlM (alloc_global cfg (globalenv p).symbols) m = some m' → m.nextblock = ge.next →
      Neutral (globalenv p).next m →
      m'.nextblock = (l.foldl add_global ge).next ∧ Neutral (globalenv p).next m' := by
    intro l
    induction l with
    | nil => intro m m' ge h e k; cases h; exact ⟨e, k⟩
    | cons d l ih =>
      intro m m' ge h e k
      rw [List.foldlM_cons] at h
      obtain ⟨x, h, g⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨e', k'⟩ := alloc_global_next w h
      exact ih x m' (ge.add_global d) g (by rw [e', e]; rfl) (k' k)
  exact aux _ _ _ (empty p.prog_public) h rfl (fun b ofs => .undef _)

theorem inject_flat (h : Neutral m.nextblock m) : Inject (Mem.flat_inj m.nextblock) m m := by
  have flat : ∀ {b b' d}, Mem.flat_inj m.nextblock b = some (b', d) → b' = b ∧ d = 0 := by
    intro b b' d e
    unfold Mem.flat_inj at e
    split at e <;> cases e
    exact ⟨rfl, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · have s : Mem.inject (Mem.flat_inj m.nextblock) (blank m) (blank m) := by
      apply Mem.neutral_inject (blank m)
      constructor
      · intro b b' d ofs k p e hp; obtain ⟨rfl, rfl⟩ := flat e; simpa using hp
      · intro b b' d ofs sz p e _ _; obtain ⟨rfl, rfl⟩ := flat e; exact Int.dvd_zero _
      · intros; exact .undef _
    exact shape_congr s rfl rfl rfl rfl
  · intro b ofs b' d e _
    obtain ⟨rfl, rfl⟩ := flat e
    simpa using h b' ofs
  · intro b b' d ofs e _
    obtain ⟨rfl, rfl⟩ := flat e
    have := I32.unsigned_range_2 ofs
    omega

theorem init_mem_inject {p : Program F Unit} (h : init_mem cfg p = some m) :
    Inject (Mem.flat_inj m.nextblock) m m := by
  obtain ⟨e, n⟩ := init_mem_next h
  exact inject_flat (e ▸ n)

open Separation in
theorem init_mem_globals {p : Program F Unit} (h : init_mem cfg p = some m) :
    m ⊨ globals (globalenv p) (Mem.flat_inj m.nextblock) := by
  have w := globalenv_wf p (fun _ => True) (fun _ _ => trivial)
  refine ⟨m.nextblock, Pos.le_refl _, ?_, ?_, ?_, ?_⟩
  · intro b l; simp [Mem.flat_inj, l]
  · intro b b' d e _
    unfold Mem.flat_inj at e
    split at e <;> cases e; rfl
  · rw [(init_mem_next h).1]; exact w.symbols
  · rw [(init_mem_next h).1]; exact fun b g k => (w.defs b g k).1

end LCC.ARM.Genv
