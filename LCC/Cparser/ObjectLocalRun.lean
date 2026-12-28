/-
  Locality of statements and functions without inner lifetimes, as the
  passes produce them. A call only depends on the old bytes that its log
  reads, and it only changes the old bytes that its log writes. The objects
  of the callee are new blocks, which come out of the log at the return.
-/
import LCC.Cparser.ObjectCount
import LCC.Cparser.ObjectCall

namespace LCC.Cparser.CSemantics.Objects
open Mem (Agree Frame valid_pointer valid_block Near Within Still)
open Scalars (Target select holds holdsList)

variable {Γ : Ctx} {R : Ctypes.type} {n : Nat} {α β : Type} {X Y : Log} {calm : Calm}

theorem switched_local {c : Mem → Option (Out Flow)} (h : Local c calm) :
    Local (fun m => switched <$> c m) calm := by
  have : (fun m => switched <$> c m) = fun m => (c m).bind fun r => some (switched r) := by
    funext m; cases c m <;> rfl
  rw [this]
  refine After.bind h fun o _ => ?_
  cases o <;> (simp only [switched]; logs)

/-- Go on with a local computation after one with the log `X`. -/
theorem after_bind_local {c : Mem → Option (Out α)} (h : Local c calm) (X : Log) :
    After ([] ++ X) (fun m => after X (c m)) calm := after_local h X

mutual
theorem run_local (hφ : LocalOracle Γ.call calm) : ∀ s, nested s = [] → ∀ n, Local (run Γ R n · s) calm
  | .mk d l, h, n => by
      cases d with
      | Sskip => simp only [run]; exact .pure
      | Sbreak => simp only [run]; exact .pure
      | Scontinue => simp only [run]; exact .pure
      | Sgoto l => simp only [run]; exact .pure
      | Sdo e => simp only [run]; exact drop_local hφ e _
      | Sdecl d => simp [nested] at h
      | Sreturn e =>
        cases e with
        | none => simp only [run]; exact After.fixed fun _ _ => .pure
        | some e => simp only [run]; exact After.bind (valueAt_local hφ R e) fun _ _ => by dsimp only; logs
      | Slabeled l s => simp only [run]; exact run_local hφ s (by simpa [nested] using h) n
      | Sseq a b =>
        simp only [nested, List.append_eq_nil_iff] at h
        simp only [run]
        exact andThen_local (run_local hφ a h.1 n) (run_local hφ b h.2 n)
      | Sif e a b =>
        simp only [nested, List.append_eq_nil_iff] at h
        simp only [run]
        refine After.bind (test_local hφ e) fun b X => ?_
        cases b
        · exact after_bind_local (run_local hφ _ h.2 n) X
        · exact after_bind_local (run_local hφ _ h.1 n) X
      | Swhile e b =>
        simp only [nested] at h
        simp only [run]
        exact loop_local (test_local hφ e) (run_local hφ b h n) (.pure) n
      | Sdowhile b e =>
        simp only [nested] at h
        simp only [run]
        exact again_local (run_local hφ b h n)
          (loop_local (test_local hφ e) (run_local hφ b h n) (.pure) n)
      | Sfor i e j b =>
        simp only [nested] at h
        simp only [run]
        refine After.bind (action_local hφ i) fun _ X => ?_
        exact after_bind_local
          (loop_local (test_local hφ e) (run_local hφ b h n) (action_local hφ j) n) X
      | Sswitch e b =>
        simp only [nested] at h
        simp only [run]
        refine After.bind (value_local hφ e) fun v X => After.fixed fun _ _ => ?_
        dsimp only
        refine After.fixed fun r _ => ?_
        rcases r with ⟨wide, z⟩
        dsimp only
        cases select wide z b with
        | none => logs
        | some t => exact after_bind_local (switched_local (resume_local hφ b h n t)) X
      | Sblock ss =>
        simp only [nested] at h
        have : (fun m => run Γ R n m (.mk (.Sblock ss) l)) = fun m => runList Γ R n m ss := by
          funext m; exact run_asBlock m (nested_locals h)
        rw [this]
        exact runList_local hφ ss h n
      | Sasm => simp only [run]; exact .none

theorem runList_local (hφ : LocalOracle Γ.call calm) : ∀ ss, nestedList ss = [] → ∀ n,
    Local (runList Γ R n · ss) calm
  | [], _, n => by simp only [runList]; exact .pure
  | s :: ss, h, n => by
      simp only [nestedList, List.append_eq_nil_iff] at h
      simp only [runList]
      exact andThen_local (run_local hφ s h.1 n) (runList_local hφ ss h.2 n)

theorem resume_local (hφ : LocalOracle Γ.call calm) : ∀ s, nested s = [] → ∀ n t,
    Local (resume Γ R n t · s) calm
  | .mk d l, h, n, t => by
      cases d with
      | Slabeled l s =>
        simp only [nested] at h
        simp only [resume]
        cases t.hits l
        · exact resume_local hφ s h n t
        · exact run_local hφ s h n
      | Sseq a b =>
        simp only [nested, List.append_eq_nil_iff] at h
        simp only [resume]
        cases holds t a
        · exact resume_local hφ b h.2 n t
        · exact andThen_local (resume_local hφ a h.1 n t) (run_local hφ b h.2 n)
      | Sif e a b =>
        simp only [nested, List.append_eq_nil_iff] at h
        simp only [resume]
        cases holds t a
        · exact resume_local hφ b h.2 n t
        · exact resume_local hφ a h.1 n t
      | Swhile e b =>
        simp only [nested] at h
        simp only [resume]
        exact again_local (resume_local hφ b h n t)
          (loop_local (test_local hφ e) (run_local hφ b h n) (.pure) n)
      | Sdowhile b e =>
        simp only [nested] at h
        simp only [resume]
        exact again_local (resume_local hφ b h n t)
          (loop_local (test_local hφ e) (run_local hφ b h n) (.pure) n)
      | Sfor i e j b =>
        simp only [nested] at h
        simp only [resume]
        refine again_local (resume_local hφ b h n t) (After.bind (action_local hφ j) fun _ X => ?_)
        exact after_bind_local
          (loop_local (test_local hφ e) (run_local hφ b h n) (action_local hφ j) n) X
      | Sswitch e b =>
        simp only [nested] at h
        simp only [resume]
        cases t.deep
        · exact .none
        · exact switched_local (resume_local hφ b h n t)
      | Sblock ss =>
        simp only [nested] at h
        have : (fun m => resume Γ R n t m (.mk (.Sblock ss) l)) = fun m => resumeList Γ R n t m ss := by
          funext m; exact resume_asBlock t m (nested_locals h)
        rw [this]
        exact resumeList_local hφ ss h n t
      | _ => simp only [resume]; exact .none

theorem resumeList_local (hφ : LocalOracle Γ.call calm) : ∀ ss, nestedList ss = [] → ∀ n t,
    Local (resumeList Γ R n t · ss) calm
  | [], _, n, t => by simp only [resumeList]; exact .none
  | s :: ss, h, n, t => by
      simp only [nestedList, List.append_eq_nil_iff] at h
      simp only [resumeList]
      cases holds t s
      · exact resumeList_local hφ ss h.2 n t
      · exact andThen_local (resume_local hφ s h.1 n t) (runList_local hφ ss h.2 n)
end

theorem finish_local {e : String → Mem → Option (Out Flow)} (he : ∀ l, Local (e l) calm) :
    ∀ n o X, After X (fun m => finish R e n (o, m, X)) calm
  | n, .returned v, X => by cases n <;> (simp only [finish]; exact .pure)
  | n, .normal, X => by
      cases n <;> (simp only [finish]; cases R == .Tvoid; exact .none; exact .pure)
  | n+1, .jumped l, X => by
      simp only [finish]
      exact After.bind (he l) fun o Y => (finish_local he n o Y).after X
  | 0, .jumped l, X => by simp only [finish]; exact .none
  | n, .broken, X => by cases n <;> (simp only [finish]; exact .none)
  | n, .continued, X => by cases n <;> (simp only [finish]; exact .none)

/-! ## Functions -/

variable {N : Names} {Λ : Layout} {φ : Oracle} {F W : Block → Int → Prop}

/-- Parameters are not structures. On targets that pass structures by
    value in registers, the driver replaces such parameters. -/
def flatParams (N : Names) (f : C.fundef) : Bool :=
  f.fd_params.all fun p => match N.type p.2 with
    | some t => Ctypes.access_mode t != .By_copy
    | none => true

theorem alloc_same {m m' : Mem} (h : Agree F m m') (lo hi : Int) :
    Agree F (Mem.alloc m lo hi).1 (Mem.alloc m' lo hi).1 ∧
      (Mem.alloc m' lo hi).2 = (Mem.alloc m lo hi).2 := by
  refine ⟨⟨by simp only [Mem.alloc, h.next], fun b o hF => ?_, fun b hF => ?_, fun b o hv hF => ?_⟩, h.next⟩
  · simp only [Mem.alloc, h.next, PMap.gsspec]
    split
    · rfl
    · exact h.byte b o hF
  · simp only [Mem.alloc, h.next, PMap.gsspec]
    split
    · rfl
    · exact h.block b hF
  · simp only [Mem.alloc, h.next, PMap.gsspec]
    split
    · rfl
    · rename_i hb
      refine h.contents b o ?_ hF
      unfold Mem.perm at hv ⊢
      simpa only [Mem.alloc, PMap.gsspec, if_neg hb] using hv

theorem alloc_frame (m : Mem) (lo hi : Int) {n : Block} (hn : Pos.le n m.nextblock) :
    Frame n W m (Mem.alloc m lo hi).1 := by
  have hne : ∀ b, Pos.lt b n → b ≠ m.nextblock := fun b hb => Pos.lt_ne (Pos.lt_le_trans hb hn)
  refine ⟨Pos.le_succ _, fun b hb => ?_, fun b o hb _ => ?_⟩ <;>
    simp only [Mem.alloc, PMap.gsspec, if_neg (hne b hb)]

theorem allocate_same : ∀ (ds : List (Nat × Int × Bool)) {m m' : Mem}, Agree F m m' →
    Agree F (allocate ds m).2 (allocate ds m').2 ∧ (allocate ds m').1 = (allocate ds m).1
  | [], _, _, h => ⟨h, rfl⟩
  | (i, n, live) :: ds, m, m', h => by
      obtain ⟨h₁, h₂⟩ := alloc_same h 0 (if live then n else 0)
      obtain ⟨h₃, h₄⟩ := allocate_same ds h₁
      exact ⟨h₃, by simp only [allocate, h₂, h₄]⟩

theorem allocate_frame : ∀ (ds : List (Nat × Int × Bool)) (m : Mem) {n : Block},
    Pos.le n m.nextblock → Frame n W m (allocate ds m).2
  | [], _, _, _ => .refl
  | (i, k, live) :: ds, m, n, h => by
      have h₁ := alloc_frame (W := W) m 0 (if live then k else 0) h
      exact (h₁.trans (allocate_frame ds _ (Pos.le_trans h h₁.next))).mono fun _ _ _ h => h.elim id id

/-- The new blocks have permissions only within the size of their object. -/
theorem allocate_perm : ∀ (ds : List (Nat × Int × Bool)) {m : Mem} {b : Block} {o : Int}
    {k : PermKind} {p : Permission}, ¬ valid_block m b → Mem.perm (allocate ds m).2 b o k p →
    ∃ s ∈ (allocate ds m).1, s.2.1 = b ∧ 0 ≤ o ∧ o < s.2.2
  | [], m, b, o, k, p, hb, h => absurd (Mem.perm_valid_block m b o k p h) hb
  | (i, n, live) :: ds, m, b, o, k, p, hb, h => by
      cases ha : Mem.alloc m 0 (if live then n else 0) with
      | mk m₁ c =>
      simp only [allocate, ha] at h ⊢
      by_cases hv : valid_block m₁ b
      · have hc : b = c := by
          rcases Mem.valid_block_alloc_inv _ _ _ _ _ ha b hv with h | h
          · exact h
          · exact absurd h hb
        subst hc
        have hp : Mem.perm m₁ b o k p := by
          unfold Mem.perm at h ⊢
          rwa [← (allocate_frame (W := fun _ _ => False) ds m₁ (Pos.le_refl _)).access b hv]
        have := Mem.perm_alloc_3 _ _ _ _ _ ha o k p hp
        cases live
        · simp at this; omega
        · exact ⟨_, List.mem_cons_self .., rfl, this⟩
      · obtain ⟨s, hs, h⟩ := allocate_perm ds hv h
        exact ⟨s, List.mem_cons_of_mem _ hs, h⟩

theorem free_same {m m' m₁ : Mem} (h : Agree F m m') {b : Block} {lo hi : Int}
    (hf : Mem.free m b lo hi = some m₁) (hF : ∀ o, lo ≤ o → o < hi → F b o) :
    ∃ m₁', Mem.free m' b lo hi = some m₁' ∧ Agree F m₁ m₁' := by
  have hf₀ := hf
  unfold Mem.free at hf
  split at hf
  · rename_i hr
    cases hf
    refine ⟨_, if_pos ((h.range_iff hF).mpr hr), h.next, fun c o hc => ?_, fun c hc => ?_, fun c o hp => h.contents c o ?_⟩
    · simp only [Mem.unchecked_free, PMap.gsspec]
      split
      · rename_i e; dsimp only; rw [h.byte b o (e ▸ hc)]
      · exact h.byte c o hc
    · simp only [Mem.unchecked_free, PMap.gsspec]
      split
      · rename_i e; rw [h.block b (e ▸ hc)]
      · exact h.block c hc
    · exact Mem.perm_free_3 _ _ _ _ _ hf₀ _ _ _ _ hp
  · contradiction

theorem free_frame {m m₁ : Mem} {b n : Block} {lo hi : Int} (hb : ¬ Pos.lt b n)
    (hf : Mem.free m b lo hi = some m₁) : Frame n W m m₁ := by
  unfold Mem.free at hf
  split at hf
  · cases hf
    refine ⟨Pos.le_refl _, fun c hc => ?_, fun _ _ _ _ => rfl⟩
    simp only [Mem.unchecked_free, PMap.gsspec]
    exact if_neg (by rintro rfl; exact hb hc)
  · contradiction

theorem free_list_same : ∀ {l : List (Block × Int × Int)} {m m' m₁ : Mem}, Agree F m m' →
    Mem.free_list m l = some m₁ → (∀ x ∈ l, ∀ o, F x.1 o) → ∃ m₁', Mem.free_list m' l = some m₁' ∧ Agree F m₁ m₁'
  | [], _, _, _, h, hf, _ => by cases hf; exact ⟨_, rfl, h⟩
  | (b, lo, hi) :: l, m, m', m₁, h, hf, hF => by
      simp only [Mem.free_list] at hf ⊢
      split at hf
      · contradiction
      · rename_i m₂ hm
        obtain ⟨m₂', hm', h₂⟩ := free_same h hm fun o _ _ => hF _ (.head _) o
        rw [hm']
        exact free_list_same h₂ hf fun x hx => hF x (.tail _ hx)

theorem free_list_frame : ∀ {l : List (Block × Int × Int)} {m m₁ : Mem} {n : Block},
    (∀ x ∈ l, ¬ Pos.lt x.1 n) → Mem.free_list m l = some m₁ → Frame n W m m₁
  | [], _, _, _, _, hf => by cases hf; exact .refl
  | (b, lo, hi) :: l, m, m₁, n, hl, hf => by
      simp only [Mem.free_list] at hf
      split at hf
      · contradiction
      · rename_i m₂ hm
        have h₁ := free_frame (W := W) (hl _ (List.mem_cons_self ..)) hm
        exact (h₁.trans (free_list_frame (fun x hx => hl x (List.mem_cons_of_mem _ hx)) hf)).mono
          fun _ _ _ h => h.elim id id

/-- What a store into a block that is not a structure touches. -/
theorem assign_log {K : Composites} {t : Ctypes.type} {b : Block} {o : Ptrofs} {v : Val}
    {m m₁ : Mem} {Z : Log} (h : assign K t b o v m = some ((), m₁, Z)) :
    (∀ c i, Writes Z c i → c = b) ∧ (Ctypes.access_mode t ≠ .By_copy → ∀ c i, ¬ Reads Z c i) := by
  unfold assign at h
  split at h
  · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact ⟨fun c i hw => (Writes.span.mp hw).1.symm, fun _ c i => Reads.of_pending⟩
  · rename_i ha
    refine ⟨fun c i => ?_, fun h => absurd ha h⟩
    split at h
    · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      intro hw
      rcases Writes.append.mp hw with hw | hw
      · exact absurd hw Writes.of_read
      · exact (Writes.span.mp hw).1.symm
    · contradiction
  · contradiction

/-- An assignment to a parameter reads the bytes that the caller sees. -/
theorem assign_reads {K : Composites} {t : Ctypes.type} {b : Block} {o : Ptrofs} {v : Val} {m m₁ : Mem}
    {Z : Log} (h : assign K t b o v m = some ((), m₁, Z)) {c : Block} {i : Int} (hr : Reads Z c i) :
    Reads (copied K t v) c i := by
  unfold assign at h
  unfold copied
  split at h
  · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact absurd hr Reads.of_pending
  · rename_i ha
    rw [ha]
    split at h
    · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      exact (Reads.append.mp hr).resolve_right Reads.of_pending
    · contradiction
  · contradiction

theorem bindParams_local : ∀ (ps : List (C.ident × C.typ)) {E : List (Nat × Block × Int)}
    {vs : List Val} {m m₁ : Mem}, bindParams N ps E vs m = some m₁ →
    (∀ n, Pos.le n m.nextblock → (∀ s ∈ E, ¬ Pos.lt s.2.1 n) → Frame n W m m₁) ∧
    ((∀ b o, Reads (paramReads N ps vs) b o → F b o) → (∀ s ∈ E, ∀ o, F s.2.1 o) → ∀ m', Agree F m m' →
      ∃ m₁', bindParams N ps E vs m' = some m₁' ∧ Agree F m₁ m₁')
  | [], E, vs, m, m₁, h => by
      cases vs with
      | nil => simp only [bindParams] at h ⊢; cases h; exact ⟨fun _ _ _ => .refl, fun _ _ m' hs => ⟨m', rfl, hs⟩⟩
      | cons => simp [bindParams] at h
  | (i, t) :: ps, E, vs, m, m₁, h => by
      match E, vs, h with
      | (j, b, k) :: E, v :: vs, h =>
        simp only [bindParams] at h ⊢
        obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨⟨_, m₂, Z⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨hw, hr⟩ := assign_log ha
        have f₁ := fun n hn => (assign_local (calm := {})).frame ha (n := n) hn
        obtain ⟨-, -, -, -, -, s₁, -⟩ := assign_local (calm := {}) _ _ _ _ ha
        obtain ⟨f₂, s₂⟩ := bindParams_local ps h
        constructor
        · intro n hn hE
          have h₁ := f₁ n hn
          refine (h₁.trans (f₂ n (Pos.le_trans hn h₁.next) fun s hs => hE s (List.mem_cons_of_mem _ hs))).mono ?_
          rintro c i hc (h | h)
          · exact absurd (hw c i h ▸ hc) (hE _ (List.mem_cons_self ..))
          · exact h
        · intro hp hE m' hs
          simp only [paramReads, ht] at hp
          obtain ⟨m₂', e₁, hs₂⟩ := s₁ F m' hs fun c i h => h.elim
            (fun h => hp c i (Reads.append.mpr (.inl (assign_reads ha h)))) fun h => hw c i h ▸ hE _ (.head _) i
          obtain ⟨m₁', e₂, hs₁⟩ := s₂ (fun c i h => hp c i (Reads.append.mpr (.inr h)))
            (fun s hs => hE s (.tail _ hs)) m₂' hs₂
          exact ⟨m₁', Option.bind_eq_some_iff.mpr ⟨t, ht, Option.bind_eq_some_iff.mpr ⟨_, e₁, e₂⟩⟩, hs₁⟩
      | [], _, h => simp [bindParams] at h
      | _ :: _, [], h => simp [bindParams] at h

/-- The initialization of parameters only reads. -/
theorem paramReads_writes : ∀ (ps : List (C.ident × C.typ)) (vs : List Val) {b : Block} {o : Int},
    ¬ Writes (paramReads N ps vs) b o
  | [], _, _, _ | _ :: _, [], _, _ => Writes.nil
  | (_, t) :: ps, v :: vs, b, o => by
      simp only [paramReads]
      refine fun h => (Writes.append.mp h).elim (fun h => ?_) (paramReads_writes ps vs)
      split at h
      · unfold copied at h
        split at h
        · exact Writes.of_read h
        · exact Writes.nil h
      · exact Writes.nil h

theorem copied_flat {K : Composites} {t : Ctypes.type} {v : Val} (h : Ctypes.access_mode t ≠ .By_copy) :
    copied K t v = [] := by
  unfold copied
  split
  · contradiction
  · rfl

/-- Without structure parameters, the caller sees nothing of their
    initialization. -/
theorem paramReads_flat {f : C.fundef} (h : flatParams N f) (vs : List Val) :
    paramReads N f.fd_params vs = [] := by
  unfold flatParams at h
  revert vs h
  induction f.fd_params with
  | nil => intro h vs; rfl
  | cons p ps ih =>
    intro h vs
    simp only [List.all_cons, Bool.and_eq_true] at h
    cases vs with
    | nil => rfl
    | cons v vs =>
      simp only [paramReads, ih h.2, List.append_nil]
      cases ht : N.type p.2 with
      | none => rfl
      | some t =>
        have h := h.1
        simp only [ht, bne_iff_ne, ne_eq] at h
        exact copied_flat h

theorem bindParams_keeps : ∀ (ps : List (C.ident × C.typ)) {E : List (Nat × Block × Int)}
    {vs : List Val} {m m₁ : Mem}, bindParams N ps E vs m = some m₁ →
    m₁.nextblock = m.nextblock ∧ m₁.mem_access = m.mem_access
  | [], E, vs, m, m₁, h => by
      cases vs with
      | nil => simp only [bindParams] at h; cases h; exact ⟨rfl, rfl⟩
      | cons => simp [bindParams] at h
  | (i, t) :: ps, E, vs, m, m₁, h => by
      match E, vs, h with
      | (j, c, k) :: E, v :: vs, h =>
        simp only [bindParams] at h
        obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨⟨_, m₂, Z⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
        have h₁ := assign_keeps ha
        have h₂ := bindParams_keeps ps h
        exact ⟨h₂.1.trans h₁.1, h₂.2.trans h₁.2⟩
      | [], _, h => simp [bindParams] at h
      | _ :: _, [], h => simp [bindParams] at h

/-- A call of a function without inner lifetimes is local: it only depends on the old bytes in its log. -/
theorem runFun_local (hφ : LocalOracle φ calm) {f : C.fundef} (hn : nested f.fd_body = []) (n : Nat) (vs : List Val) : 
    Local (runFun N Λ φ n f vs) calm := by
  intro m v m₄ L h
  unfold runFun at h
  obtain ⟨_, hh, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨R, hR, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ds, hds, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨is, his, h⟩ := Option.bind_eq_some_iff.mp h
  have hi := his
  rw [hn] at hi
  change some [] = some is at hi
  cases hi
  rw [List.append_nil] at h
  have hfresh := allocate_fresh ds m
  have fr₁ := fun n h => allocate_frame (W := fun _ _ => False) (n := n) ds m h
  have ag₁ := fun F m' (h : Agree F m m') => allocate_same ds h
  revert h
  generalize ha : allocate ds m = p at hfresh fr₁ ag₁
  rcases p with ⟨E, m₁⟩
  dsimp only at hfresh fr₁ ag₁ ⊢
  intro h
  obtain ⟨m₂, hb, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨o, ho, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨v, m₃, X⟩, hx, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨m₄, hf, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  have body : Local (fun m => (run ⟨N, Λ, φ, E⟩ R n m f.fd_body).bind fun o =>
      finish R (fun l m => resume ⟨N, Λ, φ, E⟩ R n (.label l) m f.fd_body) n o) calm :=
    After.bind (run_local (Γ := ⟨N, Λ, φ, E⟩) hφ _ hn n) fun o Y =>
      finish_local (fun l => resume_local (Γ := ⟨N, Λ, φ, E⟩) hφ _ hn n _) n o Y
  obtain ⟨-, -, fr₃, sa₃, de₃, -, -, nr₃, mv₃⟩ := body m₂ v m₃ X (Option.bind_eq_some_iff.mpr ⟨o, ho, hx⟩)
  have hd : E.drop ds.length = [] := List.drop_of_length_le (by omega)
  rw [hd] at hf
  have hnew : ∀ k, Pos.le k m.nextblock → ∀ s ∈ E, ¬ Pos.lt s.2.1 k := fun k hk s hs h =>
    hfresh.1 s hs (Pos.lt_le_trans h hk)
  obtain ⟨hn₂, ha₂⟩ := bindParams_keeps _ hb
  have hle : Pos.le m.nextblock m₂.nextblock := by rw [hn₂]; exact (fr₁ _ (Pos.le_refl _)).next
  -- the old blocks before the body and after it
  have early : ∀ k, Pos.le k m.nextblock → Frame k (fun _ _ => False) m m₂ := fun k hk =>
    ((fr₁ k hk).trans ((bindParams_local (F := fun _ _ => False) (W := fun _ _ => False) f.fd_params hb).1 k
      (Pos.le_trans hk (fr₁ k hk).next) (hnew k hk))).mono fun _ _ _ h => h.elim id id
  have freed : ∀ {μ μ₁ : Mem} k, Pos.le k m.nextblock →
      Mem.free_list μ ((List.take ds.length E).map fun s => (s.2.1, 0, s.2.2)) = some μ₁ →
      Frame k (fun _ _ => False) μ μ₁ := fun k hk hf =>
    free_list_frame (W := fun _ _ => False) (n := k) (by
      intro x hx
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
      exact hnew k hk s (List.mem_of_mem_take hs)) hf
  -- the call in a memory that is near
  have near : ∀ F P m', Near F P m m' →
      (∀ b o, Reads (settle (before m.nextblock (paramReads N f.fd_params vs ++ X))) b o ∨
        Writes (settle (before m.nextblock (paramReads N f.fd_params vs ++ X))) b o → F b o) →
      (∀ b lo hi d, P b lo hi d → Free (settle (before m.nextblock (paramReads N f.fd_params vs ++ X))) b lo hi) →
      ∃ m₄', runFun N Λ φ n f vs m' = some (v, m₄', settle (before m.nextblock (paramReads N f.fd_params vs ++ X))) ∧
        Near F P m₄ m₄' := by
    intro F P m' hs hF hP
    let G : Block → Int → Prop := fun b o => F b o ∨ ¬ Pos.lt b m.nextblock
    have hG : Near G P m m' := hs.mono fun b o hv h => h.resolve_right fun h => h hv
    have old : ∀ b lo hi d, P b lo hi d → Pos.lt b m.nextblock := fun b lo hi d hP' => by
      obtain ⟨-, -, x, hx, -⟩ := hs.moved b lo hi d hP'
      exact hx.valid
    have hE : ∀ s ∈ E, ∀ o, G s.2.1 o ∧ ¬ Within P s.2.1 o := fun s hs _ =>
      ⟨.inr (hnew _ (Pos.le_refl _) s hs), fun ⟨lo, hi, d, hP', _⟩ => hnew _ (Pos.le_refl _) s hs (old _ lo hi d hP')⟩
    have none : ∀ b o, Within P b o → ¬ (fun (_ : Block) (_ : Int) => False) b o := fun _ _ _ h => h
    obtain ⟨g₁, e₁⟩ := ag₁ _ m' hG.agree
    obtain ⟨m₂', e₂, g₂⟩ := (bindParams_local (W := fun _ _ => False) f.fd_params hb).2 (fun b o h => by
        by_cases hv : Pos.lt b m.nextblock
        · have hr : Reads (settle (before m.nextblock (paramReads N f.fd_params vs ++ X))) b o :=
            Reads.settle.mpr (Reads.before.mpr ⟨Reads.append.mpr (.inl h), hv⟩)
          exact ⟨.inl (hF b o (.inl hr)), fun ⟨lo, hi, d, hP', h₁, h₂⟩ => (hP b lo hi d hP').reads h₁ h₂ hr⟩
        · exact ⟨.inr hv, fun ⟨lo, hi, d, hP', _⟩ => hv (old b lo hi d hP')⟩) hE _ g₁
    have le' : Pos.le m.nextblock m'.nextblock := by rw [hs.next]; exact Pos.le_refl _
    have early' : Frame m.nextblock (fun _ _ => False) m' m₂' := by
      have h₁ := allocate_frame (W := fun _ _ => False) ds m' le'
      exact (h₁.trans ((bindParams_local (F := fun _ _ => False) (W := fun _ _ => False) f.fd_params e₂).1 _
        (Pos.le_trans le' h₁.next) (hnew _ (Pos.le_refl _)))).mono fun _ _ _ h => h.elim id id
    have n₂ : Near G P m₂ m₂' := hG.rest g₂ (early _ (Pos.le_refl _)).rest early'.rest old none
    obtain ⟨m₃', e₃, n₃⟩ := nr₃ G P m₂' n₂ (fun b o h => by
        by_cases hv : Pos.lt b m.nextblock
        · exact .inl (hF b o (h.imp (fun h => Reads.settle.mpr (Reads.before.mpr ⟨Reads.append.mpr (.inr h), hv⟩))
            fun h => Writes.settle.mpr (Writes.before.mpr ⟨Writes.append.mpr (.inr h), hv⟩)))
        · exact .inr hv) fun b lo hi d hP' =>
          (Free.append.mp ((Free.before (old b lo hi d hP')).mp (Free.settle.mp (hP b lo hi d hP')))).2
    obtain ⟨o', ho', hx'⟩ := Option.bind_eq_some_iff.mp e₃
    obtain ⟨m₄', e₄, g₄⟩ := free_list_same n₃.agree hf fun x hx o => by
      obtain ⟨s, hs', rfl⟩ := List.mem_map.mp hx
      exact hE s (List.mem_of_mem_take hs') o
    have n₄ : Near G P m₄ m₄' := n₃.rest g₄ (freed _ (Pos.le_refl _) hf).rest (freed _ (Pos.le_refl _) e₄).rest old none
    refine ⟨m₄', ?_, n₄.mono fun b o _ h => .inl h⟩
    unfold runFun
    refine Option.bind_eq_some_iff.mpr ⟨_, hh, Option.bind_eq_some_iff.mpr ⟨_, hR,
      Option.bind_eq_some_iff.mpr ⟨_, hds, Option.bind_eq_some_iff.mpr ⟨_, his, ?_⟩⟩⟩⟩
    simp only [List.append_nil, e₁, hs.next]
    refine Option.bind_eq_some_iff.mpr ⟨_, e₂, Option.bind_eq_some_iff.mpr ⟨_, ho',
      Option.bind_eq_some_iff.mpr ⟨_, hx', ?_⟩⟩⟩
    dsimp only
    rw [hd]
    exact Option.bind_eq_some_iff.mpr ⟨_, e₄, rfl⟩
  refine ⟨fun _ _ h => absurd h Reads.nil, fun _ _ h => absurd h Writes.nil, fun k hk => ?_,
    fun hc b hv => ?_, fun hc b hv => ?_, fun F m' hs hF => ?_, fun _ _ _ _ => Free.nil, near,
    fun c lo hi hv hfr => ?_⟩
  · have h₂ := (early k hk).rest (h := -margin)
    have h₃ := fr₃ k (Pos.le_trans hk h₂.next)
    have h₄ := (freed k hk hf).rest (h := -margin)
    refine ((h₂.trans h₃).trans h₄).mono fun b o hb h => ?_
    exact Writes.settle.mpr (Writes.before.mpr
      ⟨Writes.append.mpr (.inr (by simpa using h)), Pos.lt_le_trans hb hk⟩)
  · have h₁ := (fr₁ _ (Pos.le_refl _)).access b hv
    have h₄ := (freed _ (Pos.le_refl _) hf).access b hv
    rw [h₄]
    exact (sa₃ hc b (Pos.lt_le_trans hv hle)).trans (by rw [ha₂, h₁])
  · have none : ∀ o k p, ¬ Mem.perm m₄ b o k p := by
      intro o k p hp
      obtain ⟨hp, hout⟩ := Mem.perm_free_list hf hp
      by_cases hv₂ : valid_block m₂ b
      · have hp₁ : Mem.perm (allocate ds m).2 b o k p := by
          rw [ha]
          have hp := (fr₃ _ (Pos.le_refl _)).less _ _ _ _ hv₂ hp
          unfold Mem.perm at hp ⊢
          rwa [← ha₂]
        obtain ⟨s, hs, rfl, h₁, h₂⟩ := allocate_perm ds hv hp₁
        rw [ha] at hs
        exact hout 0 s.2.2 (List.mem_map.mpr ⟨s, by rwa [List.take_of_length_le (by omega)], rfl⟩) h₁ h₂
      · exact (de₃ hc).perm hv₂ hp
    funext o k
    cases h : PMap.get b m₄.mem_access o k with
    | none => rfl
    | some p => exact absurd (by unfold Mem.perm; rw [h]; exact .perm_refl p) (none o k p)
  · obtain ⟨m₄', e, g⟩ := near F _ m' hs.near hF fun _ _ _ _ h => h.elim
    exact ⟨m₄', e, g.to_agree⟩
  · have hfX : Free X c lo hi := (Free.append.mp ((Free.before hv).mp (Free.settle.mp hfr))).2
    have k₁ : Still m m₂ c lo hi := (early _ (Pos.le_refl _)).still hv fun _ _ _ h => h
    have k₂ : Still m₃ m₄ c lo hi := (freed _ (Pos.le_refl _) hf).still hv fun _ _ _ h => h
    rcases mv₃ c lo hi (Pos.lt_le_trans hv hle) hfX with c₃ | ⟨k, q⟩
    · exact .inl ((k₁.counted c₃).still k₂)
    · refine .inr ⟨(k₁.trans k).trans k₂, fun o h₁ h₂ hw => ?_⟩
      rcases Writes.append.mp (Writes.before.mp (Writes.settle.mp hw)).1 with hw | hw
      · exact absurd hw (paramReads_writes _ _)
      · exact absurd (q o h₁ h₂ hw) Writes.nil

/-- The functions that a unit has after the passes. -/
def Plain (code : Block → Option C.fundef) : Prop :=
  ∀ b f, code b = some f → nested f.fd_body = []

/-- Every call by a budgeted oracle is local. -/
theorem call_local {code : Block → Option C.fundef} (hc : Plain code) :
    ∀ n, LocalOracle (call N Λ code n) calm
  | 0 => fun _ _ _ => .none
  | n+1 => fun b _ vs => by
      simp only [call]
      refine After.fixed fun f hf => After.fixed fun _ _ => ?_
      exact runFun_local (call_local hc n) (hc b f hf) n vs

end LCC.Cparser.CSemantics.Objects
