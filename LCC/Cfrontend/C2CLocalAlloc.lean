/-
  Construction of a local frame by the actual Cexec allocator.
  The proof also establishes success of freeing PTree.elements in the
  environment's enumeration order, irrespective of allocation order.
-/
import LCC.Cfrontend.C2CLocalStmt

namespace LCC.Cfrontend.C2CProof.Direct
open Cparser Ctypes Csyntax

structure Frame (e : Csem.env) (m : Mem) : Prop where
  access : ∀ i b ty, PTree.get i e = some (b, ty) →
    ty = type_int32s ∧ Mem.valid_access m .Mint32 b 0 .Freeable
  unique : ∀ i j b, PTree.get i e = some (b, type_int32s) →
    PTree.get j e = some (b, type_int32s) → i = j

variable {e : Csem.env} {m m' : Mem} {b : Block} {Γ : Scope} {ρ : CSemantics.Store}

theorem Frame.empty (m : Mem) : Frame Csem.empty_env m := by
  constructor <;> simp [Csem.empty_env, PTree.gempty]

theorem Frame.add (h : Frame e m) (i : Ident) (ha : Mem.alloc m 0 4 = (m', b)) :
    Frame (PTree.set i (b, type_int32s) e) m' := by
  have fresh : ∀ j, PTree.get j e ≠ some (b, type_int32s) := by
    intro j hj
    have ha' := (h.access j b _ hj).2
    exact Mem.fresh_block_alloc _ _ _ _ _ ha
      (Mem.valid_access_valid_block _ _ _ _ (Mem.valid_access_freeable_any _ _ _ _ _ ha'))
  constructor
  · intro j c ty hj
    by_cases he : j = i
    · subst j
      rw [PTree.gss] at hj
      cases hj
      exact ⟨rfl, Mem.valid_access_alloc_same _ _ _ _ _ ha _ _ (by decide)
        (by decide) (by decide)⟩
    · rw [PTree.gso _ _ _ _ he] at hj
      obtain ⟨ht, hp⟩ := h.access j c ty hj
      exact ⟨ht, Mem.valid_access_alloc_other _ _ _ _ _ ha _ _ _ _ hp⟩
  · intro j k c hj hk
    by_cases hji : j = i
    · subst j
      rw [PTree.gss] at hj
      cases hj
      apply Classical.byContradiction
      intro hne
      rw [PTree.gso _ _ _ _ (Ne.symm hne)] at hk
      exact fresh k hk
    · rw [PTree.gso _ _ _ _ hji] at hj
      by_cases hki : k = i
      · subst k
        rw [PTree.gss] at hk
        cases hk
        exact (fresh j hj).elim
      · rw [PTree.gso _ _ _ _ hki] at hk
        exact h.unique _ _ _ hj hk

def variables (Γ : Scope) : List (Ident × Ctypes.type) :=
  Γ.map fun x => (x.2, type_int32s)

theorem Frame.alloc (h : Frame e m) (ge : Csem.genv) (Γ : Scope) :
    let (e', m') := Cexec.do_alloc_variables ge e m (variables Γ)
    Frame e' m' ∧ ∀ i, i ∈ Γ.map Prod.snd ∨ (∃ b, PTree.get i e = some (b, type_int32s)) →
      ∃ b, PTree.get i e' = some (b, type_int32s) := by
  induction Γ generalizing e m with
  | nil =>
    exact ⟨h, fun _ hi => hi.resolve_left (by simp)⟩
  | cons p Γ ih =>
    obtain ⟨id, i⟩ := p
    let b := (Mem.alloc m 0 4).2
    have ha := h.add (m' := (Mem.alloc m 0 4).1) (b := b) i rfl
    obtain ⟨hf, hi⟩ := ih ha
    refine ⟨hf, ?_⟩
    intro j hj
    apply hi
    by_cases he : j = i
    · subst j
      exact .inr ⟨b, PTree.gss _ _ _⟩
    · rw [PTree.gso _ _ _ _ he]
      simpa [he] using hj

private theorem Frame.free_aux (h : Frame e m) (ge : Csem.genv)
    (xs : List (Ident × Block × Ctypes.type)) (hn : (xs.map Prod.fst).Nodup)
    (he : ∀ i b ty, (i, b, ty) ∈ xs → PTree.get i e = some (b, ty))
    (m₀ : Mem) (ha : ∀ i b ty, (i, b, ty) ∈ xs → Mem.valid_access m₀ .Mint32 b 0 .Freeable) :
    ∃ m₁, Mem.free_list m₀ (xs.map (Csem.block_of_binding ge)) = some m₁ := by
  induction xs generalizing m₀ with
  | nil => exact ⟨_, rfl⟩
  | cons p xs ih =>
    obtain ⟨i, b, ty⟩ := p
    have hb := he i b ty (.head _)
    obtain ⟨rfl, _⟩ := h.access _ _ _ hb
    have hp := ha i b _ (.head _)
    obtain ⟨m₁, hf⟩ := Mem.range_perm_free _ b 0 4 hp.1
    simp only [List.map_cons, List.nodup_cons] at hn
    change ∃ m₂, Mem.free_list m₀ ((b, 0, 4) :: xs.map (Csem.block_of_binding ge)) = some m₂
    rw [Mem.free_list, hf]
    refine ih hn.2 (fun j c t hx => he j c t (.tail _ hx)) m₁ ?_
    intro j c t hx
    have hc := he j c t (.tail _ hx)
    obtain ⟨rfl, _⟩ := h.access _ _ _ hc
    have hne : c ≠ b := by
      intro heq
      subst c
      have heq := h.unique i j b hb hc
      subst j
      exact hn.1 (List.mem_map.mpr ⟨_, hx, rfl⟩)
    exact Mem.valid_access_free_1 _ _ _ _ _ hf _ _ _ _ (ha j c _ (.tail _ hx)) (.inl hne)

theorem Frame.release (h : Frame e m) (ge : Csem.genv) :
    ∃ m', Mem.free_list m (Csem.blocks_of_env ge e) = some m' := by
  have nodup : ∀ {l : List Ident}, ListNorepet l → l.Nodup := by
    intro l hl
    induction hl with
    | nil => exact .nil
    | cons hnot _ ih =>
      exact .cons (fun a ha he => by subst a; exact hnot ha) ih
  exact h.free_aux ge (PTree.elements e) (nodup (PTree.elements_keys_norepet e))
    (fun i _ _ hx => PTree.elements_complete e i _ hx) m
    (fun i _ _ hx => (h.access _ _ _ (PTree.elements_complete e i _ hx)).2)

/-- Matching a stamp is equivalent to matching its allocated Csyntax name. -/
def Distinct (Γ : Scope) : Prop :=
  ∀ id i id' j, (id, i) ∈ Γ → (id', j) ∈ Γ → (id.stamp = id'.stamp ↔ i = j)

theorem initial_live (ge : Csem.genv) (m : Mem) (hd : Distinct Γ)
    (hr : ∀ n, CSemantics.read ρ n = none) :
    let (e', m') := Cexec.do_alloc_variables ge Csem.empty_env m (variables Γ)
    Live Γ ρ ge e' m' := by
  obtain ⟨hf, hi⟩ := (Frame.empty m).alloc ge Γ
  refine ⟨?_, ?_, ?_, hf.release ge⟩
  · intro id i h v hv
    rw [hr] at hv
    contradiction
  · intro id i h
    obtain ⟨b, hb⟩ := hi i (.inl (List.mem_map.mpr ⟨_, h, rfl⟩))
    exact ⟨_, hb, Mem.valid_access_freeable_any _ _ _ _ _ (hf.access _ _ _ hb).2⟩
  · intro id i b id' j c h h' hb hc
    rw [hd id i id' j h h']
    constructor
    · intro heq
      subst j
      cases hb.symm.trans hc
      rfl
    · intro heq
      subst c
      exact hf.unique _ _ _ hb hc

def localDecl (id : C.ident) : C.decl := .mk .Storage_auto id intTy none

def localMain (stamp : Nat) (ids : List C.ident) (s : C.stmt) : C.fundef :=
  { main stamp s with fd_locals := ids.map localDecl }

def localUnit (stamp : Nat) (loc : C.location) (ids : List C.ident) (s : C.stmt) : C.program :=
  [⟨.Gfundef (localMain stamp ids s), loc⟩]

def localEntry (Γ : Scope) (u : statement) : function :=
  { entry u with fn_vars := variables Γ }

theorem uninitialized {ids : List C.ident} {σ : CSemantics.Store}
    (h : (ids.map localDecl).foldlM CSemantics.enterLocal ρ = some σ)
    (hr : ∀ n, CSemantics.read ρ n = none) : ∀ n, CSemantics.read σ n = none := by
  induction ids generalizing ρ with
  | nil =>
    cases h
    exact hr
  | cons id ids ih =>
    simp only [List.map_cons, List.foldlM_cons, bind, Option.bind_eq_some_iff] at h
    obtain ⟨ρ', hd, hs⟩ := h
    apply ih hs
    unfold CSemantics.enterLocal at hd
    simp [localDecl, CSemantics.declare, intTy] at hd
    cases he : ρ.lookup id.stamp <;> rw [he] at hd <;> try contradiction
    cases hd
    intro n
    simp only [CSemantics.read, List.lookup]
    cases n == id.stamp
    · exact hr n
    · rfl

variable {s : C.stmt} {u : statement} {last : C.location} {r : Int32}
  {ids : List C.ident} {stamp : Nat} {loc : C.location}

theorem localUnit_eval (h : CSemantics.evalProgram (localUnit stamp loc ids s) = some r) :
    ∃ ρ, (∀ n, CSemantics.read ρ n = none) ∧
      CSemantics.evalStmt ρ s = some (.returned r) := by
  change (do
    let ρ ← (ids.map localDecl).foldlM CSemantics.enterLocal []
    let .returned v ← CSemantics.evalStmt ρ s | none
    return v) = some r at h
  simp only [bind, Option.bind_eq_some_iff] at h
  obtain ⟨ρ, hρ, out, he, h⟩ := h
  refine ⟨ρ, uninitialized hρ (fun _ => rfl), ?_⟩
  cases out <;> try contradiction
  cases h
  exact he

theorem LocalStmt.entry_eval (h : LocalStmt Γ s u last)
    (he : CSemantics.evalProgram (localUnit stamp loc ids s) = some r)
    (hd : Distinct Γ) (hn : (Γ.map Prod.snd).Nodup) (ge : Csem.genv) (m : Mem) :
    evalEntry ge m (localEntry Γ u) = some r := by
  obtain ⟨ρ, hr, hs⟩ := localUnit_eval he
  have hl := initial_live ge m hd hr
  obtain ⟨out, hv, ho⟩ := h.eval hl hs (localEntry Γ u) rfl
  cases ho
  have hvars : var_names (localEntry Γ u).fn_vars = Γ.map Prod.snd := by
    simp [localEntry, var_names, variables, Function.comp_def]
  unfold evalEntry
  rw [if_pos (by rw [hvars]; exact ⟨rfl, hn⟩)]
  change (match evalStmt ge (localEntry Γ u)
      (Cexec.do_alloc_variables ge Csem.empty_env m (variables Γ)).1
      (Cexec.do_alloc_variables ge Csem.empty_env m (variables Γ)).2 u with
    | some (.returned (.Vint x) _) => some x
    | _ => none) = some r
  rw [hv]

theorem LocalStmt.entry_exits [ExternalCalls] (h : LocalStmt Γ s u last)
    (he : CSemantics.evalProgram (localUnit stamp loc ids s) = some r)
    (hd : Distinct Γ) (hn : (Γ.map Prod.snd).Nodup) (ge : Csem.genv) (m : Mem) :
    Exits ge r (.Callstate (.Internal (localEntry Γ u)) [] .Kstop m) :=
  evalEntry_exits (h.entry_eval he hd hn ge m)

end LCC.Cfrontend.C2CProof.Direct
