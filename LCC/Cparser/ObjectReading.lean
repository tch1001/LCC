/-
  Expressions that only read. They have the same value in every memory with
  the same permissions that holds the same bytes where they read. So such an
  expression can be evaluated after a call that has no conflict with it.
-/
import LCC.Cparser.ObjectLocalRun

namespace LCC.Mem

/-- `m'` has the permissions of `m`, and the bytes of `m` in `F`. It may have more blocks. -/
structure Held (F : Block → Int → Prop) (m m' : Mem) : Prop where
  access : ∀ b, PMap.get b m'.mem_access = PMap.get b m.mem_access
  contents : ∀ b o, valid_block m b → F b o →
    ZMap.get o (PMap.get b m'.mem_contents) = ZMap.get o (PMap.get b m.mem_contents)

namespace Held
variable {F W : Block → Int → Prop} {m m' : Mem}

theorem pointer (h : Held F m m') : valid_pointer m' = valid_pointer m := by
  funext b o; unfold valid_pointer perm; simp only [h.access]

theorem loadv (h : Held F m m') {c : MemoryChunk} {b : Block} {o : Ptrofs}
    (hF : ∀ i, POfs.unsigned o ≤ i → i < POfs.unsigned o + size_chunk c → F b i) :
    Mem.loadv c m' (.Vptr b o) = Mem.loadv c m (.Vptr b o) := by
  unfold Mem.loadv
  dsimp only
  unfold Mem.load
  have ha : valid_access m' c b (POfs.unsigned o) .Readable ↔ valid_access m c b (POfs.unsigned o) .Readable := by
    unfold valid_access range_perm perm; simp only [h.access]
  by_cases hv : valid_access m c b (POfs.unsigned o) .Readable
  · rw [if_pos hv, if_pos (ha.mpr hv)]
    rw [getN_exten _ _ _ _ fun i hi => h.contents b i
      (valid_access_valid_block m c b _ (valid_access_implies _ _ _ _ _ _ hv (by constructor)))
      (hF i hi.1 (by rw [size_chunk_conv]; exact hi.2))]
  · rw [if_neg hv, if_neg (mt ha.mp hv)]

/-- What a computation leaves untouched. Its new blocks are dead. -/
theorem of_frame (h : Frame m.nextblock W m m') (d : Dead m m') (hF : ∀ b o, F b o → ¬ W b o) :
    Held F m m' where
  access b := by
    by_cases hv : valid_block m b
    · exact h.access b hv
    · rw [d b hv]; exact (Dead.refl m b hv).symm
  contents b o hv hf := h.contents b o hv (hF b o hf)

end Held
end LCC.Mem

namespace LCC.Cparser.CSemantics.Objects
open Mem (Held valid_pointer)

def isRead : Access → Bool
  | .bytes .read _ _ _ => true
  | _ => false

theorem settle_reads {X : Log} (h : X.all isRead) : settle X = X := by
  refine (List.map_congr_left fun a ha => ?_).trans (List.map_id X)
  have := List.all_eq_true.mp h a ha
  cases a with
  | event => cases this
  | bytes k => cases k <;> first | rfl | cases this

theorem events_reads {X : Log} (h : X.all isRead) : events X = [] := by
  refine List.filterMap_eq_nil_iff.mpr fun a ha => ?_
  have := List.all_eq_true.mp h a ha
  cases a with
  | event => cases this
  | bytes => rfl

theorem span_reads (b : Block) (o : Ptrofs) (n : Int) : (span .read b o n).all isRead := rfl

/-- `c` continues a computation with the log `X`, and only reads. -/
def LooksAfter {α : Type} (X : Log) (c : Mem → Option (Out α)) : Prop :=
  ∀ m a m₁ L, c m = some (a, m₁, L) → m₁ = m ∧ (∀ b o, Reads X b o → Reads L b o) ∧
    (X.all isRead → L.all isRead) ∧
    ∀ F m', Held F m m' → (∀ b o, 0 ≤ o → Reads L b o → F b o) → c m' = some (a, m', L)

abbrev Looks {α : Type} (c : Mem → Option (Out α)) : Prop := LooksAfter [] c

variable {α β : Type} {X Y : Log}

theorem LooksAfter.none : LooksAfter X (fun _ => (Option.none : Option (Out α))) := fun _ _ _ _ h => nomatch h

theorem LooksAfter.done {a : α} {L : Log} (hr : ∀ b o, Reads X b o → Reads L b o)
    (hl : X.all isRead → L.all isRead) : LooksAfter X (fun m => some (a, m, L)) := by
  intro m a' m₁ L' h
  cases h
  exact ⟨rfl, hr, hl, fun _ _ _ _ => rfl⟩

theorem LooksAfter.bind {c : Mem → Option (Out α)} (hc : Looks c) {k : Out α → Option (Out β)}
    (hk : ∀ a Y, LooksAfter (X ++ Y) (fun m => k (a, m, Y))) : LooksAfter X (fun m => (c m).bind k) := by
  intro m b m₂ L h
  obtain ⟨⟨a, m₁, Y⟩, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rfl, -, hY, s₁⟩ := hc m a m₁ Y h₁
  obtain ⟨rfl, r₂, hL, s₂⟩ := hk a Y _ b m₂ L h₂
  refine ⟨rfl, fun b o h => r₂ b o (Reads.append.mpr (.inl h)), fun hX => hL ?_, fun F m' hs hr => ?_⟩
  · rw [List.all_append, hX, hY rfl]; rfl
  · exact Option.bind_eq_some_iff.mpr ⟨_, s₁ F m' hs fun b o ho h => hr b o ho (r₂ b o (Reads.append.mpr (.inr h))),
      s₂ F m' hs hr⟩

theorem LooksAfter.step {f : Mem → Option α} (hf : ∀ m m', valid_pointer m' = valid_pointer m → f m' = f m)
    {k : α → Mem → Option (Out β)} (hk : ∀ a, LooksAfter X (k a)) :
    LooksAfter X (fun m => (f m).bind fun a => k a m) := by
  intro m b m₁ L h
  obtain ⟨a, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e, r, l, s⟩ := hk a m b m₁ L h₂
  exact ⟨e, r, l, fun F m' hs hr => Option.bind_eq_some_iff.mpr ⟨a, (hf m m' hs.pointer).trans h₁, s F m' hs hr⟩⟩

theorem LooksAfter.fixed {r : Option α} {k : α → Mem → Option (Out β)}
    (hk : ∀ a, r = some a → LooksAfter X (k a)) : LooksAfter X (fun m => r.bind fun a => k a m) := by
  cases r with
  | none => exact .none
  | some a => exact hk a rfl

variable {K : Composites}

theorem LooksAfter.fetch {t : Ctypes.type} {i : Item} {k : Val × Log → Mem → Option (Out β)}
    (hk : ∀ v Y, LooksAfter (X ++ Y) (k (v, Y))) :
    LooksAfter X (fun m => (fetch K t m i).bind fun r => k r m) := by
  intro m b m₁ L h
  obtain ⟨⟨v, Y⟩, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e, r, l, s⟩ := hk v Y m b m₁ L h₂
  have hY : Y.all isRead := by
    unfold Objects.fetch at h₁
    split at h₁
    · cases h₁; rfl
    · obtain ⟨_, _, h₁⟩ := Option.bind_eq_some_iff.mp h₁
      obtain ⟨_, _, h₁⟩ := Option.bind_eq_some_iff.mp h₁
      cases h₁; rfl
    · split at h₁
      · obtain ⟨_, _, h₁⟩ := Option.bind_eq_some_iff.mp h₁
        obtain ⟨_, _, h₁⟩ := Option.bind_eq_some_iff.mp h₁
        obtain ⟨_, _, h₁⟩ := Option.bind_eq_some_iff.mp h₁
        cases h₁; rfl
      · cases h₁; rfl
      · cases h₁; rfl
      · contradiction
  refine ⟨e, fun b o h => r b o (Reads.append.mpr (.inl h)), fun hX => l (by rw [List.all_append, hX, hY]; rfl),
    fun F m' hs hr => Option.bind_eq_some_iff.mpr ⟨_, ?_, s F m' hs hr⟩⟩
  rw [← h₁]
  unfold Objects.fetch at h₁ ⊢
  split at h₁
  · rfl
  · obtain ⟨_, hv, h₁⟩ := Option.bind_eq_some_iff.mp h₁
    obtain ⟨x, hx, h₁⟩ := Option.bind_eq_some_iff.mp h₁
    cases h₁
    unfold carrier
    rw [hs.loadv fun i h₁ h₂ => hr _ i (Int.le_trans (I64.unsigned_range_2 _).1 h₁) (r _ i (Reads.append.mpr (.inr (Reads.span.mpr ⟨rfl, h₁, h₂⟩))))]
  · split at h₁
    · obtain ⟨_, hv, h₁⟩ := Option.bind_eq_some_iff.mp h₁
      obtain ⟨x, hx, h₁⟩ := Option.bind_eq_some_iff.mp h₁
      obtain ⟨_, _, h₁⟩ := Option.bind_eq_some_iff.mp h₁
      cases h₁
      rw [hs.loadv fun i h₁ h₂ => hr _ i (Int.le_trans (I64.unsigned_range_2 _).1 h₁) (r _ i (Reads.append.mpr (.inr (Reads.span.mpr ⟨rfl, h₁, h₂⟩))))]
    · rfl
    · rfl
    · contradiction

/-- The log of a finished computation, up to its order. -/
macro "looks" : tactic => `(tactic| exact .done
  (by intro b o; first | exact id | (simp only [Reads.append, Reads.settle, List.nil_append]; grind))
  (by intro h; first | exact h | (simp only [List.all_append, List.nil_append, Bool.and_eq_true] at h ⊢; first | exact h | (simp only [settle_reads, h, List.all_append, Bool.and_self, and_self]))))

theorem load_looks {t : Ctypes.type} {r : Mem → Option (Out Item)} (h : Looks r) :
    Looks (fun m => load K t (r m)) :=
  LooksAfter.bind h fun _ _ => LooksAfter.fetch fun _ _ => by looks

theorem rvalue_looks {t : Ctypes.type} {r : Mem → Option (Out Item)} (h : Looks r) :
    Looks (fun m => rvalue K t (r m)) := by
  refine LooksAfter.bind (load_looks h) fun _ _ => ?_
  simp only [use_bind]
  refine LooksAfter.fixed fun Z hZ => .done (fun _ _ h => Reads.append.mpr (.inl h)) fun h => ?_
  rw [List.nil_append] at h
  rw [List.all_append, h, Bool.true_and]
  refine List.all_eq_true.mpr fun a ha => ?_
  obtain ⟨_, _, rfl⟩ := look_reads hZ a ha
  rfl

/-! ## Expressions -/

/-- No calls and no assignments. -/
def reading : C.exp → Bool
  | .mk (.EConst _) _ | .mk (.ESizeof _) _ | .mk (.EAlignof _) _ | .mk (.EVar _) _ => true
  | .mk (.EUnop op e) _ =>
      (match Scalars.unary op with
        | .step .. => false
        | _ => true) && reading e
  | .mk (.ECast _ e) _ => reading e
  | .mk (.EBinop op a b _) _ =>
      (match Scalars.binary op with
        | .assign | .update _ => false
        | _ => true) && (reading a && reading b)
  | .mk (.EConditional c a b) _ => reading c && (reading a && reading b)
  | _ => false

theorem evalUnary_looks {op : C.unary_operator} {t : Ctypes.type} {r : Mem → Option (Out Item)}
    (hop : ∀ d b, Scalars.unary op ≠ .step d b) (h : Looks r) : Looks (fun m => evalUnary K op t (r m)) := by
  unfold evalUnary
  split
  · exact LooksAfter.bind (load_looks h) fun _ _ => LooksAfter.fixed fun _ _ => by looks
  · refine LooksAfter.bind h fun i _ => ?_
    cases i with
    | place => looks
    | _ => exact .none
  · refine LooksAfter.bind h fun i _ => ?_
    cases i with
    | place => exact LooksAfter.fixed fun _ _ => by looks
    | _ => exact .none
  · refine LooksAfter.bind (load_looks h) fun v _ => ?_
    cases v with
    | Vptr b o =>
      dsimp only
      split
      · exact LooksAfter.fixed fun _ _ => by looks
      · exact .none
    | _ => exact .none
  · split
    · exact LooksAfter.bind (rvalue_looks h) fun _ _ => LooksAfter.step (fun _ _ => (unary_same · ..)) fun _ => by looks
    · exact LooksAfter.bind (load_looks h) fun _ _ => by looks
    · rename_i h; exact absurd h (hop _ _)
    · exact .none

theorem evalSecond_looks {t : Ctypes.type} {r : Mem → Option (Out Item)} (h : Looks r) :
    LooksAfter X (fun m => evalSecond K t X (r m)) := by
  unfold evalSecond
  exact LooksAfter.bind (rvalue_looks h) fun _ _ => LooksAfter.step (fun _ _ => (bool_same · ..)) fun _ => by looks

theorem evalBinary_looks {op : C.binary_operator} {s t : Ctypes.type} {u : Option Ctypes.type}
    {l r : Mem → Option (Out Item)} (ha : Scalars.binary op ≠ .assign) (hu : ∀ q, Scalars.binary op ≠ .update q)
    (h : Looks l) (k : Looks r) : Looks (fun m => evalBinary K op s t u (l m) r) := by
  unfold evalBinary
  split
  · refine LooksAfter.bind (load_looks h) fun _ _ => LooksAfter.bind (rvalue_looks k) fun _ _ => ?_
    refine LooksAfter.fixed fun _ _ => LooksAfter.step (fun _ _ => (binary_same · ..)) fun _ => ?_
    exact LooksAfter.fixed fun _ _ => by looks
  · split
    · refine LooksAfter.bind (rvalue_looks h) fun _ _ => LooksAfter.bind (rvalue_looks k) fun _ _ => ?_
      exact LooksAfter.fixed fun _ _ => LooksAfter.step (fun _ _ => (binary_same · ..)) fun _ => by looks
    · refine LooksAfter.bind (load_looks h) fun _ _ => LooksAfter.bind (load_looks k) fun _ _ => ?_
      looks
    · refine LooksAfter.bind (rvalue_looks h) fun _ _ => LooksAfter.step (fun _ _ => (bool_same · ..)) fun b => ?_
      cases b
      · looks
      · exact evalSecond_looks k
    · refine LooksAfter.bind (rvalue_looks h) fun _ _ => LooksAfter.step (fun _ _ => (bool_same · ..)) fun b => ?_
      cases b
      · exact evalSecond_looks k
      · looks
    · rename_i h; exact absurd h ha
    · rename_i h; exact absurd h (hu _)
    · exact .none

theorem operand_looks {s t : Ctypes.type} {r : Mem → Option (Out Item)} (h : Looks r) :
    Looks (fun m => operand K s t (r m)) := by
  unfold operand
  split
  · exact rvalue_looks h
  · exact load_looks h

theorem converted_looks {s t : Ctypes.type} {r : Mem → Option (Out Item)} (h : Looks r) :
    Looks (fun m => converted K s t (r m)) := by
  unfold converted
  exact LooksAfter.bind (operand_looks h) fun _ _ => LooksAfter.step (fun _ _ => (cast_same · ..)) fun _ => by looks

theorem evalConditional_looks {q s t u : Ctypes.type} {c a b : Mem → Option (Out Item)}
    (h : Looks c) (ha : Looks a) (hb : Looks b) : Looks (fun m => evalConditional K q s t u (c m) a b) := by
  unfold evalConditional
  refine LooksAfter.bind (rvalue_looks h) fun _ _ => LooksAfter.step (fun _ _ => (bool_same · ..)) fun b => ?_
  cases b
  · exact LooksAfter.bind (converted_looks hb) fun _ _ => by looks
  · exact LooksAfter.bind (converted_looks ha) fun _ _ => by looks

theorem eval_looks {Γ : Ctx} : ∀ e, reading e → Looks (eval Γ · e)
  | .mk (.EConst c) _, _ => by
      cases c <;> simp only [eval] <;> first | exact .done (fun _ _ => id) id | exact LooksAfter.fixed fun _ _ => by looks
  | .mk (.ESizeof _) _, _ => by simp only [eval]; exact LooksAfter.fixed fun _ _ => by looks
  | .mk (.EAlignof _) _, _ => by simp only [eval]; exact LooksAfter.fixed fun _ _ => by looks
  | .mk (.EVar _) _, _ => by simp only [eval]; exact LooksAfter.fixed fun _ _ => by looks
  | .mk (.EUnop op e) _, h => by
      simp only [reading, Bool.and_eq_true] at h
      simp only [eval]
      exact LooksAfter.fixed fun _ _ => evalUnary_looks (fun _ _ he => by simp [he] at h) (eval_looks e h.2)
  | .mk (.EBinop op a b u) _, h => by
      simp only [reading, Bool.and_eq_true] at h
      simp only [eval]
      exact LooksAfter.fixed fun _ _ => LooksAfter.fixed fun _ _ => evalBinary_looks (fun he => by simp [he] at h)
        (fun _ he => by simp [he] at h) (eval_looks a h.2.1) (eval_looks b h.2.2)
  | .mk (.EConditional c a b) _, h => by
      simp only [reading, Bool.and_eq_true] at h
      simp only [eval]
      exact LooksAfter.fixed fun _ _ => LooksAfter.fixed fun _ _ => LooksAfter.fixed fun _ _ =>
        LooksAfter.fixed fun _ _ => evalConditional_looks (eval_looks c h.1) (eval_looks a h.2.1) (eval_looks b h.2.2)
  | .mk (.ECast t e) _, h => by
      simp only [reading] at h
      simp only [eval]
      exact LooksAfter.fixed fun _ _ => LooksAfter.fixed fun _ _ =>
        LooksAfter.bind (converted_looks (eval_looks e h)) fun _ _ => by dsimp only; looks

/-- The same memory with more blocks, which have no permissions. -/
def _root_.LCC.Mem.padded (m : Mem) (n : Block) (h : Pos.le m.nextblock n) : Mem :=
  { m with nextblock := n, nextblock_noaccess := fun b o k hb => m.nextblock_noaccess b o k fun hv => hb (Pos.lt_le_trans hv h) }

/-- An expression that only reads has the same value after a computation without
    a conflict, if it only looks at allocated blocks. The computation may allocate and free. -/
theorem eval_later {Γ : Ctx} {calm : Calm} (hφ : LocalOracle Γ.call calm) {a : C.exp} (ha : reading a)
    {i : Item} {m m₁ m₂ : Mem} {X Y : Log} (h : eval Γ m a = some (i, m₁, X))
    (hr : Mem.Rest (-margin) m.nextblock (Writes Y) m m₂) (hv : ∀ b o, Reads X b o → Mem.valid_block m b)
    (hXY : apart X Y) : m₁ = m ∧ X.all isRead ∧ eval Γ m₂ a = some (i, m₂, X) := by
  obtain ⟨rfl, -, hX, s⟩ := eval_looks a ha m i m₁ X h
  have h₁ := s (Reads X) (m₁.padded m₂.nextblock hr.next) ⟨fun _ => rfl, fun _ _ _ _ => rfl⟩ fun _ _ _ h => h
  have hw : ∀ b o, Reads X b o → ¬ Writes Y b o := fun b o h => (apart_bytes hXY).2 h
  obtain ⟨-, wX, -, -, -, l⟩ := eval_local hφ a _ _ _ _ h₁
  have nw : ∀ b o, ¬ Writes X b o := by
    rintro b o ⟨k, lo, hi, hk, h, -⟩
    have := List.all_eq_true.mp (hX rfl) _ h
    cases k <;> first | exact hk rfl | cases this
  obtain ⟨m₃, h₂, -⟩ := l (Reads X) m₂
    { next := rfl
      byte := fun b o h => hr.byte b o (hv b o h) (hw b o h)
      block := fun b h => hr.block b (hv b _ h) (hw b _ h)
      contents := fun b o _ h => hr.contents b o (hv b o h) (hw b o h) }
    fun b o h => h.resolve_right (nw b o)
  obtain ⟨rfl, -⟩ := eval_looks a ha _ _ _ _ h₂
  exact ⟨rfl, hX rfl, h₂⟩

end LCC.Cparser.CSemantics.Objects
