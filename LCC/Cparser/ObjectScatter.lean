/-
  Literals in the initializer of a local object. For

      struct P p = (struct P){ x, y };

  the driver makes no object for the literal. It assigns `p.x = x` and
  `p.y = y`. This is the same if the values do not depend on `p`. Then `clear`
  holds: a value has no calls, no assignments and no pointer accesses, and it
  does not mention `p`. `scatter` makes these assignments.

  This file has the assignments and what is known of their parts: `spot` is
  the place of a part of an object, and a clear value reads other objects
  only.
-/
import LCC.Cparser.ObjectHide
import LCC.Cparser.ObjectHoist
import LCC.Cparser.ObjectReading

namespace LCC.Cparser.CSemantics.Objects.Temp
open Ctypes (access_mode)

variable (N : Names)

/-! ## The assignments -/

/-- A value that does not depend on the object `x`. -/
def clear (x : Nat) : C.exp → Bool
  | .mk (.EConst c) t => match c with
      | .CInt .. | .CFloat .. | .CEnum .. => true
      | _ => byReference N t
  | .mk (.ESizeof _) _ | .mk (.EAlignof _) _ => true
  | .mk (.EVar id) _ => id.stamp != x
  | .mk (.EUnop op e) _ => (match op with
      | .Oderef | .Oarrow _ => false
      | .Odot _ => fixed e
      | op => match Scalars.unary op with
        | .step .. => false
        | _ => true) && clear x e
  | .mk (.ECast _ e) _ => clear x e
  | .mk (.EBinop op a b _) _ => (match op with
      | .Oindex => false
      | op => match Scalars.binary op with
        | .value _ | .both | .either => true
        | _ => false) && (clear x a && clear x b)
  | .mk (.EConditional c a b) _ => clear x c && (clear x a && clear x b)
  | _ => false

/-- The offset of a part of the object `x`. -/
def spot (x : Nat) : C.exp → Option Ptrofs
  | .mk (.EVar id) _ => if id.stamp == x then some POfs.zero else none
  | .mk (.EUnop (.Odot f) e) _ =>
      match spot x e, N.type e.etyp with
      | some o, some t => match member N.toComposites f t .xH o with
        | some (.place _ q) => some q
        | _ => none
      | _, _ => none
  | .mk (.EBinop .Oindex e (.mk (.EConst (.CInt n k _)) u) _) _ =>
      match spot x e, N.type e.etyp, N.type u with
      | some o, some s, some t => match access_mode s, access_mode t with
        | .By_reference, .By_value _ =>
            match Cop.sem_binary_operation N.env .Oadd (.Vptr .xH o) s (Scalars.literal k n) t Mem.empty with
            | some (.Vptr _ q) => some q
            | _ => none
        | _, _ => none
      | _, _, _ => none
  | _ => none

/-- A part of `r`, given as a part of a variable. -/
def graft (r : C.exp) : C.exp → C.exp
  | .mk (.EUnop op e) t => .mk (.EUnop op (graft r e)) t
  | .mk (.EBinop op e i u) t => .mk (.EBinop op (graft r e) i u) t
  | _ => r

/-- An access of the type at the offset is aligned and in the address space. A
    structure is not empty. -/
def aligned (t : Ctypes.type) (o : Ptrofs) : Bool :=
  match access_mode t with
  | .By_value c => decide (align_chunk c ∣ POfs.unsigned o) &&
      decide (POfs.unsigned o + size_chunk c ≤ I64.modulus)
  | .By_copy => decide (Ctypes.alignof_blockcopy N.env t ∣ POfs.unsigned o) && decide (0 < N.toComposites.size t)
  | _ => false

/-- The part `p` of a literal has its place in the part `r` of `x`. -/
def placedAt (x : Nat) (r p : C.exp) : Bool :=
  match N.type p.etyp, spot N origin.stamp p, spot N x r, spot N x (graft r p) with
  | some s, some q, some d, some o =>
      N.type (graft r p).etyp == some s && POfs.unsigned o == POfs.unsigned d + POfs.unsigned q &&
        aligned N s o
  | _, _, _, _ => false

/-- A structure or union. -/
def isRecord (t : C.typ) : Bool :=
  match (N.type t).map access_mode with
  | some .By_copy => true
  | _ => false

/-- One assignment to the part `p`. A structure is copied from an object. -/
def leaf (x : Nat) (r p e : C.exp) : Option C.exp :=
  if placedAt N x r p && clear N x e && (!isRecord N p.etyp || fixed e) then some (gets (graft r p) e) else none

/-- A constant, perhaps with casts. -/
def constant : C.exp → Bool
  | .mk (.EConst _) _ => true
  | .mk (.ECast _ e) _ => constant e
  | _ => false

/-- The zeros of an array. Their assignments are those of `Names.zero`. -/
def zeroLeaf (x : Nat) (r : C.exp) : C.exp → Option C.exp
  | .mk (.EBinop .Oassign p e _) _ => if constant e then leaf N x r p e else none
  | _ => none

mutual
/-- The assignments to the part `r` of `x` for the part `p` of a literal. -/
def spread (x : Nat) (r p : C.exp) : C.init → Option (List C.exp)
  | .Init_single (.mk (.ECompound t i) _) =>
      if placedAt N x r p && N.type t == N.type p.etyp && isRecord N t then
        spread x (graft r p) (.mk (.EVar origin) t) i
      else none
  | .Init_single e => (leaf N x r p e).map ([·])
  | .Init_array is => match N.unroll p.etyp with
      | .TArray t (some n) _ => spreadElements x r p t n.toNat 0 is
      | _ => none
  | .Init_struct _ fs => spreadFields x r p fs
  | .Init_union _ f i => spread x r (dot p f) i
termination_by structural i => i

def spreadElements (x : Nat) (r p : C.exp) (t : C.typ) (n k : Nat) : List C.init → Option (List C.exp)
  | [] => match (List.range (n - k)).mapM fun i => N.zero t (index p (k + i) t) with
      | some zs => zs.flatten.mapM (zeroLeaf N x r)
      | none => none
  | i :: is => match spread x r (index p k t) i, spreadElements x r p t n (k + 1) is with
      | some es, some es' => some (es ++ es')
      | _, _ => none
termination_by structural is => is

def spreadFields (x : Nat) (r p : C.exp) : List (C.field × C.init) → Option (List C.exp)
  | [] => some []
  | (f, i) :: fs => match spread x r (dot p f) i, spreadFields x r p fs with
      | some es, some es' => some (es ++ es')
      | _, _ => none
termination_by structural fs => fs
end

/-- The part `p` of `x` has a place for the type `t`. -/
def laid (x : Nat) (p : C.exp) (t : C.typ) : Bool :=
  match N.type t, spot N x p with
  | some s, some o => aligned N s o
  | _, _ => false

/-- The assignments for a step that sets a part of `x` to a literal. -/
def scatter (x : Nat) : C.exp → Option (List C.exp)
  | .mk (.EBinop .Oassign p (.mk (.ECompound t i) _) _) _ =>
      if N.type t == N.type p.etyp && isRecord N t && laid N x p t then
        spread N x p (.mk (.EVar origin) t) i
      else none
  | _ => none

/-! ## Places -/

variable {N} {Γ : Ctx} {x : Nat} {b : Block}

theorem member_block {K : Composites} {f : String} {t : Ctypes.type} {b c d : Block} {o q : Ptrofs}
    (h : member K f t b o = some (.place d q)) : d = b ∧ member K f t c o = some (.place c q) := by
  unfold member at h ⊢
  split at h
  · obtain ⟨co, hco, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only
    rw [hco]
    dsimp only [Option.bind_eq_bind, Option.bind_some] at h ⊢
    split at h
    · cases h; exact ⟨rfl, rfl⟩
    · cases h
    · contradiction
  · obtain ⟨co, hco, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only
    rw [hco]
    dsimp only [Option.bind_eq_bind, Option.bind_some] at h ⊢
    split at h
    · cases h; exact ⟨rfl, rfl⟩
    · cases h
    · contradiction
  · contradiction

/-- The block of an object or bit-field. -/
def _root_.LCC.Cparser.CSemantics.Objects.Item.block : Item → Option Block
  | .place b _ | .bits b _ _ _ _ _ => some b
  | .value _ => none

theorem member_item {K : Composites} {f : String} {t : Ctypes.type} {b : Block} {o : Ptrofs} {i : Item}
    (h : member K f t b o = some i) : i.block = some b := by
  unfold member at h
  split at h
  all_goals
    first
    | contradiction
    | (obtain ⟨co, hco, h⟩ := Option.bind_eq_some_iff.mp h
       dsimp only at h
       split at h
       · cases h; rfl
       · cases h; rfl
       · contradiction)

theorem literal_number (k : C.ikind) (n : Int) : ∀ b o, Scalars.literal k n ≠ .Vptr b o := by
  intro b o; unfold Scalars.literal; split <;> exact nofun

theorem look_literal (t : Ctypes.type) (k : C.ikind) (n : Int) : look t (Scalars.literal k n) = some [] := by
  have h : (∃ i, Scalars.literal k n = .Vint i) ∨ ∃ i, Scalars.literal k n = .Vlong i := by
    unfold Scalars.literal
    split
    · exact .inr ⟨_, rfl⟩
    · exact .inl ⟨_, rfl⟩
  unfold look
  obtain ⟨_, h⟩ | ⟨_, h⟩ := h <;> rw [h] <;> split <;> rfl

theorem add_block {ce : Ctypes.composite_env} {s t : Ctypes.type} {v : Val} {b c d : Block} {o q : Ptrofs}
    {m m' : Mem} (hv : ∀ b o, v ≠ .Vptr b o)
    (h : Cop.sem_binary_operation ce .Oadd (.Vptr b o) s v t m = some (.Vptr d q)) :
    Cop.sem_binary_operation ce .Oadd (.Vptr c o) s v t m' = some (.Vptr c q) := by
  simp only [Cop.sem_binary_operation, Cop.sem_add] at h ⊢
  split at h
  · cases v <;> simp_all [Cop.sem_add_ptr_int]
  · cases v <;> simp_all [Cop.sem_add_ptr_long]
  · cases v <;> simp_all [Cop.sem_add_ptr_int]
  · cases v <;> simp_all [Cop.sem_add_ptr_long]
  · exfalso
    unfold Cop.sem_binarith at h
    dsimp only at h
    obtain ⟨v₁, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v₂, _, h⟩ := Option.bind_eq_some_iff.mp h
    split at h <;> cases h

/-- A part of an object is found in every memory at the same place. -/
theorem spot_eval (hx : Γ.find x = some b) : ∀ {e : C.exp} {q : Ptrofs}, spot Γ.names x e = some q →
    ∀ m, Objects.eval Γ m e = some (.place b q, m, [])
  | .mk (.EVar id) _, q, h, m => by
      simp only [spot] at h
      split at h
      · rename_i hi
        rw [beq_iff_eq] at hi
        cases h
        simp only [Objects.eval, hi, hx]; rfl
      · contradiction
  | .mk (.EUnop op e) _, q, h, m => by
      cases op with
      | Odot f =>
        simp only [spot] at h
        split at h
        · rename_i o t ho ht
          split at h
          · rename_i c q' hm
            cases h
            obtain ⟨-, hm⟩ := member_block (c := b) hm
            simp only [Objects.eval, spot_eval hx ho m, evalUnary, Ctx.type, ht, Option.bind_eq_bind,
              Option.bind_some, Item.base, hm]
            rfl
          · contradiction
        · contradiction
      | _ => simp [spot] at h
  | .mk (.EBinop op e i u) _, q, h, m => by
      cases op with
      | Oindex =>
        rcases i with ⟨d, ti⟩
        cases d with
        | EConst c => cases c with
          | CInt n k w =>
            simp only [spot] at h
            split at h
            · rename_i o s t ho hs ht
              split at h
              · rename_i chunk hs' ht'
                split at h
                · rename_i c q' ha
                  cases h
                  have ha := add_block (c := b) (m' := m) (literal_number _ _) ha
                  simp only [Objects.eval, spot_eval hx ho m, evalBinary, Ctx.type, hs, Option.bind_eq_bind,
                    Option.bind_some, rvalue, load, fetch, hs', show Γ.names.type (C.exp.mk _ ti).etyp = some t from ht]
                  simp only [Option.pure_def, Option.bind_some, use_bind, look_literal, guard, ha, pointer, List.append_nil]
                  rfl
                · contradiction
              · contradiction
            · contradiction
          | _ => simp [spot] at h
        | _ => simp [spot] at h
      | _ => simp [spot] at h
  | .mk (.EConst _) _, _, h, _ | .mk (.ESizeof _) _, _, h, _ | .mk (.EAlignof _) _, _, h, _
  | .mk (.ECast _ _) _, _, h, _ | .mk (.EConditional _ _ _) _, _, h, _ | .mk (.ECall _ _) _, _, h, _
  | .mk (.ECompound _ _) _, _, h, _ => by simp [spot] at h

/-! ## Values -/

/-- Without calls and literals the two semantics agree. -/
theorem eval_reading : ∀ {e : C.exp}, reading e → ∀ m, eval Γ m e = Objects.eval Γ m e
  | .mk (.EConst _) _, _, _ | .mk (.ESizeof _) _, _, _ | .mk (.EAlignof _) _, _, _
  | .mk (.EVar _) _, _, _ => by simp only [eval]
  | .mk (.EUnop _ e) _, h, m => by
      simp only [reading, Bool.and_eq_true] at h
      simp only [eval, Objects.eval, eval_reading h.2]
  | .mk (.ECast _ e) _, h, m => by
      simp only [reading] at h
      simp only [eval, Objects.eval, eval_reading h]
  | .mk (.EBinop _ a b _) _, h, m => by
      simp only [reading, Bool.and_eq_true] at h
      simp only [eval, Objects.eval, eval_reading h.2.1, eval_reading h.2.2]
  | .mk (.EConditional c a b) _, h, m => by
      simp only [reading, Bool.and_eq_true] at h
      simp only [eval, Objects.eval, eval_reading h.1, eval_reading h.2.1, eval_reading h.2.2]
  | .mk (.ECall _ _) _, h, _ | .mk (.ECompound _ _) _, h, _ => by simp [reading] at h

theorem clear_reading : ∀ {e : C.exp}, clear N x e → reading e
  | .mk (.EConst _) _, _ | .mk (.ESizeof _) _, _ | .mk (.EAlignof _) _, _ | .mk (.EVar _) _, _ => by
      simp only [reading]
  | .mk (.EUnop op e) _, h => by
      simp only [clear, Bool.and_eq_true] at h
      simp only [reading, clear_reading h.2, Bool.and_true]
      obtain ⟨h, -⟩ := h
      cases op <;> first | rfl | (simp [Scalars.unary] at h)
  | .mk (.ECast _ e) _, h => by
      simp only [clear] at h
      simp only [reading, clear_reading h]
  | .mk (.EBinop op a b _) _, h => by
      simp only [clear, Bool.and_eq_true] at h
      simp only [reading, clear_reading h.2.1, clear_reading h.2.2, Bool.and_true]
      obtain ⟨h, -⟩ := h
      cases op <;> first | rfl | (simp [Scalars.binary] at h)
  | .mk (.EConditional c a b) _, h => by
      simp only [clear, Bool.and_eq_true] at h
      simp only [reading, clear_reading h.1, clear_reading h.2.1, clear_reading h.2.2, Bool.and_true]
  | .mk (.ECall _ _) _, h | .mk (.ECompound _ _) _, h => by simp [clear] at h

/-- Nothing is read in the block `b`, and it is not the result. (A use of a
    pointer to `b` looks only at what lies before the block.) -/
def Avoids (b : Block) (r : Option (Out Item)) : Prop := ∀ i m X, r = some (i, m, X) →
  (∀ o, 0 ≤ o → ¬ Reads X b o) ∧ i.block ≠ some b

/-- The same for a value. -/
def Unread {α : Type} (b : Block) (r : Option (Out α)) : Prop := ∀ v m X, r = some (v, m, X) →
  ∀ o, 0 ≤ o → ¬ Reads X b o

variable {K : Composites} {r : Option (Out Item)} {t : Ctypes.type}

theorem Avoids.load (h : Avoids b r) : Unread b (load K t r) := by
  intro v m Z e o ho hr
  obtain ⟨⟨i, _, X⟩, h₁, e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨⟨w, Y⟩, h₂, e⟩ := Option.bind_eq_some_iff.mp e
  cases e
  obtain ⟨hX, hi⟩ := h _ _ _ h₁
  rcases Reads.append.mp hr with hr | hr
  · exact hX o ho hr
  · unfold fetch at h₂
    split at h₂
    · cases h₂; exact Reads.nil hr
    · obtain ⟨_, _, h₂⟩ := Option.bind_eq_some_iff.mp h₂
      obtain ⟨_, _, h₂⟩ := Option.bind_eq_some_iff.mp h₂
      cases h₂
      exact hi (congrArg some (Reads.span.mp hr).1)
    · rename_i c q
      have hc : c ≠ b := fun e => hi (congrArg some e)
      split at h₂
      · obtain ⟨_, _, h₂⟩ := Option.bind_eq_some_iff.mp h₂
        obtain ⟨_, _, h₂⟩ := Option.bind_eq_some_iff.mp h₂
        obtain ⟨_, _, h₂⟩ := Option.bind_eq_some_iff.mp h₂
        cases h₂
        exact hc (Reads.span.mp hr).1
      · cases h₂; exact Reads.nil hr
      · cases h₂; exact hc (Reads.span.mp hr).1
      · contradiction

theorem Avoids.rvalue (h : Avoids b r) : Unread b (rvalue K t r) := by
  intro v m Z e o ho hr
  obtain ⟨⟨i, _, X⟩, h₁, e⟩ := Option.bind_eq_some_iff.mp e
  rw [use_bind] at e
  obtain ⟨Y, h₂, e⟩ := Option.bind_eq_some_iff.mp e
  cases e
  rcases Reads.append.mp hr with hr | ⟨lo, hi, hr, _, h⟩
  · exact h.load _ _ _ h₁ o ho hr
  · obtain ⟨_, _, e⟩ := look_reads h₂ _ hr
    cases e; omega

theorem Avoids.none : Avoids b none := fun _ _ _ h => nomatch h

theorem Avoids.value {r : Option (Out Val)} (h : Unread b r) :
    Avoids b (r.bind fun o => some (.value o.1, o.2.1, o.2.2)) := by
  intro i m X e
  obtain ⟨⟨v, _, Y⟩, h₁, e⟩ := Option.bind_eq_some_iff.mp e
  cases e
  exact ⟨h _ _ _ h₁, nofun⟩

/-- The rest of a computation only adds a value. -/
theorem Avoids.after {α : Type} {r : Option (Out α)} (h : Unread b r) {k : Out α → Option (Out Item)}
    (hk : ∀ a m X i m' Y, r = some (a, m, X) → k (a, m, X) = some (i, m', Y) →
      (∀ o, 0 ≤ o → Reads Y b o → Reads X b o) ∧ ∃ v, i = .value v) : Avoids b (r.bind k) := by
  intro i m X e
  obtain ⟨⟨a, m₁, Y⟩, h₁, e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨hY, v, rfl⟩ := hk _ _ _ _ _ _ h₁ e
  exact ⟨fun o ho k => h _ _ _ h₁ o ho (hY o ho k), nofun⟩

theorem Unread.bind {α β : Type} {r : Option (Out α)} (h : Unread b r) {k : Out α → Option (Out β)}
    (hk : ∀ a m X, r = some (a, m, X) → ∀ v m' Y, k (a, m, X) = some (v, m', Y) →
      ∀ o, Reads Y b o → Reads X b o) : Unread b (r.bind k) := by
  intro v m X e o ho k
  obtain ⟨⟨a, m₁, Y⟩, h₁, e⟩ := Option.bind_eq_some_iff.mp e
  exact h _ _ _ h₁ o ho (hk _ _ _ h₁ _ _ _ e o k)

theorem Avoids.operand {s : Ctypes.type} (h : Avoids b r) : Unread b (operand K s t r) := by
  unfold Objects.operand
  split
  · exact h.rvalue
  · exact h.load

theorem Unread.converted {s : Ctypes.type} (h : Avoids b r) : Unread b (converted K s t r) := by
  refine h.operand.bind fun v m X _ w m' Y e o ho => ?_
  obtain ⟨_, _, e⟩ := Option.bind_eq_some_iff.mp e
  cases e; exact ho

theorem Avoids.second {X : Log} (hX : ∀ o, 0 ≤ o → ¬ Reads X b o) (h : Avoids b r) : Avoids b (evalSecond K t X r) := by
  intro i m Z e
  obtain ⟨⟨w, _, Y⟩, h₁, e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨_, _, e⟩ := Option.bind_eq_some_iff.mp e
  cases e
  refine ⟨fun o ho k => ?_, nofun⟩
  rcases Reads.append.mp k with k | k
  · exact hX o ho (Reads.settle.mp k)
  · exact h.rvalue _ _ _ h₁ o ho k

/-- A fixed expression is an object or a bit-field. -/
theorem fixed_place : ∀ {e : C.exp}, fixed e → ∀ {i}, Objects.eval Γ m e = some (i, m₁, X) → i.block.isSome
  | .mk (.EVar id) _, _, i, h => by
      simp only [Objects.eval] at h
      obtain ⟨c, _, h⟩ := Option.bind_eq_some_iff.mp h
      cases h; rfl
  | .mk (.EUnop (.Odot f) e) _, _, i, h => by
      simp only [Objects.eval] at h
      obtain ⟨t, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨j, _, Y⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨c, q⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨j, hj, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      rw [member_item hj]; rfl

/-- A clear value does not depend on the object: its evaluation reads only
    other objects. -/
theorem clear_avoids (hv : ∀ i c, i ≠ x → Γ.find i = some c → c ≠ b)
    (hl : ∀ c c', Γ.layout.literal c = some c' → c' ≠ b) : ∀ {e : C.exp}, clear Γ.names x e → ∀ m,
      Avoids b (Objects.eval Γ m e)
  | .mk (.EConst c) t, _, m => by
      intro i m' X e
      cases c <;> simp only [Objects.eval] at e
      · cases e; exact ⟨fun _ _ => Reads.nil, nofun⟩
      · obtain ⟨_, _, e⟩ := Option.bind_eq_some_iff.mp e
        cases e; exact ⟨fun _ _ => Reads.nil, nofun⟩
      · obtain ⟨c', hc, e⟩ := Option.bind_eq_some_iff.mp e
        cases e
        exact ⟨fun _ _ => Reads.nil, fun h => by cases h; exact hl _ _ hc rfl⟩
      · obtain ⟨c', hc, e⟩ := Option.bind_eq_some_iff.mp e
        cases e
        exact ⟨fun _ _ => Reads.nil, fun h => by cases h; exact hl _ _ hc rfl⟩
      · cases e; exact ⟨fun _ _ => Reads.nil, nofun⟩
  | .mk (.ESizeof _) _, _, m | .mk (.EAlignof _) _, _, m => by
      intro i m' X e
      simp only [Objects.eval] at e
      obtain ⟨_, _, e⟩ := Option.bind_eq_some_iff.mp e
      cases e; exact ⟨fun _ _ => Reads.nil, nofun⟩
  | .mk (.EVar id) _, h, m => by
      intro i m' X e
      simp only [clear, bne_iff_ne] at h
      simp only [Objects.eval] at e
      obtain ⟨c, hc, e⟩ := Option.bind_eq_some_iff.mp e
      cases e
      exact ⟨fun _ _ => Reads.nil, fun h' => by cases h'; exact hv _ _ h hc rfl⟩
  | .mk (.EUnop op e) _, h, m => by
      simp only [clear, Bool.and_eq_true] at h
      have ih := clear_avoids hv hl h.2 m
      simp only [Objects.eval]
      cases Γ.type e with
      | none => exact .none
      | some t =>
        simp only [Option.bind_eq_bind, Option.bind_some, evalUnary]
        split
        · simp at h
        · intro i m' X e
          obtain ⟨⟨j, _, Y⟩, h₁, e⟩ := Option.bind_eq_some_iff.mp e
          cases j with
          | value | bits => cases e
          | place => cases e; exact ⟨(ih _ _ _ h₁).1, nofun⟩
        · intro i m' X e
          obtain ⟨⟨j, _, Y⟩, h₁, e⟩ := Option.bind_eq_some_iff.mp e
          have hj := fixed_place (by simpa using h.1) h₁
          obtain ⟨⟨c, q⟩, hb, e⟩ := Option.bind_eq_some_iff.mp e
          cases j with
          | value => cases hj
          | bits => cases hb
          | place c q =>
            cases hb
            obtain ⟨j, hj, e⟩ := Option.bind_eq_some_iff.mp e
            cases e
            exact ⟨(ih _ _ _ h₁).1, fun e => (ih _ _ _ h₁).2 ((member_item hj).symm.trans e)⟩
        · simp at h
        · split
          · refine Avoids.after ih.rvalue fun v m X i m' Y _ e => ?_
            obtain ⟨_, _, e⟩ := Option.bind_eq_some_iff.mp e
            cases e; exact ⟨fun _ _ h => h, _, rfl⟩
          · refine Avoids.after ih.load fun v m X i m' Y _ e => ?_
            cases e; exact ⟨fun _ _ h => h, _, rfl⟩
          · rename_i hs; simp [hs] at h
          · exact .none
  | .mk (.ECast u e) _, h, m => by
      simp only [clear] at h
      have ih := clear_avoids hv hl h m
      simp only [Objects.eval]
      cases Γ.type e with
      | none => exact .none
      | some s => cases Γ.names.type u with
        | none => exact .none
        | some t => exact Avoids.value (Unread.converted ih)
  | .mk (.EBinop op a c u) _, h, m => by
      simp only [clear, Bool.and_eq_true] at h
      have iha := clear_avoids hv hl h.2.1
      have ihc := clear_avoids hv hl h.2.2
      simp only [Objects.eval]
      cases Γ.type a with
      | none => exact .none
      | some s => cases Γ.type c with
        | none => exact .none
        | some t =>
          simp only [Option.bind_eq_bind, Option.bind_some, evalBinary]
          split
          · simp at h
          · split
            · refine Avoids.after (iha m).rvalue fun v m₁ X i m' Y h₁ e => ?_
              obtain ⟨⟨w, _, Z⟩, h₂, e⟩ := Option.bind_eq_some_iff.mp e
              obtain ⟨_, _, e⟩ := Option.bind_eq_some_iff.mp e
              obtain ⟨_, _, e⟩ := Option.bind_eq_some_iff.mp e
              cases e
              exact ⟨fun o ho k => (Reads.append.mp k).elim id fun k => ((ihc m₁).rvalue _ _ _ h₂ o ho k).elim, _, rfl⟩
            · rename_i hs; simp [hs] at h
            · intro i m' X e
              obtain ⟨⟨v, m₁, Y⟩, h₁, e⟩ := Option.bind_eq_some_iff.mp e
              obtain ⟨d, _, e⟩ := Option.bind_eq_some_iff.mp e
              have hY := (iha m).rvalue _ _ _ h₁
              cases d
              · cases e
                exact ⟨fun o ho k => hY o ho (Reads.settle.mp k), nofun⟩
              · exact (ihc m₁).second hY _ _ _ e
            · intro i m' X e
              obtain ⟨⟨v, m₁, Y⟩, h₁, e⟩ := Option.bind_eq_some_iff.mp e
              obtain ⟨d, _, e⟩ := Option.bind_eq_some_iff.mp e
              have hY := (iha m).rvalue _ _ _ h₁
              cases d
              · exact (ihc m₁).second hY _ _ _ e
              · cases e
                exact ⟨fun o ho k => hY o ho (Reads.settle.mp k), nofun⟩
            · rename_i hs; simp [hs] at h
            · rename_i hs; simp [hs] at h
            · exact .none
  | .mk (.EConditional q a c) u, h, m => by
      simp only [clear, Bool.and_eq_true] at h
      have ihq := clear_avoids hv hl h.1
      have iha := clear_avoids hv hl h.2.1
      have ihc := clear_avoids hv hl h.2.2
      intro i m' X e
      simp only [Objects.eval] at e
      obtain ⟨tq, _, e⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨ta, _, e⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨tc, _, e⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨tu, _, e⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨⟨v, m₁, Y⟩, h₁, e⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨d, _, e⟩ := Option.bind_eq_some_iff.mp e
      have hY := (ihq m).rvalue _ _ _ h₁
      cases d <;>
      · obtain ⟨⟨w, _, Z⟩, h₂, e⟩ := Option.bind_eq_some_iff.mp e
        cases e
        refine ⟨fun o ho k => ?_, nofun⟩
        rcases Reads.append.mp k with k | k
        · exact hY o ho (Reads.settle.mp k)
        · first
          | exact Unread.converted (ihc m₁) _ _ _ h₂ o ho k
          | exact Unread.converted (iha m₁) _ _ _ h₂ o ho k
  | .mk (.ECall _ _) _, h, _ | .mk (.ECompound _ _) _, h, _ => by simp [clear] at h

end LCC.Cparser.CSemantics.Objects.Temp
