/-
  Unary plus on types narrower than `int`. C2C leaves the operator out, so
  that the operand of the converted tree has the narrow type, but Elab gives
  `+x` the type `int`. No operator of CompCert C tells the two apart, as long
  as an unsigned value is in the range of its type. `plain e` is `e` without
  such operators, and it has the same value.
-/
import LCC.Cparser.ObjectLocal
import LCC.Cparser.ObjectRun

namespace LCC.Cfrontend.C2CProof.Objects
open Cparser Ctypes Cop
open Cparser.CSemantics.Objects

/-- `v` means the same with the type `t` as with the type `int`. -/
def Promotes (t : Ctypes.type) (v : Val) : Prop :=
  ∃ sz sg a, t = .Tint sz sg a ∧ sz ≠ .I32 ∧
    (sg = .Unsigned → ∀ n, v = .Vint n → I32.unsigned n = I32.signed n)

variable {t : Ctypes.type} {v : Val}

theorem Promotes.conv (h : Promotes t v) : typeconv t = type_int32s := by
  obtain ⟨sz, sg, a, rfl, hs, _⟩ := h
  cases sz <;> first | rfl | exact absurd rfl hs

theorem Promotes.cast (h : Promotes t v) (u : Ctypes.type) (m : Mem) :
    sem_cast v t u m = sem_cast v type_int32s u m := by
  obtain ⟨sz, sg, a, rfl, _, hv⟩ := h
  have hv : sg = .Signed ∨ ∀ n, v = .Vint n → I32.unsigned n = I32.signed n := by
    cases sg
    · exact .inl rfl
    · exact .inr (hv rfl)
  rcases hv with rfl | hv
  · cases u with
    | Tfloat f => cases f <;> rfl
    | _ => rfl
  · cases v with
    | Vint n =>
      have hn := hv n rfl
      cases sg <;> cases u with
      | Tfloat f => cases f <;> simp [sem_cast, classify_cast, type_int32s, cast_int_float, cast_int_single,
          Float.of_int, Float.of_intu, Float32'.of_int, Float32'.of_intu, hn]
      | _ => simp [sem_cast, classify_cast, type_int32s, cast_int_long, hn, Archi.ptr64]
    | _ => cases u with
      | Tfloat f => cases f <;> rfl
      | _ => rfl

theorem Promotes.bool (h : Promotes t v) (m : Mem) : bool_val v t m = bool_val v type_int32s m := by
  unfold bool_val classify_bool; rw [h.conv]; rfl

theorem Promotes.unary (h : Promotes t v) (op : unary_operation) (m : Mem) :
    sem_unary_operation op v t m = sem_unary_operation op v type_int32s m := by
  have hb := h.bool m
  obtain ⟨sz, sg, a, rfl, hs, _⟩ := h
  cases op with
  | Onotbool => simp only [sem_unary_operation, sem_notbool, hb]
  | _ => cases sz <;> first | rfl | exact absurd rfl hs

theorem classify_left (h : Promotes t v) (u : Ctypes.type) :
    classify_binarith t u = classify_binarith type_int32s u := by
  obtain ⟨sz, sg, a, rfl, hs, _⟩ := h
  cases sz <;> first | exact absurd rfl hs | (
    cases u with
    | Tint sz' sg' => cases sz' <;> cases sg' <;> rfl
    | Tfloat f => cases f <;> rfl
    | Tlong s => cases s <;> rfl
    | _ => rfl)

theorem classify_right (h : Promotes t v) (u : Ctypes.type) :
    classify_binarith u t = classify_binarith u type_int32s := by
  obtain ⟨sz, sg, a, rfl, hs, _⟩ := h
  cases sz <;> first | exact absurd rfl hs | (
    cases u with
    | Tint sz' sg' => cases sz' <;> cases sg' <;> rfl
    | Tfloat f => cases f <;> rfl
    | Tlong s => cases s <;> rfl
    | _ => rfl)

/-- The operators ask for the converted type, or convert the operands. -/
theorem Promotes.left (h : Promotes t v) (ce : composite_env) (op : binary_operation) (w : Val)
    (u : Ctypes.type) (m : Mem) :
    sem_binary_operation ce op v t w u m = sem_binary_operation ce op v type_int32s w u m := by
  have hc : typeconv t = typeconv type_int32s := h.conv
  cases op <;> simp only [sem_binary_operation, sem_add, sem_sub, sem_mul, sem_div, sem_mod, sem_and,
    sem_or, sem_xor, sem_shl, sem_shr, sem_shift, sem_cmp, sem_binarith, classify_add, classify_sub,
    classify_shift, classify_cmp, hc, classify_left h, h.cast]

theorem Promotes.right (h : Promotes t v) (ce : composite_env) (op : binary_operation) (w : Val)
    (u : Ctypes.type) (m : Mem) :
    sem_binary_operation ce op w u v t m = sem_binary_operation ce op w u v type_int32s m := by
  have hc : typeconv t = typeconv type_int32s := h.conv
  cases op <;> simp only [sem_binary_operation, sem_add, sem_sub, sem_mul, sem_div, sem_mod, sem_and,
    sem_or, sem_xor, sem_shl, sem_shr, sem_shift, sem_cmp, sem_binarith, classify_add, classify_sub,
    classify_shift, classify_cmp, hc, classify_right h, h.cast]

/-! ## Values in the range of a narrow unsigned type -/

/-- A type narrower than `int`. -/
def narrow : Ctypes.type → Bool
  | .Tint .I32 _ _ => false
  | .Tint .. => true
  | _ => false

theorem ext_range {w : Nat} (hw : w ≤ 16) (n : Int32) :
    I32.unsigned (I32.zero_ext w n) = I32.signed (I32.zero_ext w n) := by
  refine (I32.signed_eq_unsigned _ ?_).symm
  rw [I32.zero_ext_mod]
  have h₁ := Int.emod_lt_of_pos (I32.unsigned n) (show (0 : Int) < 2 ^ w from Int.pow_pos (by decide))
  have h₂ : (2 : Int) ^ w ≤ 2 ^ 16 := by
    exact_mod_cast Nat.pow_le_pow_right (show 0 < 2 by decide) hw
  have h₃ : I32.max_signed = 2147483647 := by decide
  omega

theorem casted_range {sz : intsize} {n : Int32} (hs : sz ≠ .I32) (h : cast_int_int sz .Unsigned n = n) :
    I32.unsigned n = I32.signed n := by
  cases sz with
  | I32 => exact absurd rfl hs
  | I8 => rw [← h]; exact ext_range (by omega) _
  | I16 => rw [← h]; exact ext_range (by omega) _
  | IBool =>
    rw [← h]
    simp only [cast_int_int]
    split <;> decide

theorem cast_promotes {w : Val} {s : Ctypes.type} {m : Mem} (hn : narrow t = true)
    (h : sem_cast w s t m = some v) : Promotes t v := by
  have hc := cast_val_is_casted _ _ _ _ _ h
  cases t with
  | Tint sz sg a =>
    have hs : sz ≠ .I32 := by rintro rfl; cases hn
    refine ⟨sz, sg, a, rfl, hs, ?_⟩
    rintro rfl n rfl
    cases hc with
    | val_casted_int _ _ _ _ hc => exact casted_range hs hc
  | _ => cases hn

/-- An unsigned type narrower than `int` for a bit-field. -/
theorem member_range {sz sz' : intsize} {sg' : signedness} {a : attr} {pos width : Int}
    (hn : narrow (.Tint sz .Unsigned a) = true) (ht : Ctypes.type.Tint sz .Unsigned a = memberType sz' sg' width)
    (hf : fits sz' pos width = true) : width.toNat ≤ 16 ∧ (sz' = .IBool || sg' = .Unsigned) = true := by
  have hs : sz ≠ .I32 := by rintro rfl; cases hn
  simp only [memberType] at ht
  injection ht with h₁ h₂
  subst h₁
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at hf
  refine ⟨?_, ?_⟩
  · have := hf.1.2
    cases sz <;> simp only [bitsize_intsize] at this <;> first | exact absurd rfl hs | omega
  · split at h₂
    · cases h₂
    · simp [← h₂]

theorem fetch_promotes {K : Composites} {m : Mem} {i : Item} {Y : Log} (hn : narrow t = true)
    (hi : ∀ v, i ≠ .value v) (h : fetch K t m i = some (v, Y)) : Promotes t v := by
  cases t with
  | Tint sz sg a =>
    have hs : sz ≠ .I32 := by rintro rfl; cases hn
    refine ⟨sz, sg, a, rfl, hs, ?_⟩
    rintro rfl n rfl
    cases i with
    | value v => exact absurd rfl (hi v)
    | place b o =>
      have key : ∀ {chunk}, access_mode (.Tint sz .Unsigned a) = .By_value chunk →
          Mem.loadv chunk m (.Vptr b o) = some (.Vint n) := by
        intro chunk hm
        simp only [fetch, hm, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        obtain ⟨_, _, w, hl, _, _, h⟩ := h
        cases h; exact hl
      cases sz with
      | I32 => exact absurd rfl hs
      | _ =>
        have h := key rfl
        unfold Mem.loadv at h
        dsimp only at h
        split at h
        case isFalse => cases h
        have h := Mem.load_cast _ _ _ _ _ h
        first
          | (have h : n = I32.zero_ext 8 n := Val.Vint.inj h
             rw [h]; exact ext_range (by omega) _)
          | (have h : n = I32.zero_ext 16 n := Val.Vint.inj h
             rw [h]; exact ext_range (by omega) _)
          | (have h : Val.Vint n = Val.norm_bool (.Vint n) := h
             rcases Val.norm_bool_cases (.Vint n) with k | k | k <;> rw [k] at h <;> cases h <;> decide)
    | bits b o sz' sg' pos width =>
      obtain ⟨_, hg, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨c, _, h⟩ := Option.bind_eq_some_iff.mp h
      have hg : Ctypes.type.Tint sz .Unsigned a = memberType sz' sg' width ∧ fits sz' pos width = true := by
        simpa [guard] using hg
      obtain ⟨hw, hu⟩ := member_range hn hg.1 hg.2
      cases h
      simp only [bitfield_extract]
      rw [if_pos hu]
      exact ext_range hw _
  | _ => cases hn

theorem normal_promotes {sz : intsize} {sg : signedness} {pos width : Int} (n : Int32) (hn : narrow t = true)
    (ht : t = memberType sz sg width) (hf : fits sz pos width = true) :
    Promotes t (.Vint (bitfield_normalize sz sg width n)) := by
  cases t with
  | Tint sz' sg' a =>
    have hs : sz' ≠ .I32 := by rintro rfl; cases hn
    refine ⟨sz', sg', a, rfl, hs, ?_⟩
    rintro rfl k hk
    obtain ⟨hw, hu⟩ := member_range hn ht hf
    cases hk
    simp only [bitfield_normalize]
    rw [if_pos hu]
    exact ext_range hw _
  | _ => cases hn

/-- The value of an assignment is in the range of the type of the object. -/
theorem store_promotes {K : Composites} {m m' : Mem} {i : Item} {w : Val} {Z : Log} (hn : narrow t = true)
    (hi : ∀ b o sz sg pos width, i = .bits b o sz sg pos width → t = memberType sz sg width ∧ fits sz pos width = true)
    (hw : Promotes t w) (h : store K t i w m = some (v, m', Z)) : Promotes t v := by
  cases i with
  | value _ => cases h
  | place b o =>
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    cases h; exact hw
  | bits b o sz sg pos width =>
    obtain ⟨ht, hf⟩ := hi _ _ _ _ _ _ rfl
    cases w with
    | Vint n =>
      obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      cases h; exact normal_promotes n hn ht hf
    | _ => cases h

/-- What can be read from a bit-field says what it is. -/
theorem fetch_bits {K : Composites} {m : Mem} {i : Item} {Y : Log} (h : fetch K t m i = some (v, Y)) :
    ∀ b o sz sg pos width, i = .bits b o sz sg pos width → t = memberType sz sg width ∧ fits sz pos width = true := by
  rintro b o sz sg pos width rfl
  obtain ⟨_, hg, _⟩ := Option.bind_eq_some_iff.mp h
  simpa [guard] using hg

/-! ## Trees without the operator -/

/-- If the member `f` of `s` is a bit-field, then `t` is the type of its values. -/
def settles (K : Composites) (f : String) (s t : Ctypes.type) : Bool :=
  let ok (r : Res (Int × bitfield)) : Bool := match r with
    | .ok (_, .Bits sz sg pos width) => decide (t = memberType sz sg width) && fits sz pos width
    | _ => true
  match s with
  | .Tstruct i _ => (PTree.get i K.env).all fun co => ok (field_offset K.env (K.atom f) co.co_members)
  | .Tunion i _ => (PTree.get i K.env).all fun co => ok (union_field_offset K.env (K.atom f) co.co_members)
  | _ => true

/-- The object that this expression denotes has values of the type of the
    expression. For a bit-field they may be fewer. -/
def direct (N : Names) : C.exp → Bool
  | .mk (.EVar _) _ | .mk (.EUnop .Oderef _) _ | .mk (.EBinop .Oindex _ _ _) _ => true
  | .mk (.EUnop (.Odot f) a) t => match N.type a.etyp, N.type t with
    | some s, some t => settles N.toComposites f s t
    | _, _ => false
  | .mk (.EUnop (.Oarrow f) a) t => match (N.type a.etyp).map typeconv, N.type t with
    | some (.Tpointer s _), some t => settles N.toComposites f s t
    | _, _ => false
  | _ => false

/-- The value of this expression comes from an object, a conversion or a
    call, so it is in the range of its type. -/
def loaded (N : Names) : C.exp → Bool
  | .mk (.EVar _) _ => true
  | .mk (.EUnop op a) t => match op with
    | .Oderef | .Odot _ | .Oarrow _ => true
    | .Opreincr | .Opredecr | .Opostincr | .Opostdecr => decide (N.type a.etyp = N.type t)
    | _ => false
  | .mk (.EBinop op a b _) t => match op with
    | .Oindex => true
    | .Ocomma => decide (N.type b.etyp = N.type t) && loaded N b
    | .Oassign => direct N a && decide (N.type a.etyp = N.type t)
    | op => match Cparser.CSemantics.Scalars.binary op with
      | .update _ => decide (N.type a.etyp = N.type t)
      | _ => false
  | .mk (.EConditional ..) _ => true
  | .mk (.ECast u _) t => decide (N.type u = N.type t)
  | .mk (.ECall f _) t => match (N.type f.etyp).map classify_fun with
    | some (.fun_case_f _ r _) => decide (N.type t = some r)
    | _ => false
  | _ => false

/-- Functions return values in the range of the type of their results. -/
def Ranged (φ : Oracle) : Prop := ∀ {b : Block} {ts : List Ctypes.type} {t : Ctypes.type} {cc : CallingConvention}
  {vs : List Val} {m m' : Mem} {v : Val} {Z : Log}, narrow t = true →
    φ b (.Tfunction ts t cc) vs m = some (v, m', Z) → Promotes t v

/-- `+e` means the same as `e`, which has a type narrower than `int`. -/
def promotes (N : Names) (e : C.exp) : Bool :=
  match N.type e.etyp with
  | some (.Tint sz sg a) => narrow (.Tint sz sg a) && (sg == .Signed || loaded N e)
  | _ => false

mutual
/-- The expression without unary plus on types narrower than `int`. -/
def plain (N : Names) : C.exp → C.exp
  | .mk (.EUnop op a) ty =>
      if op = .Oplus ∧ N.type ty = some type_int32s ∧ promotes N (plain N a) = true then plain N a
      else .mk (.EUnop op (plain N a)) ty
  | .mk (.EBinop op a b u) ty =>
      -- A comma has the type of its second operand.
      .mk (.EBinop op (plain N a) (plain N b) u)
        (if op = .Ocomma ∧ N.type ty = some type_int32s ∧ promotes N (plain N b) = true then (plain N b).etyp else ty)
  | .mk (.EConditional c a b) ty => .mk (.EConditional (plain N c) (plain N a) (plain N b)) ty
  | .mk (.ECast u a) ty => .mk (.ECast u (plain N a)) ty
  | .mk (.ECall f as) ty => .mk (.ECall (plain N f) (plains N as)) ty
  | .mk (.EConst c) ty => .mk (.EConst c) ty
  | .mk (.ESizeof u) ty => .mk (.ESizeof u) ty
  | .mk (.EAlignof u) ty => .mk (.EAlignof u) ty
  | .mk (.EVar i) ty => .mk (.EVar i) ty
  | .mk (.ECompound u i) ty => .mk (.ECompound u i) ty

def plains (N : Names) : List C.exp → List C.exp
  | [] => []
  | a :: as => plain N a :: plains N as
end

/-- `v` as a value of type `t` instead of `s`. -/
def Operand (t s : Ctypes.type) (v : Val) : Prop := t = s ∨ s = type_int32s ∧ Promotes t v

variable {s : Ctypes.type}

theorem Operand.cast (h : Operand t s v) (u : Ctypes.type) (m : Mem) : sem_cast v t u m = sem_cast v s u m := by
  rcases h with rfl | ⟨rfl, h⟩
  · rfl
  · exact h.cast u m

theorem Operand.bool (h : Operand t s v) (m : Mem) : bool_val v t m = bool_val v s m := by
  rcases h with rfl | ⟨rfl, h⟩
  · rfl
  · exact h.bool m

theorem Operand.unary (h : Operand t s v) (op : unary_operation) (m : Mem) :
    sem_unary_operation op v t m = sem_unary_operation op v s m := by
  rcases h with rfl | ⟨rfl, h⟩
  · rfl
  · exact h.unary op m

theorem Operand.left (h : Operand t s v) (ce : composite_env) (op : binary_operation) (w : Val)
    (u : Ctypes.type) (m : Mem) :
    sem_binary_operation ce op v t w u m = sem_binary_operation ce op v s w u m := by
  rcases h with rfl | ⟨rfl, h⟩
  · rfl
  · exact h.left ce op w u m

theorem Operand.right (h : Operand t s v) (ce : composite_env) (op : binary_operation) (w : Val)
    (u : Ctypes.type) (m : Mem) :
    sem_binary_operation ce op w u v t m = sem_binary_operation ce op w u v s m := by
  rcases h with rfl | ⟨rfl, h⟩
  · rfl
  · exact h.right ce op w u m

/-- `b` gives the value of `a`, or the object that `a` denotes. -/
def Alike (Γ : Ctx) (a b : C.exp) : Prop :=
  (Γ.type b = Γ.type a ∧ ∀ m r, eval Γ m a = some r → eval Γ m b = some r) ∨
  ∃ t, Γ.type a = some type_int32s ∧ Γ.type b = some t ∧ narrow t = true ∧
    ∀ m i m₁ X, eval Γ m a = some (i, m₁, X) → ∃ v, i = .value v ∧ Promotes t v ∧
      load Γ.names.toComposites t (eval Γ m b) = some (v, m₁, X)

/-- What an operand gives to an operator. -/
def Gives (K : Composites) (s t : Ctypes.type) (r r' : Option (Out Item)) : Prop :=
  ∀ v m X, load K s r = some (v, m, X) → load K t r' = some (v, m, X) ∧ Operand t s v

theorem Operand.look (h : Operand t s v) : look t v = look s v := by
  rcases h with rfl | ⟨rfl, sz, sg, _, rfl, _⟩
  · rfl
  · unfold CSemantics.Objects.look; cases sz <;> cases sg <;> rfl

theorem Gives.value {K : Composites} {r r' : Option (Out Item)} (h : Gives K s t r r') {v : Val} {m : Mem} {X : Log}
    (hv : rvalue K s r = some (v, m, X)) : rvalue K t r' = some (v, m, X) ∧ Operand t s v := by
  obtain ⟨_, _, hl, hk, rfl⟩ := rvalue_iff.mp hv
  obtain ⟨hl', ho⟩ := h _ _ _ hl
  exact ⟨rvalue_iff.mpr ⟨_, _, hl', ho.look.trans hk, rfl⟩, ho⟩

theorem Gives.operand {K : Composites} {r r' : Option (Out Item)} (h : Gives K s t r r') {u : Ctypes.type} {v : Val}
    {m : Mem} {X : Log} (hv : operand K s u r = some (v, m, X)) :
    operand K t u r' = some (v, m, X) ∧ Operand t s v := by
  unfold CSemantics.Objects.operand at hv ⊢
  split
  · exact h.value (by simpa only [if_pos ‹_›] using hv)
  · exact h _ _ _ (by simpa only [if_neg ‹_›] using hv)

theorem bind_some {α β : Type} {r : Option α} {k : α → Option β} {y : β} (h : r >>= k = some y) :
    ∃ x, r = some x ∧ k x = some y := Option.bind_eq_some_iff.mp h

variable {Γ : Ctx} {a b : C.exp} {K : Composites} {r r' : Option (Out Item)}

theorem Alike.gives (h : Alike Γ a b) (hs : Γ.type a = some s) :
    ∃ t, Γ.type b = some t ∧ ∀ m, Gives Γ.names.toComposites s t (eval Γ m a) (eval Γ m b) := by
  rcases h with ⟨ht, he⟩ | ⟨t, ha, hb, _, he⟩
  · refine ⟨s, ht.trans hs, fun m v m₁ X hv => ⟨?_, .inl rfl⟩⟩
    obtain ⟨x, hx, hv⟩ := bind_some hv
    exact Option.bind_eq_some_iff.mpr ⟨x, he m x hx, hv⟩
  · cases ha.symm.trans hs
    refine ⟨t, hb, fun m v m₁ X hv => ?_⟩
    obtain ⟨⟨i, m₂, Y⟩, hx, hv⟩ := bind_some hv
    obtain ⟨w, rfl, hp, hw⟩ := he m _ _ _ hx
    cases hv
    rw [List.append_nil]
    exact ⟨hw, .inr ⟨rfl, hp⟩⟩

/-- The item itself, where it does not matter that it could be a value. -/
theorem Alike.item (h : Alike Γ a b) (hs : Γ.type a = some s) {m : Mem} {x : Out Item}
    (hx : eval Γ m a = some x) (hv : ∀ v, x.1 ≠ .value v) : Γ.type b = some s ∧ eval Γ m b = some x := by
  rcases h with ⟨ht, he⟩ | ⟨t, ha, hb, _, he⟩
  · exact ⟨ht.trans hs, he m x hx⟩
  · obtain ⟨v, h, _⟩ := he m _ _ _ hx
    exact absurd h (hv v)

theorem store_value {t : Ctypes.type} {v w : Val} {m : Mem} : store K t (.value v) w m = none := rfl

theorem unary_alike {op : C.unary_operator} {y : Out Item} {m : Mem} (h : Alike Γ a b) (hs : Γ.type a = some s)
    (hy : evalUnary Γ.names.toComposites op s (eval Γ m a) = some y) :
    ∃ t, Γ.type b = some t ∧ evalUnary Γ.names.toComposites op t (eval Γ m b) = some y := by
  obtain ⟨t, ht, hg⟩ := h.gives hs
  have hg := hg m
  have item : (∀ x, eval Γ m a = some x → ∀ v, x.1 ≠ .value v) → eval Γ m a ≠ none →
      ∃ t, Γ.type b = some t ∧ evalUnary Γ.names.toComposites op t (eval Γ m b) = some y := by
    intro hv hn
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hn
    obtain ⟨h₁, h₂⟩ := h.item hs hx (hv x hx)
    exact ⟨s, h₁, by rw [h₂, ← hx]; exact hy⟩
  have value : ∀ {u}, Cparser.CSemantics.Scalars.unary op = .value u →
      (∀ t r, evalUnary Γ.names.toComposites op t r = do
        let (v, m, X) ← rvalue Γ.names.toComposites t r
        return (.value (← Cop.sem_unary_operation u v t m), m, X)) →
      ∃ t, Γ.type b = some t ∧ evalUnary Γ.names.toComposites op t (eval Γ m b) = some y := by
    intro u _ hu
    rw [hu] at hy
    obtain ⟨⟨v, m₁, X⟩, hv, hy⟩ := bind_some hy
    obtain ⟨hv', ho⟩ := hg.value hv
    refine ⟨t, ht, ?_⟩
    rw [hu, hv']
    simp only [Option.bind_eq_bind, Option.bind_some, ho.unary]
    exact hy
  have step : ∀ {d} {f : Bool}, (∀ t r, evalUnary Γ.names.toComposites op t r = do
        let (i, m, X) ← r
        let (old, Y) ← fetch Γ.names.toComposites t m i
        let new ← stepped Γ.names.toComposites d old t m
        let (new, m, Z) ← store Γ.names.toComposites t i new m
        guard (apart (effects X) Z)
        return (.value (if f then new else old), m, X ++ Y ++ Z)) →
      ∃ t, Γ.type b = some t ∧ evalUnary Γ.names.toComposites op t (eval Γ m b) = some y := by
    intro d f hu
    refine item ?_ (by rintro hn; rw [hu, hn] at hy; cases hy)
    rintro ⟨i, m₁, X⟩ hx v rfl
    rw [hu, hx] at hy
    obtain ⟨_, h₀, hy⟩ := bind_some hy
    cases h₀
    obtain ⟨_, _, hy⟩ := bind_some hy
    obtain ⟨_, _, hy⟩ := bind_some hy
    obtain ⟨_, hn, _⟩ := bind_some hy
    cases hn
  cases op with
  | Oderef =>
    obtain ⟨⟨v, m₁, X⟩, hv, hy⟩ := bind_some hy
    obtain ⟨hv', _⟩ := hg _ _ _ hv
    refine ⟨t, ht, ?_⟩
    simp only [evalUnary, hv', Option.bind_eq_bind, Option.bind_some]
    exact hy
  | Oaddrof =>
    refine item ?_ (by rintro hn; rw [hn] at hy; cases hy)
    rintro ⟨i, m₁, X⟩ hx v rfl
    rw [hx] at hy
    cases hy
  | Odot f =>
    obtain ⟨x, hx, _⟩ := bind_some hy
    rcases h with ⟨ht, he⟩ | ⟨t, ha, _⟩
    · exact ⟨s, ht.trans hs, by rw [he m x hx, ← hx]; exact hy⟩
    · cases ha.symm.trans hs
      obtain ⟨_, _, hy⟩ := bind_some hy
      obtain ⟨_, _, hy⟩ := bind_some hy
      obtain ⟨_, hy, _⟩ := bind_some hy
      cases hy
  | Oarrow f =>
    obtain ⟨⟨v, m₁, X⟩, hv, hy⟩ := bind_some hy
    obtain ⟨hv', ho⟩ := hg _ _ _ hv
    refine ⟨t, ht, ?_⟩
    simp only [evalUnary, hv', Option.bind_eq_bind, Option.bind_some]
    rcases ho with rfl | ⟨rfl, ho⟩
    · exact hy
    · cases v <;> cases hy
  | Oplus =>
    obtain ⟨⟨v, m₁, X⟩, hv, hy⟩ := bind_some hy
    obtain ⟨hv', _⟩ := hg _ _ _ hv
    refine ⟨t, ht, ?_⟩
    simp only [evalUnary, Cparser.CSemantics.Scalars.unary, hv', Option.bind_eq_bind, Option.bind_some]
    exact hy
  | Ominus | Olognot | Onot => exact value rfl fun _ _ => rfl
  | Opreincr | Opredecr | Opostincr | Opostdecr => exact step fun _ _ => rfl

/-- The second operand, which is evaluated later. -/
theorem binary_right {op : C.binary_operator} {s t t' : Ctypes.type} {u : Option Ctypes.type}
    {l : Option (Out Item)} {r r' : Mem → Option (Out Item)} {y : Out Item}
    (hg : ∀ m, Gives K t t' (r m) (r' m)) (hy : evalBinary K op s t u l r = some y) :
    evalBinary K op s t' u l r' = some y := by
  have second : ∀ {X m} {y : Out Item}, evalSecond K t X (r m) = some y → evalSecond K t' X (r' m) = some y := by
    intro X m y hy
    obtain ⟨⟨w, m₂, Y⟩, hw, hy⟩ := bind_some hy
    obtain ⟨hw', ho⟩ := (hg _).value hw
    simp only [evalSecond, hw', Option.bind_eq_bind, Option.bind_some, ho.bool]
    exact hy
  have value : ∀ {o}, (∀ t r, evalBinary K op s t u l r = do
        let (v, m, X) ← rvalue K s l
        let (w, m, Y) ← rvalue K t (r m)
        guard (apart X Y)
        return (.value (← Cop.sem_binary_operation K.env o v s w t m), m, X ++ Y)) →
      evalBinary K op s t' u l r' = some y := by
    intro o hu
    rw [hu] at hy ⊢
    obtain ⟨⟨v, m₁, X⟩, hv, hy⟩ := bind_some hy
    obtain ⟨⟨w, m₂, Y⟩, hw, hy⟩ := bind_some hy
    obtain ⟨hw', ho⟩ := (hg _).value hw
    simp only [hv, hw', Option.bind_eq_bind, Option.bind_some, ho.right]
    exact hy
  have update : ∀ {q}, (∀ t r, evalBinary K op s t u l r = do
          let (i, m, X) ← l
          let (v, m, Y) ← rvalue K t (r m)
          let (old, R) ← fetch K s m i
          guard (apart (X ++ R) Y)
          let w ← Cop.sem_cast (← Cop.sem_binary_operation K.env q old s v t m) (← u) s m
          let (w, m, Z) ← store K s i w m
          guard (apart (effects (X ++ Y)) Z)
          return (.value w, m, X ++ R ++ Y ++ Z)) →
      evalBinary K op s t' u l r' = some y := by
    intro o hu
    rw [hu] at hy ⊢
    obtain ⟨⟨i, m₁, X⟩, hv, hy⟩ := bind_some hy
    obtain ⟨⟨w, m₂, Y⟩, hw, hy⟩ := bind_some hy
    obtain ⟨hw', ho⟩ := (hg _).value hw
    simp only [hv, hw', Option.bind_eq_bind, Option.bind_some, ho.right]
    exact hy
  cases op with
  | Oindex =>
    obtain ⟨⟨v, m₁, X⟩, hv, hy⟩ := bind_some hy
    obtain ⟨⟨w, m₂, Y⟩, hw, hy⟩ := bind_some hy
    obtain ⟨hw', ho⟩ := (hg _).value hw
    simp only [evalBinary, hv, hw', Option.bind_eq_bind, Option.bind_some, ho.right]
    exact hy
  | Ocomma =>
    obtain ⟨⟨v, m₁, X⟩, hv, hy⟩ := bind_some hy
    obtain ⟨⟨w, m₂, Y⟩, hw, hy⟩ := bind_some hy
    obtain ⟨hw', ho⟩ := hg _ _ _ _ hw
    simp only [evalBinary, Cparser.CSemantics.Scalars.binary, hv, hw', Option.bind_eq_bind, Option.bind_some]
    exact hy
  | Oassign =>
    obtain ⟨⟨i, m₁, X⟩, hv, hy⟩ := bind_some hy
    obtain ⟨⟨w, m₂, Y⟩, hw, hy⟩ := bind_some hy
    obtain ⟨hw', ho⟩ := (hg _).value hw
    simp only [evalBinary, Cparser.CSemantics.Scalars.binary, hv, hw', Option.bind_eq_bind, Option.bind_some,
      ho.cast]
    exact hy
  | Ologand | Ologor =>
    obtain ⟨⟨v, m₁, X⟩, hv, hy⟩ := bind_some hy
    obtain ⟨c, hc, hy⟩ := bind_some hy
    simp only [evalBinary, Cparser.CSemantics.Scalars.binary, hv, hc, Option.bind_eq_bind, Option.bind_some]
    cases c <;> first | exact hy | exact second hy
  | Oadd | Osub | Omul | Odiv | Omod | Oand | Oor | Oxor | Oshl | Oshr | Oeq | One | Olt | Ogt | Ole | Oge =>
    exact value fun _ _ => rfl
  | _ => exact update fun _ _ => rfl

/-- The first operand. -/
theorem binary_left {op : C.binary_operator} {t : Ctypes.type} {u : Option Ctypes.type} {m : Mem}
    {r : Mem → Option (Out Item)} {y : Out Item} (h : Alike Γ a b) (hs : Γ.type a = some s)
    (hy : evalBinary Γ.names.toComposites op s t u (eval Γ m a) r = some y) :
    ∃ s', Γ.type b = some s' ∧ evalBinary Γ.names.toComposites op s' t u (eval Γ m b) r = some y := by
  obtain ⟨s', ht, hg⟩ := h.gives hs
  have hg := hg m
  have item : (∀ x, eval Γ m a = some x → ∀ v, x.1 ≠ .value v) → eval Γ m a ≠ none →
      ∃ s', Γ.type b = some s' ∧ evalBinary Γ.names.toComposites op s' t u (eval Γ m b) r = some y := by
    intro hv hn
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hn
    obtain ⟨h₁, h₂⟩ := h.item hs hx (hv x hx)
    exact ⟨s, h₁, by rw [h₂, ← hx]; exact hy⟩
  have value : ∀ {o}, (∀ s l, evalBinary Γ.names.toComposites op s t u l r = do
        let (v, m, X) ← rvalue Γ.names.toComposites s l
        let (w, m, Y) ← rvalue Γ.names.toComposites t (r m)
        guard (apart X Y)
        return (.value (← Cop.sem_binary_operation Γ.names.toComposites.env o v s w t m), m, X ++ Y)) →
      ∃ s', Γ.type b = some s' ∧ evalBinary Γ.names.toComposites op s' t u (eval Γ m b) r = some y := by
    intro o hu
    refine ⟨s', ht, ?_⟩
    rw [hu] at hy ⊢
    obtain ⟨⟨v, m₁, X⟩, hv, hy⟩ := bind_some hy
    obtain ⟨hv', ho⟩ := hg.value hv
    simp only [hv', Option.bind_eq_bind, Option.bind_some, ho.left]
    exact hy
  have update : ∀ {q}, (∀ s l, evalBinary Γ.names.toComposites op s t u l r = do
          let (i, m, X) ← l
          let (v, m, Y) ← rvalue Γ.names.toComposites t (r m)
          let (old, R) ← fetch Γ.names.toComposites s m i
          guard (apart (X ++ R) Y)
          let w ← Cop.sem_cast (← Cop.sem_binary_operation Γ.names.toComposites.env q old s v t m) (← u) s m
          let (w, m, Z) ← store Γ.names.toComposites s i w m
          guard (apart (effects (X ++ Y)) Z)
          return (.value w, m, X ++ R ++ Y ++ Z)) →
      ∃ s', Γ.type b = some s' ∧ evalBinary Γ.names.toComposites op s' t u (eval Γ m b) r = some y := by
    intro o hu
    refine item ?_ (by rintro hn; rw [hu, hn] at hy; cases hy)
    rintro ⟨i, m₁, X⟩ hx v rfl
    rw [hu, hx] at hy
    obtain ⟨_, h₀, hy⟩ := bind_some hy
    cases h₀
    obtain ⟨_, _, hy⟩ := bind_some hy
    obtain ⟨_, _, hy⟩ := bind_some hy
    obtain ⟨_, _, hy⟩ := bind_some hy
    obtain ⟨_, _, hy⟩ := bind_some hy
    obtain ⟨_, _, hy⟩ := bind_some hy
    obtain ⟨_, _, hy⟩ := bind_some hy
    obtain ⟨_, hn, _⟩ := bind_some hy
    cases hn
  cases op with
  | Oindex =>
    refine ⟨s', ht, ?_⟩
    obtain ⟨⟨v, m₁, X⟩, hv, hy⟩ := bind_some hy
    obtain ⟨hv', ho⟩ := hg _ _ _ hv
    simp only [evalBinary, hv', Option.bind_eq_bind, Option.bind_some, ho.left]
    exact hy
  | Ocomma =>
    refine ⟨s', ht, ?_⟩
    obtain ⟨⟨v, m₁, X⟩, hv, hy⟩ := bind_some hy
    obtain ⟨hv', _⟩ := hg _ _ _ hv
    simp only [evalBinary, Cparser.CSemantics.Scalars.binary, hv', Option.bind_eq_bind, Option.bind_some]
    exact hy
  | Ologand | Ologor =>
    refine ⟨s', ht, ?_⟩
    obtain ⟨⟨v, m₁, X⟩, hv, hy⟩ := bind_some hy
    obtain ⟨hv', ho⟩ := hg.value hv
    simp only [evalBinary, Cparser.CSemantics.Scalars.binary, hv', Option.bind_eq_bind, Option.bind_some, ho.bool]
    exact hy
  | Oassign =>
    refine item ?_ (by rintro hn; rw [hn] at hy; cases hy)
    rintro ⟨i, m₁, X⟩ hx v rfl
    rw [hx] at hy
    obtain ⟨_, h₀, hy⟩ := bind_some hy
    cases h₀
    obtain ⟨_, _, hy⟩ := bind_some hy
    obtain ⟨_, _, hy⟩ := bind_some hy
    obtain ⟨_, _, hy⟩ := bind_some hy
    obtain ⟨_, hn, _⟩ := bind_some hy
    cases hn
  | Oadd | Osub | Omul | Odiv | Omod | Oand | Oor | Oxor | Oshl | Oshr | Oeq | One | Olt | Ogt | Ole | Oge =>
    exact value fun _ _ => rfl
  | _ => exact update fun _ _ => rfl

theorem Gives.converted {t t' u : Ctypes.type} {w : Out Val} (h : Gives K t t' r r')
    (hw : converted K t u r = some w) : converted K t' u r' = some w := by
  obtain ⟨⟨v, m, X⟩, hv, hw⟩ := bind_some hw
  obtain ⟨hv', ho⟩ := h.operand hv
  simp only [Cparser.CSemantics.Objects.converted, hv', Option.bind_eq_bind, Option.bind_some, ho.cast]
  exact hw

theorem conditional_alike {q s t q' s' t' u : Ctypes.type} {c c' : Option (Out Item)}
    {f g f' g' : Mem → Option (Out Item)} {y : Out Item} (hc : Gives K q q' c c')
    (hf : ∀ m, Gives K s s' (f m) (f' m)) (hg : ∀ m, Gives K t t' (g m) (g' m))
    (hy : evalConditional K q s t u c f g = some y) : evalConditional K q' s' t' u c' f' g' = some y := by
  obtain ⟨⟨v, m, X⟩, hv, hy⟩ := bind_some hy
  obtain ⟨d, hd, hy⟩ := bind_some hy
  obtain ⟨hv', ho⟩ := hc.value hv
  simp only [evalConditional, hv', Option.bind_eq_bind, Option.bind_some, ho.bool, hd]
  dsimp only at hy
  cases d
  · obtain ⟨w, hw, hy⟩ := bind_some hy
    simp only [Bool.false_eq_true, if_false] at hw ⊢
    rw [(hg m).converted hw]
    exact hy
  · obtain ⟨w, hw, hy⟩ := bind_some hy
    simp only [if_true] at hw ⊢
    rw [(hf m).converted hw]
    exact hy

theorem call_alike {φ : Oracle} {s t : Ctypes.type} {args args' : Mem → List Ctypes.type → Option (Out (List Val))}
    {y : Out Item} (hf : Gives K s t r r') (ha : ∀ m ts x, args m ts = some x → args' m ts = some x)
    (hy : evalCall K φ s r args = some y) : evalCall K φ t r' args' = some y := by
  obtain ⟨⟨v, m, X⟩, hv, hy⟩ := bind_some hy
  obtain ⟨hv', ho⟩ := hf _ _ _ hv
  cases v with
  | Vptr b o =>
    simp only [evalCall, hv', Option.bind_eq_bind, Option.bind_some]
    obtain ⟨_, h₁, hy⟩ := bind_some hy
    rcases ho with rfl | ⟨rfl, _⟩
    · simp only [h₁, Option.bind_some]
      split at hy <;> try contradiction
      obtain ⟨x, hx, hy⟩ := bind_some hy
      simp only [ha _ _ _ hx, Option.bind_some]
      exact hy
    · cases hy
  | _ => cases hy

theorem member_place {f : String} {b : Block} {o : Ptrofs} {i : Item} (h : Cparser.CSemantics.Objects.member K f t b o = some i) :
    ∀ v, i ≠ .value v := by
  rintro v rfl
  unfold Cparser.CSemantics.Objects.member at h
  dsimp only at h
  split at h <;> try contradiction
  all_goals
    obtain ⟨_, _, h⟩ := bind_some h
    split at h <;> cases h

theorem settles_bits {K : Composites} {f : String} {s : Ctypes.type} (h : settles K f s t = true) {b : Block} {o : Ptrofs}
    {i : Item} (hi : Cparser.CSemantics.Objects.member K f s b o = some i) :
    ∀ b o sz sg pos width, i = .bits b o sz sg pos width → t = memberType sz sg width ∧ fits sz pos width = true := by
  unfold Cparser.CSemantics.Objects.member at hi
  unfold settles at h
  cases s with
  | Tstruct s a =>
    obtain ⟨co, hco, hi⟩ := bind_some hi
    simp only [hco, Option.all_some] at h
    rintro c q sz sg pos width rfl
    generalize field_offset K.env (K.atom f) co.co_members = r at h hi
    rcases r with ⟨d, _ | _⟩ | _ <;> cases hi
    simpa using h
  | Tunion s a =>
    obtain ⟨co, hco, hi⟩ := bind_some hi
    simp only [hco, Option.all_some] at h
    rintro c q sz sg pos width rfl
    generalize union_field_offset K.env (K.atom f) co.co_members = r at h hi
    rcases r with ⟨d, _ | _⟩ | _ <;> cases hi
    simpa using h
  | _ => cases hi

theorem direct_bits {e : C.exp} {i : Item} {m m₁ : Mem} {X : Log} (hl : direct Γ.names e = true)
    (ht : Γ.type e = some t) (he : eval Γ m e = some (i, m₁, X)) :
    ∀ b o sz sg pos width, i = .bits b o sz sg pos width → t = memberType sz sg width ∧ fits sz pos width = true := by
  have key : ∀ {w : Val}, pointer w = some i → ∀ b o sz sg pos width, i ≠ .bits b o sz sg pos width := by
    intro w hw
    cases w <;> cases hw
    nofun
  obtain ⟨d, ty⟩ := e
  have ht : Γ.names.type ty = some t := ht
  cases d with
  | EVar id =>
    rw [eval] at he
    obtain ⟨_, _, he⟩ := bind_some he
    cases he; intro _ _ _ _ _ _ h; cases h
  | EUnop op a =>
    rw [eval] at he
    obtain ⟨s, hs, he⟩ := bind_some he
    have hs : Γ.names.type a.etyp = some s := hs
    cases op with
    | Oderef =>
      obtain ⟨_, _, he⟩ := bind_some he
      obtain ⟨_, hv, he⟩ := bind_some he
      cases he; exact fun b o sz sg pos width h => absurd h (key hv _ _ _ _ _ _)
    | Odot f =>
      obtain ⟨⟨j, m₂, Y⟩, _, he⟩ := bind_some he
      obtain ⟨⟨_, _⟩, _, he⟩ := bind_some he
      obtain ⟨_, hv, he⟩ := bind_some he
      cases he
      have ht : Γ.names.type ty = some t := ht
      simp only [direct, hs, ht] at hl
      exact settles_bits hl hv
    | Oarrow f =>
      obtain ⟨⟨v, m₂, Y⟩, _, he⟩ := bind_some he
      cases v <;> try contradiction
      dsimp only at he
      split at he <;> try contradiction
      rename_i hc
      obtain ⟨_, hv, he⟩ := bind_some he
      cases he
      have ht : Γ.names.type ty = some t := ht
      simp only [direct, hs, ht, Option.map_some, hc] at hl
      exact settles_bits hl hv
    | _ => cases hl
  | EBinop op a b u =>
    cases op with
    | Oindex =>
      rw [eval] at he
      obtain ⟨_, _, he⟩ := bind_some he
      obtain ⟨_, _, he⟩ := bind_some he
      obtain ⟨_, _, he⟩ := bind_some he
      obtain ⟨_, _, he⟩ := bind_some he
      obtain ⟨_, _, he⟩ := bind_some he
      obtain ⟨_, _, he⟩ := bind_some he
      obtain ⟨_, hv, he⟩ := bind_some he
      cases he; exact fun b o sz sg pos width h => absurd h (key hv _ _ _ _ _ _)
    | _ => cases hl
  | _ => cases hl

/-- What `eval` gives for a loaded expression is in range. -/
theorem loaded_promotes (hφ : Ranged Γ.call) {e : C.exp} {i : Item} {m m₁ : Mem} {X : Log} (hl : loaded Γ.names e = true)
    (ht : Γ.type e = some t) (hn : narrow t = true) (he : eval Γ m e = some (i, m₁, X)) :
    (∀ v, i ≠ .value v) ∨ ∃ v, i = .value v ∧ Promotes t v := by
  match e, hl, ht, he with
  | .mk (.EVar id) ty, hl, ht, he =>
    rw [eval] at he
    obtain ⟨_, _, he⟩ := bind_some he
    cases he; exact .inl nofun
  | .mk (.EUnop op a) ty, hl, ht, he =>
    rw [eval] at he
    obtain ⟨s, hs, he⟩ := bind_some he
    have step : ∀ {d} {f : Bool}, Γ.names.type a.etyp = Γ.names.type ty → (do
          let (i, m, X) ← eval Γ m a
          let (old, Y) ← fetch Γ.names.toComposites s m i
          let new ← stepped Γ.names.toComposites d old s m
          let (new, m, Z) ← store Γ.names.toComposites s i new m
          guard (apart (effects X) Z)
          return (.value (if f then new else old), m, X ++ Y ++ Z)) = some (i, m₁, X) →
        ∃ v, i = .value v ∧ Promotes t v := by
      intro d f heq he
      cases (hs.symm.trans (heq.trans ht) : some s = some t)
      obtain ⟨⟨j, m₂, A⟩, _, he⟩ := bind_some he
      obtain ⟨⟨old, B⟩, hf, he⟩ := bind_some he
      obtain ⟨new, hnew, he⟩ := bind_some he
      obtain ⟨⟨new', m₃, C⟩, hst, he⟩ := bind_some he
      obtain ⟨_, _, he⟩ := bind_some he
      cases he
      obtain ⟨_, _, hc⟩ := bind_some hnew
      refine ⟨_, rfl, ?_⟩
      cases f
      · refine fetch_promotes hn ?_ hf
        rintro v rfl; cases hst
      · exact store_promotes hn (fetch_bits hf) (cast_promotes hn hc) hst
    cases op with
    | Oderef =>
      obtain ⟨⟨v, m₂, Y⟩, _, he⟩ := bind_some he
      obtain ⟨_, hv, he⟩ := bind_some he
      cases he
      cases v <;> cases hv
      exact .inl nofun
    | Odot f =>
      obtain ⟨⟨j, m₂, Y⟩, _, he⟩ := bind_some he
      obtain ⟨⟨_, _⟩, _, he⟩ := bind_some he
      obtain ⟨_, hv, he⟩ := bind_some he
      cases he
      exact .inl (member_place hv)
    | Oarrow f =>
      obtain ⟨⟨v, m₂, Y⟩, _, he⟩ := bind_some he
      cases v <;> try contradiction
      dsimp only at he
      split at he <;> try contradiction
      obtain ⟨_, hv, he⟩ := bind_some he
      cases he
      exact .inl (member_place hv)
    | Opreincr | Opredecr | Opostincr | Opostdecr => exact .inr (step (of_decide_eq_true hl) he)
    | _ => cases hl
  | .mk (.EBinop op a b u) ty, hl, ht, he =>
    rw [eval] at he
    obtain ⟨s, hs, he⟩ := bind_some he
    obtain ⟨s', hs', he⟩ := bind_some he
    have update : ∀ {q}, Γ.names.type a.etyp = Γ.names.type ty → (do
          let (i, m, X) ← eval Γ m a
          let (v, m, Y) ← rvalue Γ.names.toComposites s' (eval Γ m b)
          let (old, R) ← fetch Γ.names.toComposites s m i
          guard (apart (X ++ R) Y)
          let w ← Cop.sem_cast (← Cop.sem_binary_operation Γ.names.toComposites.env q old s v s' m)
            (← Γ.names.type u) s m
          let (w, m, Z) ← store Γ.names.toComposites s i w m
          guard (apart (effects (X ++ Y)) Z)
          return (.value w, m, X ++ R ++ Y ++ Z)) = some (i, m₁, X) →
        ∃ v, i = .value v ∧ Promotes t v := by
      intro q heq he
      cases (hs.symm.trans (heq.trans ht) : some s = some t)
      obtain ⟨⟨j, m₂, A⟩, _, he⟩ := bind_some he
      obtain ⟨⟨v, m₃, B⟩, _, he⟩ := bind_some he
      obtain ⟨⟨old, R⟩, hf, he⟩ := bind_some he
      obtain ⟨_, _, he⟩ := bind_some he
      obtain ⟨_, _, he⟩ := bind_some he
      obtain ⟨_, _, he⟩ := bind_some he
      obtain ⟨w, hc, he⟩ := bind_some he
      obtain ⟨⟨w', m₄, C⟩, hst, he⟩ := bind_some he
      obtain ⟨_, _, he⟩ := bind_some he
      cases he
      exact ⟨_, rfl, store_promotes hn (fetch_bits hf) (cast_promotes hn hc) hst⟩
    cases op with
    | Oindex =>
      obtain ⟨_, _, he⟩ := bind_some he
      obtain ⟨_, _, he⟩ := bind_some he
      obtain ⟨_, _, he⟩ := bind_some he
      obtain ⟨w, _, he⟩ := bind_some he
      obtain ⟨_, hv, he⟩ := bind_some he
      cases he
      cases w <;> cases hv
      exact .inl nofun
    | Ocomma =>
      obtain ⟨hty, hb⟩ := (Bool.and_eq_true _ _).mp hl
      have hty : Γ.names.type b.etyp = Γ.names.type ty := of_decide_eq_true hty
      cases (hs'.symm.trans (hty.trans ht) : some s' = some t)
      obtain ⟨⟨_, m₂, A⟩, _, he⟩ := bind_some he
      obtain ⟨⟨w, m₃, B⟩, hw, he⟩ := bind_some he
      cases he
      obtain ⟨⟨j, m₄, C⟩, hj, hw⟩ := bind_some hw
      obtain ⟨⟨z, D⟩, hf, hw⟩ := bind_some hw
      cases hw
      refine .inr ⟨_, rfl, ?_⟩
      rcases loaded_promotes hφ hb hs' hn hj with hv | ⟨z', rfl, hz⟩
      · exact fetch_promotes hn hv hf
      · cases hf; exact hz
    | Oassign =>
      obtain ⟨ha, hty⟩ := (Bool.and_eq_true _ _).mp hl
      have hty : Γ.names.type a.etyp = Γ.names.type ty := of_decide_eq_true hty
      have ht₀ : Γ.type a = some t := hty.trans ht
      cases (hs.symm.trans (hty.trans ht) : some s = some t)
      obtain ⟨⟨j, m₂, A⟩, hj, he⟩ := bind_some he
      obtain ⟨⟨v, m₃, B⟩, _, he⟩ := bind_some he
      obtain ⟨_, _, he⟩ := bind_some he
      obtain ⟨w, hc, he⟩ := bind_some he
      obtain ⟨⟨w', m₄, C⟩, hst, he⟩ := bind_some he
      obtain ⟨_, _, he⟩ := bind_some he
      cases he
      have hb := direct_bits ha ht₀ hj
      refine .inr ⟨_, rfl, store_promotes hn hb ?_ hst⟩
      have hj : Item.type t j = t := by
        cases j with
        | bits => exact (hb _ _ _ _ _ _ rfl).1.symm
        | _ => rfl
      rw [hj] at hc
      exact cast_promotes hn hc
    | Oadd | Osub | Omul | Odiv | Omod | Oand | Oor | Oxor | Oshl | Oshr | Oeq | One | Olt | Ogt | Ole | Oge
    | Ologand | Ologor => cases hl
    | _ => exact .inr (update (of_decide_eq_true hl) he)
  | .mk (.EConditional c a b) ty, hl, ht, he =>
    rw [eval] at he
    obtain ⟨_, _, he⟩ := bind_some he
    obtain ⟨_, _, he⟩ := bind_some he
    obtain ⟨_, _, he⟩ := bind_some he
    obtain ⟨u, hu, he⟩ := bind_some he
    cases (hu.symm.trans ht : some u = some t)
    obtain ⟨_, _, he⟩ := bind_some he
    obtain ⟨d, _, he⟩ := bind_some he
    dsimp only at he
    split at he
    all_goals
      obtain ⟨⟨w, m₂, A⟩, hw, he⟩ := bind_some he
      cases he
      refine .inr ⟨_, rfl, ?_⟩
      obtain ⟨_, _, hw⟩ := bind_some hw
      obtain ⟨_, hc, hw⟩ := bind_some hw
      cases hw
      exact cast_promotes hn hc
  | .mk (.ECast u a) ty, hl, ht, he =>
    rw [eval] at he
    obtain ⟨s, _, he⟩ := bind_some he
    obtain ⟨t', ht', he⟩ := bind_some he
    obtain ⟨⟨v, m₂, Y⟩, hv, he⟩ := bind_some he
    obtain ⟨⟨w, m₃, Z⟩, _, hv⟩ := bind_some hv
    obtain ⟨z, hz, hv⟩ := bind_some hv
    cases hv
    cases he
    have : Γ.names.type u = Γ.names.type ty := of_decide_eq_true hl
    have ht : Γ.names.type ty = some t := ht
    rw [this, ht] at ht'
    cases ht'
    exact .inr ⟨_, rfl, cast_promotes hn hz⟩
  | .mk (.ECall f as) ty, hl, ht, he =>
    rw [eval] at he
    obtain ⟨s, hs, he⟩ := bind_some he
    obtain ⟨us, _, he⟩ := bind_some he
    obtain ⟨⟨v, m₂, Y⟩, _, he⟩ := bind_some he
    cases v <;> try contradiction
    obtain ⟨_, _, he⟩ := bind_some he
    have hs : Γ.names.type f.etyp = some s := hs
    unfold loaded at hl
    rw [hs] at hl
    dsimp only [Option.map] at hl
    cases hf : classify_fun s with
    | fun_default => rw [hf] at hl; cases hl
    | fun_case_f ts r cc =>
      rw [hf] at hl he
      have hr : Γ.names.type ty = some r := of_decide_eq_true hl
      cases (hr.symm.trans ht : some r = some t)
      obtain ⟨⟨ws, m₃, Z⟩, _, he⟩ := bind_some he
      obtain ⟨_, _, he⟩ := bind_some he
      obtain ⟨⟨w, m₄, A⟩, hw, he⟩ := bind_some he
      cases he
      exact .inr ⟨_, rfl, hφ hn hw⟩
termination_by sizeOf e
decreasing_by all_goals simp_wf; omega

theorem promotes_load (hφ : Ranged Γ.call) (hp : promotes Γ.names b = true) (hb : Γ.type b = some t) :
    narrow t = true ∧ ∀ {m m₁ v X}, load Γ.names.toComposites t (eval Γ m b) = some (v, m₁, X) → Promotes t v := by
  have hb : Γ.names.type b.etyp = some t := hb
  unfold promotes at hp
  rw [hb] at hp
  split at hp <;> try contradiction
  rename_i sz sg at' ht
  cases ht
  obtain ⟨hn, hl⟩ := (Bool.and_eq_true _ _).mp hp
  refine ⟨hn, fun {m m₁ v X} hv => ?_⟩
  rcases (Bool.or_eq_true _ _).mp hl with hl | hl
  · cases eq_of_beq hl
    refine ⟨_, _, _, rfl, ?_, nofun⟩
    rintro rfl; cases hn
  · obtain ⟨⟨j, m₃, A⟩, hj, hf⟩ := bind_some hv
    obtain ⟨⟨w, B⟩, hw, hf⟩ := bind_some hf
    obtain rfl : w = v := congrArg (·.1) (Option.some.inj hf)
    rcases loaded_promotes hφ hl hb hn hj with hj | ⟨z, rfl, hz⟩
    · exact fetch_promotes hn hj hw
    · cases hw; exact hz

/-- `+a` without the operator. -/
theorem plus_alike (hφ : Ranged Γ.call) {ty : C.typ} (h : Alike Γ a b) (ht : Γ.names.type ty = some type_int32s)
    (hp : promotes Γ.names b = true) : Alike Γ (.mk (.EUnop .Oplus a) ty) b := by
  obtain ⟨t, hb⟩ : ∃ t, Γ.type b = some t := by
    cases hb : Γ.type b with
    | none =>
      have hb : Γ.names.type b.etyp = none := hb
      unfold promotes at hp; rw [hb] at hp; cases hp
    | some t => exact ⟨t, rfl⟩
  obtain ⟨hn, hl⟩ := promotes_load hφ hp hb
  refine .inr ⟨_, ht, hb, hn, fun m i m₁ X he => ?_⟩
  rw [eval] at he
  obtain ⟨s, hs, he⟩ := bind_some he
  obtain ⟨⟨v, m₂, Y⟩, hv, he⟩ := bind_some he
  cases he
  obtain ⟨t', hb', hg⟩ := h.gives hs
  cases hb'.symm.trans hb
  have hv' := (hg _ _ _ _ hv).1
  exact ⟨v, rfl, hl hv', hv'⟩

/-- A comma whose second operand has a type narrower than `int`. -/
theorem comma_alike (hφ : Ranged Γ.call) {u ty : C.typ}
    (hp : promotes Γ.names b = true) {e : C.exp} (he : Γ.type e = some type_int32s)
    (h : ∀ m r, eval Γ m e = some r → eval Γ m (.mk (.EBinop .Ocomma a b u) ty) = some r) :
    Alike Γ e (.mk (.EBinop .Ocomma a b u) b.etyp) := by
  obtain ⟨t, hb⟩ : ∃ t, Γ.type b = some t := by
    cases hb : Γ.type b with
    | none =>
      have hb : Γ.names.type b.etyp = none := hb
      unfold promotes at hp; rw [hb] at hp; cases hp
    | some t => exact ⟨t, rfl⟩
  obtain ⟨hn, hl⟩ := promotes_load hφ hp hb
  refine .inr ⟨t, he, hb, hn, fun m i m₁ X hx => ?_⟩
  replace hx := h m _ hx
  have hy : eval Γ m (.mk (.EBinop .Ocomma a b u) b.etyp) = some (i, m₁, X) := by rw [eval] at hx ⊢; exact hx
  rw [eval] at hx
  obtain ⟨s, _, hx⟩ := bind_some hx
  obtain ⟨t', hb', hx⟩ := bind_some hx
  cases hb'.symm.trans hb
  obtain ⟨⟨_, m₂, A⟩, _, hx⟩ := bind_some hx
  obtain ⟨⟨w, m₃, B⟩, hw, hx⟩ := bind_some hx
  cases hx
  refine ⟨w, rfl, hl hw, ?_⟩
  rw [hy]
  simp only [load, fetch, Option.bind_eq_bind, Option.bind_some, Option.pure_def, List.append_nil]

/-- Both types are promoted to the same type as further arguments. -/
theorem Alike.further (h : Alike Γ a b) : (Γ.type b).map default_argument_conversion =
    (Γ.type a).map default_argument_conversion := by
  rcases h with ⟨h, _⟩ | ⟨t, h₁, h₂, h₃, _⟩
  · rw [h]
  · rw [h₁, h₂]
    cases t with
    | Tint sz => cases sz <;> first | rfl | cases h₃
    | _ => cases h₃

variable (Γ : Ctx)

mutual
theorem plain_alike (hφ : Ranged Γ.call) : ∀ e : C.exp, Alike Γ e (plain Γ.names e)
  | .mk (.EConst _) _ | .mk (.ESizeof _) _ | .mk (.EAlignof _) _ | .mk (.EVar _) _
  | .mk (.ECompound ..) _ => by rw [plain]; exact .inl ⟨rfl, fun _ _ h => h⟩
  | .mk (.EUnop op a) ty => by
    have ih := plain_alike hφ a
    rw [plain]
    split
    · rename_i h
      obtain ⟨rfl, ht, hp⟩ := h
      exact plus_alike hφ ih ht hp
    · refine .inl ⟨rfl, fun m r h => ?_⟩
      rw [eval] at h ⊢
      obtain ⟨s, hs, h⟩ := bind_some h
      obtain ⟨t, ht, h⟩ := unary_alike ih hs h
      exact Option.bind_eq_some_iff.mpr ⟨t, ht, h⟩
  | .mk (.EBinop op a b u) ty => by
    have iha := plain_alike hφ a
    have ihb := plain_alike hφ b
    rw [plain]
    have key : ∀ ty' m r, eval Γ m (.mk (.EBinop op a b u) ty) = some r →
        eval Γ m (.mk (.EBinop op (plain Γ.names a) (plain Γ.names b) u) ty') = some r := by
      intro ty' m r h
      rw [eval] at h ⊢
      obtain ⟨s, hs, h⟩ := bind_some h
      obtain ⟨t, ht, h⟩ := bind_some h
      obtain ⟨t', ht', hg⟩ := ihb.gives ht
      obtain ⟨s', hs', h⟩ := binary_left iha hs (binary_right hg h)
      exact Option.bind_eq_some_iff.mpr ⟨s', hs', Option.bind_eq_some_iff.mpr ⟨t', ht', h⟩⟩
    split
    · rename_i h
      obtain ⟨rfl, ht, hp⟩ := h
      exact comma_alike hφ hp ht (key ty)
    · exact .inl ⟨rfl, key ty⟩
  | .mk (.EConditional c a b) ty => by
    have ihc := plain_alike hφ c
    have iha := plain_alike hφ a
    have ihb := plain_alike hφ b
    rw [plain]
    refine .inl ⟨rfl, fun m r h => ?_⟩
    rw [eval] at h ⊢
    obtain ⟨q, hq, h⟩ := bind_some h
    obtain ⟨s, hs, h⟩ := bind_some h
    obtain ⟨t, ht, h⟩ := bind_some h
    obtain ⟨u, hu, h⟩ := bind_some h
    obtain ⟨q', hq', hc⟩ := ihc.gives hq
    obtain ⟨s', hs', ha⟩ := iha.gives hs
    obtain ⟨t', ht', hb⟩ := ihb.gives ht
    exact Option.bind_eq_some_iff.mpr ⟨q', hq', Option.bind_eq_some_iff.mpr ⟨s', hs',
      Option.bind_eq_some_iff.mpr ⟨t', ht', Option.bind_eq_some_iff.mpr ⟨u, hu,
        conditional_alike (hc m) ha hb h⟩⟩⟩⟩
  | .mk (.ECast u a) ty => by
    have ih := plain_alike hφ a
    rw [plain]
    refine .inl ⟨rfl, fun m r h => ?_⟩
    rw [eval] at h ⊢
    obtain ⟨s, hs, h⟩ := bind_some h
    obtain ⟨t, ht, h⟩ := bind_some h
    obtain ⟨w, hw, h⟩ := bind_some h
    obtain ⟨s', hs', hg⟩ := ih.gives hs
    exact Option.bind_eq_some_iff.mpr ⟨s', hs', Option.bind_eq_some_iff.mpr ⟨t, ht,
      Option.bind_eq_some_iff.mpr ⟨w, (hg m).converted hw, h⟩⟩⟩
  | .mk (.ECall f as) ty => by
    have ihf := plain_alike hφ f
    have iha := plains_args hφ as
    rw [plain]
    refine .inl ⟨rfl, fun m r h => ?_⟩
    rw [eval] at h ⊢
    obtain ⟨t, ht, h⟩ := bind_some h
    obtain ⟨us, hu, h⟩ := bind_some h
    obtain ⟨t', ht', hg⟩ := ihf.gives ht
    have he : t' = t := by
      obtain ⟨⟨v, m₁, X⟩, hv, hy⟩ := bind_some h
      rcases (hg m _ _ _ hv).2 with h | ⟨rfl, _⟩
      · exact h
      · cases v <;> try contradiction
        obtain ⟨_, _, hy⟩ := bind_some hy
        cases hy
    subst he
    refine Option.bind_eq_some_iff.mpr ⟨t', ht', Option.bind_eq_some_iff.mpr ⟨us, ?_,
      call_alike (hg m) (fun m ts x hx => iha.1 m _ x hx) h⟩⟩
    rw [← hu]
    unfold Ctx.further
    split
    · split
      · exact iha.2 _
      · rfl
    · rfl

theorem plains_args (hφ : Ranged Γ.call) : ∀ as : List C.exp,
    (∀ m ts x, evalArgs Γ m as ts = some x → evalArgs Γ m (plains Γ.names as) ts = some x) ∧
    ∀ n, ((plains Γ.names as).drop n).mapM (fun e => (Γ.type e).map default_argument_conversion) =
      (as.drop n).mapM fun e => (Γ.type e).map default_argument_conversion
  | [] => ⟨fun _ _ _ h => by rw [plains]; exact h, fun _ => by rw [plains]⟩
  | a :: as => by
    have iha := plain_alike hφ a
    have ih := plains_args hφ as
    rw [plains]
    refine ⟨fun m ts x h => ?_, fun n => ?_⟩
    · cases ts with
      | nil => simp [evalArgs] at h
      | cons t ts =>
        rw [evalArgs] at h ⊢
        obtain ⟨s, hs, h⟩ := bind_some h
        obtain ⟨⟨w, m₁, X⟩, hw, h⟩ := bind_some h
        obtain ⟨⟨ws, m₂, Y⟩, hws, h⟩ := bind_some h
        obtain ⟨s', hs', hg⟩ := iha.gives hs
        exact Option.bind_eq_some_iff.mpr ⟨s', hs', Option.bind_eq_some_iff.mpr ⟨_, (hg m).converted hw,
          Option.bind_eq_some_iff.mpr ⟨_, ih.1 _ _ _ hws, h⟩⟩⟩
    · cases n with
      | zero =>
        have := ih.2 0
        simp only [List.drop_zero, List.mapM_cons] at this ⊢
        rw [iha.further, this]
      | succ n => exact ih.2 n
end

/-! ## Full expressions -/

variable {Γ : Ctx} {e : C.exp} {m : Mem}

theorem Operand.switch {s t : Ctypes.type} {v : Val} (h : Operand t s v) :
    classify_switch t = classify_switch s := by
  rcases h with rfl | ⟨rfl, _, _, _, rfl, _⟩ <;> rfl

theorem value_plain (hφ : Ranged Γ.call) {s : Ctypes.type} {v : Val} {m₁ : Mem} {X : Log} (h : value Γ m e = some (v, m₁, X))
    (hs : Γ.type e = some s) : ∃ t, Γ.type (plain Γ.names e) = some t ∧
      value Γ m (plain Γ.names e) = some (v, m₁, X) ∧ Operand t s v := by
  obtain ⟨s', hs', h⟩ := bind_some h
  cases hs.symm.trans hs'
  obtain ⟨t, ht, hg⟩ := (plain_alike Γ hφ e).gives hs
  obtain ⟨h, ho⟩ := hg _ _ _ _ h
  exact ⟨t, ht, Option.bind_eq_some_iff.mpr ⟨t, ht, h⟩, ho⟩

theorem valueAt_plain (hφ : Ranged Γ.call) {u : Ctypes.type} {x : Out Val} (h : valueAt Γ u m e = some x) :
    valueAt Γ u m (plain Γ.names e) = some x := by
  obtain ⟨s, hs, h⟩ := bind_some h
  obtain ⟨t, ht, hg⟩ := (plain_alike Γ hφ e).gives hs
  exact Option.bind_eq_some_iff.mpr ⟨t, ht, (hg _).converted h⟩

theorem test_plain (hφ : Ranged Γ.call) {x : Out Bool} (h : test Γ m e = some x) : test Γ m (plain Γ.names e) = some x := by
  obtain ⟨s, hs, h⟩ := bind_some h
  obtain ⟨⟨v, m₁, X⟩, hv, h⟩ := bind_some h
  obtain ⟨t, ht, hg⟩ := (plain_alike Γ hφ e).gives hs
  obtain ⟨hv, ho⟩ := (hg m).value hv
  obtain ⟨b, hb, h⟩ := bind_some h
  exact Option.bind_eq_some_iff.mpr ⟨t, ht, Option.bind_eq_some_iff.mpr ⟨_, hv,
    Option.bind_eq_some_iff.mpr ⟨b, by rw [ho.bool]; exact hb, h⟩⟩⟩

end LCC.Cfrontend.C2CProof.Objects
