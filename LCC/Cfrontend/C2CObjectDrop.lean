/-
  Expressions whose value is dropped. The assignments that Elab makes of an
  initializer have the declared type of a bit-field, `unsigned` for
  `unsigned x : 3`, but CompCert C gives a bit-field the type of its values,
  here `int`. The value of such an assignment is not used, and its effect does
  not depend on this type.
-/
import LCC.Cfrontend.C2CObjectPlus

namespace LCC.Cfrontend.C2CProof.Objects
open Cparser Ctypes Cop
open Cparser.CSemantics.Objects

/-- The kind of the values of a bit-field with these bits. -/
def bitsKind : Res (Int × bitfield) → Option C.ikind
  | .ok (_, .Bits sz sg _ width) => match memberType sz sg width with
    | .Tint .I32 .Signed _ => some .IInt
    | .Tint .I32 .Unsigned _ => some .IUInt
    | .Tint .I16 .Signed _ => some .IShort
    | .Tint .I16 .Unsigned _ => some .IUShort
    | .Tint .I8 .Signed _ => some .ISChar
    | .Tint .I8 .Unsigned _ => some .IUChar
    | _ => none
  | _ => none

/-- The kind of the values of the member `f`, if it is a bit-field. -/
def memberKind (K : Composites) (f : String) : Ctypes.type → Option C.ikind
  | .Tstruct s _ => do bitsKind (field_offset K.env (K.atom f) (← PTree.get s K.env).co_members)
  | .Tunion s _ => do bitsKind (union_field_offset K.env (K.atom f) (← PTree.get s K.env).co_members)
  | _ => none

theorem memberKind_bits {K : Composites} {f : String} {t : Ctypes.type} {k : C.ikind} (h : memberKind K f t = some k)
    {b : Block} {o : Ptrofs} {i : Item} (hi : Cparser.CSemantics.Objects.member K f t b o = some i) :
    ∃ b' o' sz sg pos width, i = .bits b' o' sz sg pos width := by
  have key : ∀ {r : Res (Int × bitfield)}, bitsKind r = some k → (match r with
      | .ok (d, .Full) => some (.place b (POfs.add o (POfs.repr d)))
      | .ok (d, .Bits sz sg pos width) => some (.bits b (POfs.add o (POfs.repr d)) sz sg pos width)
      | _ => none : Option Item) = some i → ∃ b' o' sz sg pos width, i = .bits b' o' sz sg pos width := by
    intro r hr hi
    unfold bitsKind at hr
    split at hr <;> try contradiction
    cases hi
    exact ⟨_, _, _, _, _, _, rfl⟩
  unfold Cparser.CSemantics.Objects.member at hi
  cases t with
  | Tstruct s a | Tunion s a =>
    obtain ⟨co, hco, h⟩ := bind_some h
    obtain ⟨co', hco', hi⟩ := bind_some hi
    cases hco.symm.trans hco'
    exact key h hi
  | _ => cases h

/-- An assignment to a bit-field whose value is dropped, with the type of
    its values. -/
def settled (N : Names) : C.exp → C.exp
  | .mk (.EBinop .Oassign (.mk (.EUnop (.Odot f) a) t) b u) ty =>
      match (N.type a.etyp).bind (memberKind N.toComposites f) with
      | some k =>
        if N.type t = N.type (.TInt k []) then .mk (.EBinop .Oassign (.mk (.EUnop (.Odot f) a) t) b u) ty
        else .mk (.EBinop .Oassign (.mk (.EUnop (.Odot f) a) (.TInt k [])) b u) (.TInt k [])
      | none => .mk (.EBinop .Oassign (.mk (.EUnop (.Odot f) a) t) b u) ty
  | e => e

theorem value_settled {Γ : Ctx} {m : Mem} {e : C.exp} {r : Out Val} (h : value Γ m e = some r) :
    value Γ m (settled Γ.names e) = some r := by
  unfold settled
  split
  case h_2 => exact h
  rename_i f a t b u ty
  split
  case h_2 => exact h
  rename_i k hk
  split
  · exact h
  · obtain ⟨s, hs, hk⟩ := bind_some hk
    have hs : Γ.type a = some s := hs
    unfold value at h ⊢
    obtain ⟨t', _, h⟩ := bind_some h
    obtain ⟨⟨i, m₁, X⟩, he, h⟩ := bind_some h
    rw [eval] at he
    obtain ⟨q, _, he⟩ := bind_some he
    obtain ⟨q', hq', he⟩ := bind_some he
    obtain ⟨⟨j, m₂, A⟩, hj, he⟩ := bind_some he
    -- The place is a bit-field.
    obtain ⟨b', o', sz, sg, pos, width, rfl⟩ : ∃ b' o' sz sg pos width, j = .bits b' o' sz sg pos width := by
      rw [eval, hs] at hj
      obtain ⟨_, h₀, hj⟩ := bind_some hj
      cases h₀
      obtain ⟨⟨c, m₃, B⟩, _, hj⟩ := bind_some hj
      obtain ⟨⟨_, _⟩, _, hj⟩ := bind_some hj
      obtain ⟨_, hi, hj⟩ := bind_some hj
      cases hj
      exact memberKind_bits hk hi
    have hj : eval Γ m (.mk (.EUnop (.Odot f) a) (.TInt k [])) = some (.bits b' o' sz sg pos width, m₂, A) := by
      rw [eval] at hj ⊢; exact hj
    refine Option.bind_eq_some_iff.mpr ⟨_, rfl, Option.bind_eq_some_iff.mpr ⟨(i, m₁, X), ?_, ?_⟩⟩
    · rw [eval]
      exact Option.bind_eq_some_iff.mpr ⟨_, rfl, Option.bind_eq_some_iff.mpr ⟨_, hq',
        Option.bind_eq_some_iff.mpr ⟨_, hj, he⟩⟩⟩
    · obtain ⟨_, _, he⟩ := bind_some he
      obtain ⟨_, _, he⟩ := bind_some he
      obtain ⟨_, _, he⟩ := bind_some he
      obtain ⟨_, _, he⟩ := bind_some he
      obtain ⟨_, _, he⟩ := bind_some he
      cases he
      exact h

end LCC.Cfrontend.C2CProof.Objects
