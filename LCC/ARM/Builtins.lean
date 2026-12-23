/- Built-in functions with a known meaning (common/Builtins0.v), on 32-bit
   ARM values. The list, the names and the signatures are those of
   Builtins0. arm/Builtins1.v adds nothing. The byte-order builtins are
   compositions of encoding and decoding, so the byte order chosen in
   Memdata does not matter. -/
import LCC.ARM.Injection
import LCC.ARM.Simulation
import LCC.Common.Builtins0

namespace LCC.ARM.Builtins
open Val

/-- Neither undefined nor a pointer. -/
def numeric : Val → Bool
  | .Vint _ | .Vlong _ | .Vfloat _ | .Vsingle _ => true
  | _ => false

def back : LCC.Val → Option Val
  | .Vundef => some .Vundef
  | .Vint n => some (.Vint n)
  | .Vlong n => some (.Vlong n)
  | .Vfloat n => some (.Vfloat n)
  | .Vsingle n => some (.Vsingle n)
  | .Vptr .. => none

def negl : Val → Val
  | .Vlong a => .Vlong (I64.neg a)
  | _ => .Vundef

def addl : Val → Val → Val
  | .Vlong a, .Vlong b => .Vlong (I64.add a b)
  | _, _ => .Vundef

def subl : Val → Val → Val
  | .Vlong a, .Vlong b => .Vlong (I64.sub a b)
  | _, _ => .Vundef

/-- The unsigned 64-bit product of two words. -/
def mull : Val → Val → Val
  | .Vint a, .Vint b => .Vlong (I64.mul' a b)
  | _, _ => .Vundef

/-- Shifts are total, and undefined on undefined arguments. -/
def shifts : standard_builtin → Bool
  | .BI_i64_shl | .BI_i64_shr | .BI_i64_sar => true
  | _ => false

def function (cfg : Config) (b : standard_builtin) (args : List Val) : Option Val :=
  match b, args with
  | .BI_select t, [.Vint n, x, y] => some (Val.normalize (if I32.eq n I32.zero then y else x) t)
  | .BI_select _, _ => none
  | .BI_fsqrt, [.Vfloat x] => some (.Vfloat (Target.fp64.sqrt cfg.target x))
  | .BI_fsqrt, _ => none
  | .BI_addl, [x, y] => some (addl x y)
  | .BI_subl, [x, y] => some (subl x y)
  | .BI_mull, [x, y] => some (mull x y)
  | b, args =>
    if args.all numeric then (standard_builtin_sem b (args.map raw)).bind back
    else if shifts b && args.length == 2 then some .Vundef else none

def known (name : String) (sg : Signature) : Option standard_builtin :=
  lookup_builtin standard_builtin_sig name sg standard_builtin_table

theorem known_sig {name : String} {sg : Signature} {b : standard_builtin} (h : known name sg = some b) :
    standard_builtin_sig b = sg := lookup_builtin_sig standard_builtin_sig _ _ _ _ h

/-! ## Results have the type of the signature -/

private theorem raw_type {v : LCC.Val} {w : Val} {t : Xtype} (h : back v = some w) (nt : t ≠ .Xptr)
    (ty : LCC.Val.has_rettype v t) : w.has_type (proj_xtype t) := by
  have := LCC.Val.has_proj_xtype v t ty
  revert this
  cases v <;> cases h <;> cases t <;> first
    | exact fun _ => trivial
    | exact fun h => h.elim
    | exact (nt rfl).elim

private theorem generic_type {b : standard_builtin} {args : List Val} {v : Val}
    (h : (if args.all numeric then (standard_builtin_sem b (args.map raw)).bind back
      else if shifts b && args.length == 2 then some .Vundef else none) = some v) :
    v.has_type (proj_sig_res (standard_builtin_sig b)) := by
  split at h
  · obtain ⟨w,hw,hv⟩ := Option.bind_eq_some_iff.mp h
    have ty := (standard_builtin_sem b).bs_well_typed (args.map raw)
    rw [show (standard_builtin_sem b).bs_sem (args.map raw) = some w from hw] at ty
    exact raw_type hv (by cases b <;> (try rename_i t; cases t) <;> nofun) ty
  · split at h
    · cases h; trivial
    · cases h

theorem function_type {cfg : Config} {b : standard_builtin} {args : List Val} {v : Val}
    (h : function cfg b args = some v) : v.has_type (proj_sig_res (standard_builtin_sig b)) := by
  unfold function at h
  split at h
  · next t n x y =>
    cases h
    have : proj_sig_res (standard_builtin_sig (.BI_select t)) = t := by cases t <;> rfl
    rw [this]; exact Val.normalize_type _ _
  · cases h
  · cases h; trivial
  · cases h
  · next x y => cases h; cases x <;> cases y <;> trivial
  · next x y => cases h; cases x <;> cases y <;> trivial
  · next x y => cases h; cases x <;> cases y <;> trivial
  · exact generic_type h

/-! ## Better defined arguments -/

/-- What the relations "less defined" and "injects into" have in common. -/
structure Refines (R : Val → Val → Prop) : Prop where
  undef : ∀ v, R .Vundef v
  same : ∀ {v w}, numeric v = true → R v w → v = w
  num : ∀ {v}, numeric v = true → R v v
  normalize : ∀ {v w}, R v w → ∀ t, R (v.normalize t) (w.normalize t)

theorem Refines.lessdef : Refines Asmgen.Lessdef where
  undef _ := .inl rfl
  same h r := r.resolve_left (by rintro rfl; cases h)
  num _ := .inr rfl
  normalize h t := by
    rcases h with rfl|rfl
    · exact .inl rfl
    · exact .inr rfl

theorem Refines.inject {j : Meminj} : Refines (Val.inject j) where
  undef := .undef
  same h r := by cases r <;> first | rfl | cases h
  num {v} h := by cases v <;> first | cases h; done | constructor
  normalize h t := h.normalize t

variable {R : Val → Val → Prop}

private theorem all_same (H : Refines R) {args args' : List Val} (h : ListForall2 R args args')
    (n : args.all numeric = true) : args = args' := by
  induction h with
  | nil => rfl
  | cons h _ ih =>
    simp only [List.all_cons,Bool.and_eq_true] at n
    rw [H.same n.1 h,ih n.2]

private theorem two {l : List Val} (h : (l.length == 2) = true) : ∃ a b, l = [a,b] := by
  match l, h with
  | [a,b], _ => exact ⟨a,b,rfl⟩

private theorem shift_defined {b : standard_builtin} (h : shifts b = true) (x y : Val)
    (nx : numeric x = true) (ny : numeric y = true) :
    ∃ v, (standard_builtin_sem b ([x,y].map raw)).bind back = some v := by
  cases b <;> cases h <;> cases x <;> cases nx <;> cases y <;> cases ny <;>
    first
    | exact ⟨_,rfl⟩
    | (simp only [standard_builtin_sem,mkbuiltin_v2t,List.map,raw,LCC.Val.shll,LCC.Val.shrl,LCC.Val.shrlu]
       split <;> exact ⟨_,rfl⟩)

theorem function_refines (H : Refines R) {cfg : Config} {b : standard_builtin} {args args' : List Val} {v : Val}
    (h : function cfg b args = some v) (r : ListForall2 R args args') :
    ∃ v', function cfg b args' = some v' ∧ R v v' := by
  have nums : ∀ {a a' x x' : Val} (f : Val → Val → Val), R a a' → R x x' →
      (numeric a = true → numeric x = true → numeric (f a x) = true ∨ f a x = .Vundef) →
      (numeric a = false ∨ numeric x = false → f a x = .Vundef) → R (f a x) (f a' x') := by
    intro a a' x x' f ra rx n u
    cases na : numeric a with
    | false => rw [u (.inl na)]; exact H.undef _
    | true =>
      cases nx : numeric x with
      | false => rw [u (.inr nx)]; exact H.undef _
      | true =>
        cases H.same na ra; cases H.same nx rx
        rcases n na nx with n|n
        · exact H.num n
        · rw [n]; exact H.undef _
  revert h
  generalize e : function cfg b args = o
  intro h
  subst h
  unfold function at e
  split at e
  · cases e
    obtain _|⟨r₀,_|⟨r₁,_|⟨r₂,⟨⟩⟩⟩⟩ := r
    cases H.same rfl r₀
    refine ⟨_,rfl,?_⟩
    split
    · exact H.normalize r₂ _
    · exact H.normalize r₁ _
  · cases e
  · cases e
    obtain _|⟨r₀,⟨⟩⟩ := r
    cases H.same rfl r₀
    exact ⟨_,rfl,H.num rfl⟩
  · cases e
  · next x y =>
    cases e
    obtain _|⟨r₀,_|⟨r₁,⟨⟩⟩⟩ := r
    exact ⟨_,rfl,nums addl r₀ r₁ (by cases x <;> cases y <;> simp [addl,numeric])
      (by cases x <;> cases y <;> simp [addl,numeric])⟩
  · next x y =>
    cases e
    obtain _|⟨r₀,_|⟨r₁,⟨⟩⟩⟩ := r
    exact ⟨_,rfl,nums subl r₀ r₁ (by cases x <;> cases y <;> simp [subl,numeric])
      (by cases x <;> cases y <;> simp [subl,numeric])⟩
  · next x y =>
    cases e
    obtain _|⟨r₀,_|⟨r₁,⟨⟩⟩⟩ := r
    exact ⟨_,rfl,nums mull r₀ r₁ (by cases x <;> cases y <;> simp [mull,numeric])
      (by cases x <;> cases y <;> simp [mull,numeric])⟩
  · next no₁ no₂ no₃ no₄ no₅ no₆ no₇ =>
    have shape : ∀ l : List Val, l.length = args.length → function cfg b l =
        (if l.all numeric then (standard_builtin_sem b (l.map raw)).bind back
          else if shifts b && l.length == 2 then some .Vundef else none) := by
      intro l len
      unfold function
      split
      · exact (no₁ _ rfl).elim
      · exact (no₁ _ rfl).elim
      · exact (no₂ rfl).elim
      · exact (no₂ rfl).elim
      · match args, len with | [a,b], _ => exact (no₅ _ _ rfl rfl).elim
      · match args, len with | [a,b], _ => exact (no₆ _ _ rfl rfl).elim
      · match args, len with | [a,b], _ => exact (no₇ _ _ rfl rfl).elim
      · rfl
    rw [shape args' r.length_eq.symm]
    split at e
    next n =>
      cases all_same H r n
      rw [if_pos n,e]
      refine ⟨v,rfl,?_⟩
      obtain ⟨w,_,hv⟩ := Option.bind_eq_some_iff.mp e
      cases w <;> cases hv <;> first | exact H.undef _ | exact H.num rfl
    next n =>
      split at e
      next s =>
        cases e
        simp only [Bool.and_eq_true] at s
        rw [r.length_eq] at s
        by_cases n' : args'.all numeric = true
        · rw [if_pos n']
          obtain ⟨x,y,rfl⟩ := two s.2
          simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true] at n'
          obtain ⟨u,hu⟩ := shift_defined s.1 x y n'.1 n'.2
          exact ⟨u,hu,H.undef _⟩
        · rw [if_neg n',if_pos (by simp [s])]
          exact ⟨_,rfl,H.undef _⟩
      next => cases e

end LCC.ARM.Builtins
