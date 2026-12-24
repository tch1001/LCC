/-
  Initializers as assignments to the parts of an object, in the order of the
  parts (6.7.9). The rules are written from the standard and do not use Elab.
  Every expression in the result is a part of the initializer
  (`plan_within`), so the value of a compound literal can be defined by
  recursion.
-/
import LCC.Cparser.ElabObjectTypes

namespace LCC.Cparser.ElabProof.Objects

/-- What a part of an object is set to. `real` is the constant 0.0. -/
inductive Source where
  | expr (e : expression)
  | number (n : Int)
  | real
  | null

/-- The initialization of a part of the type `type` at an offset. -/
structure Step where
  offset : Ptrofs
  type : Ty
  source : Source

/-- The offset of an array element of type `t`. -/
def element (ce : Ctypes.composite_env) (t : Ty) (o : Ptrofs) (i : Nat) : Ptrofs :=
  POfs.add o (I64.mul (POfs.repr (Ctypes.sizeof ce t))
    (Cop.ptrofs_of_int .Signed (I32.repr (i : Int))))

/-- The offset of a field. -/
def fieldAt (ce : Ctypes.composite_env) (t : Ty) (f : Ident) (o : Ptrofs) : Option Ptrofs := do
  let ms ← fields ce t
  let r ← match t with
    | .Tstruct .. => ok (Ctypes.field_offset ce f ms)
    | _ => ok (Ctypes.union_field_offset ce f ms)
  match r with
  | (d, .Full) => some (POfs.add o (POfs.repr d))
  | _ => none

/-- A part without an initializer becomes zero, a union through its first
    member. With `fill`, so do the elements of an array. Without it they are
    zero already, since the object has static storage. `d` bounds the nesting
    of arrays and structures. -/
def blank (ce : Ctypes.composite_env) (fill : Bool) : Nat → Ptrofs → Ty → Option (List Step)
  | _, o, .Tint s i a => some [⟨o, .Tint s i a, .number 0⟩]
  | _, o, .Tlong s a => some [⟨o, .Tlong s a, .number 0⟩]
  | _, o, .Tfloat s a => some [⟨o, .Tfloat s a, .real⟩]
  | _, o, .Tpointer t a => some [⟨o, .Tpointer t a, .null⟩]
  | d+1, o, .Tarray t n _ =>
      if fill then do
        return (← (List.range n.toNat).mapM fun i => blank ce fill d (element ce t o i) t).flatten
      else some []
  | d+1, o, .Tstruct i a => do
      let ms ← fields ce (.Tstruct i a)
      return (← ms.mapM fun m => do
        blank ce fill d (← fieldAt ce (.Tstruct i a) (Ctypes.name_member m) o)
          (Ctypes.type_member m)).flatten
  | d+1, o, .Tunion i a => do
      let m ← (← fields ce (.Tunion i a)).head?
      blank ce fill d (← fieldAt ce (.Tunion i a) (Ctypes.name_member m) o) (Ctypes.type_member m)
  | _, _, _ => none

/-- The characters of a string that initializes an array of `n` of them,
    with zeros behind. -/
def characters (cs : List char_code) (n : Nat) : List Int :=
  (List.range n).map fun i => if i < cs.length then Int.ofNat (cs[i]! % 256) else 0

/-- The type of the characters of an array, and their number. -/
def charArray : Ty → Option (Ty × Nat)
  | .Tarray (.Tint .I8 s a) n _ => some (.Tint .I8 s a, n.toNat)
  | _ => none

/-- A string literal for an array of characters. -/
def stringFor (t : Ty) : expression → Option (List char_code)
  | .CONSTANT (.CONST_STRING .EncNone cs) => do let _ ← charArray t; return cs
  | _ => none

def isUnion : Ty → Bool | .Tunion .. => true | _ => false

/-- What the parts of an object are set to: nothing, a value, a character,
    the characters of a string, the first elements or fields, or one member
    of a union. -/
inductive Init where
  | blank
  | expr (e : expression)
  | code (c : Int)
  | text (cs : List char_code)
  | parts (is : List Init)
  | member (k : Nat) (i : Init)

/-- The initializer of an object of type `t` as those of its parts. The
    parts of a value cannot be changed. -/
def Init.split (t : Ty) : Init → Option Init
  | .text cs => do return .parts ((characters cs (← charArray t).2).map .code)
  | .expr _ | .code _ => none
  | i => some i

/-- The present initializer of the part `k`. -/
def Init.part (k : Nat) : Init → Init
  | .parts is => is[k]?.getD .blank
  | .member j i => if j = k then i else .blank
  | _ => .blank

/-- Set the part `k`. The other members of a union are forgotten. -/
def Init.set (i : Init) (union : Bool) (k : Nat) (x : Init) : Init :=
  if union then .member k x
  else
    let is := match i with | .parts is => is | _ => []
    .parts ((is ++ List.replicate (k + 1 - is.length) .blank).set k x)

/-- The type of the element or member `k`. -/
def partType (ce : Ctypes.composite_env) (t : Ty) (k : Nat) : Option Ty :=
  match t with
  | .Tarray u n _ => if (k : Int) < n then some u else none
  | t => do return Ctypes.type_member (← (← fields ce t)[k]?)

/-- The element or member that a designator selects. -/
def designated (ρ : Scope) (ce : Ctypes.composite_env) (t : Ty) : initwhat → Option Nat
  | .ATINDEX_INIT e => do
      guard (isArray t)
      let n ← integer (← constant ρ e)
      guard (0 ≤ n)
      return n.toNat
  | .INFIELD_INIT f => do (← fields ce t).findIdx? fun m => Ctypes.name_member m == field f

abbrev Items := List (List initwhat × init_expression)

/-- The items that are left of `is`. -/
abbrev Rest (is : Items) := {r : Items // sizeOf r ≤ sizeOf is}

/-! The initializers in braces are given to the parts in order (6.7.9). A part
that has parts itself, but no braces, takes as many of them as it needs. A
designator selects the next part. `d` bounds the nesting of types. -/

mutual
/-- An object of type `t` takes the initializer `i`, and more if it needs
    them. -/
def consume (ρ : Scope) (ce : Ctypes.composite_env) (d : Nat) (t : Ty) (i : init_expression)
    (is : Items) : Option (Init × Rest is) :=
  match i with
  | .NO_INIT => none
  | .COMPOUND_INIT js => do return (← braces ρ ce d t js, ⟨is, Nat.le_refl _⟩)
  | .SINGLE_INIT e =>
      match stringFor t e with
      | some cs => some (.text cs, ⟨is, Nat.le_refl _⟩)
      | none =>
          if !(isArray t || isStructure t) || isStructure t && typeOf ρ.env ρ e == some t then
            some (.expr e, ⟨is, Nat.le_refl _⟩)
          else match d with
            | 0 => none
            | d+1 => do
                let (x, ⟨r, h⟩) ← consume ρ ce d (← partType ce t 0) (.SINGLE_INIT e) is
                let (y, ⟨q, h'⟩) ← following ρ ce d t (Init.blank.set (isUnion t) 0 x) 0 r
                return (y, ⟨q, Nat.le_trans h' h⟩)
termination_by (sizeOf i + sizeOf is, 2 * d)
decreasing_by all_goals (simp_wf <;> omega)

/-- The parts after `k` take items up to the next designator. -/
def following (ρ : Scope) (ce : Ctypes.composite_env) (d : Nat) (t : Ty) (y : Init) (k : Nat)
    (is : Items) : Option (Init × Rest is) :=
  match is with
  | ([], i) :: is =>
      match if isUnion t then none else partType ce t (k + 1) with
      | none => some (y, ⟨([], i) :: is, Nat.le_refl _⟩)
      | some u => do
          let (x, ⟨r, h⟩) ← consume ρ ce d u i is
          let (z, ⟨q, h'⟩) ← following ρ ce d t (y.set false (k + 1) x) (k + 1) r
          return (z, ⟨q, by simp; omega⟩)
  | is => some (y, ⟨is, Nat.le_refl _⟩)
termination_by (sizeOf is, 2 * d)
decreasing_by all_goals (simp_wf <;> omega)

/-- Set the part `k`, or the part of it that the designators `ws` select, and
    go on behind it. -/
def place (ρ : Scope) (ce : Ctypes.composite_env) (d : Nat) (t : Ty) (y : Init) (k : Nat)
    (ws : List initwhat) (i : init_expression) (is : Items) : Option (Init × Rest is) :=
  match d with
  | 0 => none
  | d+1 => do
      let y ← y.split t
      let u ← partType ce t k
      let (x, ⟨r, h⟩) ← match ws with
        | [] => consume ρ ce d u i is
        | w :: ws => place ρ ce d u (y.part k) (← designated ρ ce u w) ws i is
      let (z, ⟨q, h'⟩) ← following ρ ce d t (y.set (isUnion t) k x) k r
      return (z, ⟨q, Nat.le_trans h' h⟩)
termination_by (1 + sizeOf i + sizeOf is + sizeOf ws, 2 * d)
decreasing_by all_goals (simp_wf <;> omega)

/-- An initializer in braces. -/
def braces (ρ : Scope) (ce : Ctypes.composite_env) (d : Nat) (t : Ty) (js : Items) : Option Init :=
  if isArray t || isStructure t then
    match js with
    | [([], .SINGLE_INIT e)] =>
        match stringFor t e with
        | some cs => some (.text cs)
        | none => fill ρ ce d t .blank true [([], .SINGLE_INIT e)]
    | js => fill ρ ce d t .blank true js
  else match js with
    | [([], .SINGLE_INIT e)] => some (.expr e)
    | _ => none
termination_by (sizeOf js, 2 * d + 1)
decreasing_by all_goals (simp_wf <;> omega)

/-- Only the first item needs no designator here, since `following` takes
    the others. What it leaves is too much. -/
def fill (ρ : Scope) (ce : Ctypes.composite_env) (d : Nat) (t : Ty) (y : Init) (first : Bool)
    (js : Items) : Option Init :=
  match js with
  | [] => some y
  | ([], i) :: is => do
      guard first
      let (z, ⟨r, _⟩) ← place ρ ce d t y 0 [] i is
      fill ρ ce d t z false r
  | (w :: ws, i) :: is => do
      let (z, ⟨r, _⟩) ← place ρ ce d t y (← designated ρ ce t w) ws i is
      fill ρ ce d t z false r
termination_by (sizeOf js, 2 * d)
decreasing_by all_goals (simp_wf <;> omega)
end

mutual
/-- The assignments to the parts of an object, in the order of the parts. -/
def Init.steps (ce : Ctypes.composite_env) (fill : Bool) (d : Nat) (t : Ty) (o : Ptrofs)
    (i : Init) : Option (List Step) :=
  match i with
  | .blank => Objects.blank ce fill d o t
  | .expr e => some [⟨o, t, .expr e⟩]
  | .code c => some [⟨o, t, .number c⟩]
  | .text cs => do
      let (u, n) ← charArray t
      return (characters cs n).zipIdx.map fun (c, i) => ⟨element ce u o i, u, .number c⟩
  | .parts is =>
      match d, t with
      | d+1, .Tarray u n _ => elementSteps ce fill d u n.toNat o 0 is
      | d+1, .Tstruct s a => do memberSteps ce fill d (.Tstruct s a) o (← fields ce (.Tstruct s a)) is
      | _, _ => none
  | .member k i =>
      match d with
      | 0 => none
      | d+1 => do
          let m ← (← fields ce t)[k]?
          i.steps ce fill d (Ctypes.type_member m) (← fieldAt ce t (Ctypes.name_member m) o)
termination_by (sizeOf i, 0)
decreasing_by all_goals (simp_wf <;> omega)

/-- Elements from number `k` on, of `n`. -/
def elementSteps (ce : Ctypes.composite_env) (fill : Bool) (d : Nat) (t : Ty) (n : Nat) (o : Ptrofs)
    (k : Nat) (is : List Init) : Option (List Step) :=
  match is with
  | [] =>
      if fill then do
        return (← (List.range (n - k)).mapM fun i =>
          blank ce fill d (element ce t o (k + i)) t).flatten
      else some []
  | i :: is => do
      guard (k < n)
      return (← i.steps ce fill d t (element ce t o k)) ++ (← elementSteps ce fill d t n o (k + 1) is)
termination_by (sizeOf is, 0)
decreasing_by all_goals (simp_wf <;> omega)

/-- The fields `ms` of a structure of type `t`. -/
def memberSteps (ce : Ctypes.composite_env) (fill : Bool) (d : Nat) (t : Ty) (o : Ptrofs)
    (ms : Ctypes.members) (is : List Init) : Option (List Step) :=
  match ms, is with
  | [], [] => some []
  | m :: ms, [] => do
      let p ← fieldAt ce t (Ctypes.name_member m) o
      return (← blank ce fill d p (Ctypes.type_member m)) ++ (← memberSteps ce fill d t o ms [])
  | m :: ms, i :: is => do
      let p ← fieldAt ce t (Ctypes.name_member m) o
      return (← i.steps ce fill d (Ctypes.type_member m) p) ++ (← memberSteps ce fill d t o ms is)
  | _, _ => none
termination_by (sizeOf is, sizeOf ms)
decreasing_by all_goals (simp_wf <;> omega)
end

/-- An initializer as assignments to the parts of an object, in order. -/
def plan (ρ : Scope) (ce : Ctypes.composite_env) (fill : Bool) (t : Ty) (o : Ptrofs) :
    init_expression → Option (List Step)
  | .NO_INIT => none
  | .SINGLE_INIT e =>
      match stringFor t e with
      | some cs => (Init.text cs).steps ce fill 0 t o
      | none => if isArray t then none else some [⟨o, t, .expr e⟩]
  | .COMPOUND_INIT is => do
      let d := Ctypes.rank_type ce t
      (← braces ρ ce d t is).steps ce fill d t o

/-- The number of elements that an initializer gives to an array of the type
    `t` without a size. -/
def measure (ρ : Scope) (t : Ty) (i : init_expression) : Option Int := do
  let .Tarray u _ a := t | none
  let t := .Tarray u (2 ^ 40) a
  match i with
  | .SINGLE_INIT e => return (← stringFor t e).length + 1
  | .COMPOUND_INIT is =>
      match ← braces ρ ρ.env (Ctypes.rank_type ρ.env t) t is with
      | .text cs => return cs.length + 1
      | .parts is => return is.length
      | _ => none
  | .NO_INIT => none

/-- The type of a declarator with the initializer `i`. -/
def initialized (ρ : Scope) (t : Ty) (c : Quals) (d : decl_type) (i : init_expression) :
    Option (Ty × Quals) := do
  let (u, _) ← declared ρ (some 0) t c d
  declared ρ (measure ρ u i) t c d

/-! ## The expressions of an initializer -/

/-- The expressions in it are smaller than `n`. -/
inductive Init.Within (n : Nat) : Init → Prop where
  | blank : Within n .blank
  | expr {e} : sizeOf e < n → Within n (.expr e)
  | code {c} : Within n (.code c)
  | text {cs} : Within n (.text cs)
  | parts {is} : (∀ i ∈ is, Within n i) → Within n (.parts is)
  | member {k i} : Within n i → Within n (.member k i)

theorem Init.Within.split {n t} {i j : Init} (h : i.Within n) (hs : i.split t = some j) : j.Within n := by
  cases h with
  | expr | code => cases hs
  | text =>
      simp only [Init.split, bind, Option.bind_eq_some_iff, pure] at hs
      obtain ⟨_, _, hs⟩ := hs
      cases hs
      refine .parts fun i hi => ?_
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hi
      exact .code
  | blank => cases hs; exact .blank
  | parts h => cases hs; exact .parts h
  | member h => cases hs; exact .member h

theorem Init.Within.part {n k} {i : Init} (h : i.Within n) : (i.part k).Within n := by
  cases h with
  | parts h =>
      rw [Init.part]
      cases hk : (_ : List Init)[k]? with
      | none => exact .blank
      | some i => exact h i (List.mem_of_getElem? hk)
  | member h => rw [Init.part]; split; exact h; exact .blank
  | _ => exact .blank

theorem Init.Within.set {n k u} {i x : Init} (h : i.Within n) (hx : x.Within n) : (i.set u k x).Within n := by
  unfold Init.set
  split
  · exact .member hx
  · refine .parts fun j hj => ?_
    rcases List.mem_or_eq_of_mem_set hj with hj | rfl
    · rcases List.mem_append.mp hj with hj | hj
      · cases h with
        | parts h => exact h j hj
        | _ => cases hj
      · rw [List.eq_of_mem_replicate hj]; exact .blank
    · exact hx

end LCC.Cparser.ElabProof.Objects
