/-
  Calls with arguments beyond the parameters, as in `printf("%d\n", x)`.
  Csem has no rule for them, since it converts exactly the declared
  parameters. The number and the types of the arguments are fixed at each
  call, so such a call is one of a function with a parameter for each
  argument. This file gives the unit an import for each combination of
  types and directs the calls there. The import has the name of the
  declared function and the same external meaning.

  The choice of the imports and the change of the program are functions
  without theorems. `checkWide` compares the result with the translation of
  the unit, as for all other units.
-/
import LCC.Cfrontend.C2CObjectWiden
import LCC.Cfrontend.C2CObjectProgram

namespace LCC.Cfrontend.C2CProof.Objects
open Cparser Ctypes Csyntax Cop
open Cparser.CSemantics.Objects hiding Local World Room join After events_append

/-! ## The calls of a unit -/

mutual
/-- Direct calls: the function, its type and the arguments. -/
def callsIn : C.exp → List (C.ident × C.typ × List C.exp)
  | .mk (.ECall (.mk (.EVar id) t) as) _ => (id, t, as) :: callsInList as
  | .mk (.ECall f as) _ => callsIn f ++ callsInList as
  | .mk (.EUnop _ e) _ | .mk (.ECast _ e) _ => callsIn e
  | .mk (.EBinop _ a b _) _ => callsIn a ++ callsIn b
  | .mk (.EConditional a b c) _ => callsIn a ++ callsIn b ++ callsIn c
  | _ => []

def callsInList : List C.exp → List (C.ident × C.typ × List C.exp)
  | [] => []
  | e :: es => callsIn e ++ callsInList es
end

mutual
def expressions : C.stmt → List C.exp
  | .mk (.Sdo e) _ | .mk (.Sreturn (some e)) _ => [e]
  | .mk (.Sseq a b) _ => expressions a ++ expressions b
  | .mk (.Sif e a b) _ => e :: expressions a ++ expressions b
  | .mk (.Swhile e b) _ | .mk (.Sdowhile b e) _ | .mk (.Sswitch e b) _ => e :: expressions b
  | .mk (.Sfor i a j b) _ => expressions i ++ a :: expressions j ++ expressions b
  | .mk (.Slabeled _ s) _ => expressions s
  | .mk (.Sblock ss) _ => expressionsList ss
  | _ => []

def expressionsList : List C.stmt → List C.exp
  | [] => []
  | s :: ss => expressions s ++ expressionsList ss
end

/-! ## Imports -/

/-- A C type for a promoted argument. -/
def promoted (N : Names) (t : C.typ) : Option C.typ := do
  match default_argument_conversion (← N.type t) with
  | .Tint .I32 .Signed _ => return .TInt .IInt []
  | .Tint .I32 .Unsigned _ => return .TInt .IUInt []
  | .Tlong .Signed _ => return .TInt .ILongLong []
  | .Tlong .Unsigned _ => return .TInt .IULongLong []
  | .Tfloat .F64 _ => return .TFloat .FDouble []
  | _ => match N.unroll t with
    | .TArray e _ _ => return .TPtr e []
    | .TFun r ps v a => return .TPtr (.TFun r ps v a) []
    | t => return t

/-- The import for one call. `n` makes its stamp and its atom new. -/
def variantOf (st : C2C.State) (N : Names) (n s : Nat) (c : C.ident × C.typ × List C.exp) :
    Option Variant := do
  let (id, t, as) := c
  guard !special id.name
  let ft ← N.type t
  guard !(exact ft as.length)
  let us ← argTypes N ft as
  let .Tfunction _ _ cc := ft | none
  let .TFun r (some ps) true a := N.unroll t | none
  let more ← (as.drop ps.length).mapM fun e => promoted N e.etyp
  let t' : C.typ := .TFun r (some (ps ++ more.map ((⟨"", 0⟩, ·)))) true a
  return { base := id.stamp, args := us, id := ⟨id.name, s + n⟩, type := t',
           atom := Pos.ofNat2 (st.atoms.next_atom + n), fn := ← N.type t', cc }

/-- The imports for all calls that need one. Calls with the same types share it. -/
def variantsOf (st : C2C.State) (p : C.program) (N : Names) : List Variant :=
  let calls := (functions p).flatMap fun f => (expressions f.fd_body).flatMap callsIn
  let s := (objectNames p).foldl (fun s x => max s x.1) 0 + 1
  calls.foldl (fun vs c =>
    match variantOf st N vs.length s c with
    | some x => if vs.any fun y => y.base == x.base && y.args = x.args then vs else vs ++ [x]
    | none => vs) []

/-! ## The program -/

section
/-- The import for a function at an atom and the types of the arguments. -/
abbrev Redirect := Ident → List Ctypes.type → Option (Ident × Ctypes.type)

variable (R : Redirect)

def exprTypes : exprlist → List Ctypes.type
  | .Enil => []
  | .Econs a as => typeof a :: exprTypes as

def redirectCallee (f : expr) (as : List Ctypes.type) : expr :=
  match f with
  | .Evalof (.Evar a (.Tfunction ts r cc)) t =>
    match R a (ts ++ (as.drop ts.length).map default_argument_conversion) with
    | some (b, u) => if as.length = ts.length then f else .Evalof (.Evar b u) u
    | none => .Evalof (.Evar a (.Tfunction ts r cc)) t
  | f => f

mutual
def redirect : expr → expr
  | .Efield a f t => .Efield (redirect a) f t
  | .Evalof a t => .Evalof (redirect a) t
  | .Ederef a t => .Ederef (redirect a) t
  | .Eaddrof a t => .Eaddrof (redirect a) t
  | .Eunop op a t => .Eunop op (redirect a) t
  | .Ebinop op a b t => .Ebinop op (redirect a) (redirect b) t
  | .Ecast a t => .Ecast (redirect a) t
  | .Eseqand a b t => .Eseqand (redirect a) (redirect b) t
  | .Eseqor a b t => .Eseqor (redirect a) (redirect b) t
  | .Econdition a b c t => .Econdition (redirect a) (redirect b) (redirect c) t
  | .Eassign a b t => .Eassign (redirect a) (redirect b) t
  | .Eassignop op a b s t => .Eassignop op (redirect a) (redirect b) s t
  | .Epostincr d a t => .Epostincr d (redirect a) t
  | .Ecomma a b t => .Ecomma (redirect a) (redirect b) t
  | .Ecall f as t => .Ecall (redirectCallee R (redirect f) (exprTypes as)) (redirectList as) t
  | .Ebuiltin ef ts as t => .Ebuiltin ef ts (redirectList as) t
  | .Eparen a s t => .Eparen (redirect a) s t
  | e => e

def redirectList : exprlist → exprlist
  | .Enil => .Enil
  | .Econs a as => .Econs (redirect a) (redirectList as)
end

mutual
def redirectS : statement → statement
  | .Sdo e => .Sdo (redirect R e)
  | .Ssequence a b => .Ssequence (redirectS a) (redirectS b)
  | .Sifthenelse e a b => .Sifthenelse (redirect R e) (redirectS a) (redirectS b)
  | .Swhile e a => .Swhile (redirect R e) (redirectS a)
  | .Sdowhile e a => .Sdowhile (redirect R e) (redirectS a)
  | .Sfor i e j b => .Sfor (redirectS i) (redirect R e) (redirectS j) (redirectS b)
  | .Sreturn (some e) => .Sreturn (some (redirect R e))
  | .Sswitch e cs => .Sswitch (redirect R e) (redirectC cs)
  | .Slabel l s => .Slabel l (redirectS s)
  | s => s

def redirectC : labeled_statements → labeled_statements
  | .LSnil => .LSnil
  | .LScons k s cs => .LScons k (redirectS s) (redirectC cs)
end
end

/-- The definition of an import. -/
def Variant.definition (x : Variant) : Option (Ident × Globdef Csyntax.fundef Ctypes.type) :=
  match x.fn with
  | .Tfunction us r cc =>
    some (x.atom, .Gfun (.External (.EF_external x.id.name (signature_of_type us r cc)) us r cc))
  | _ => none

/-- The atom that the unit has for a declared name. -/
def baseAtom (st : C2C.State) (p : C.program) (x : Variant) : Option Ident :=
  ((objectNames p).lookup x.base).bind (atomOf st.atoms)

/-- The program with the imports `xs`, in which the calls go to them. -/
def widened (st : C2C.State) (p : C.program) (xs : List Variant) (tp : Csyntax.program) :
    Csyntax.program :=
  let ys := xs.map fun x => (x, baseAtom st p x)
  let R : Redirect := fun a us =>
    (ys.find? fun (x, b) => b = some a && x.args = us).map fun (x, _) => (x.atom, x.fn)
  { tp with
    prog_defs := tp.prog_defs.map (fun d => match d with
      | (i, .Gfun (.Internal f)) => (i, .Gfun (.Internal { f with fn_body := redirectS R f.fn_body }))
      | d => d) ++ xs.filterMap Variant.definition }

/-! ## The check -/

/-- The objects for the imports. -/
def imports (xs : List Variant) : List Object := xs.map fun x => .external x.id x.type

/-- The table of the unit with its imports. -/
def wideTable (st : C2C.State) (p : C.program) (N : Names) (xs : List Variant) : Table :=
  { tableOf st p N with
    global := fun i => match xs.find? (·.id.stamp == i) with
      | some x => some x.atom
      | none => (tableOf st p N).global i
    variants := xs }

/-- The check of a unit with the imports `xs`. It runs the initializers of
    the unit, but no function. -/
def checkWide (st : C2C.State) (p : C.program) (os : List Object) (xs : List Variant)
    (tp : Csyntax.program) : Bool :=
  match mains p, startOf p os (interned st.atoms p), startOf p (os ++ imports xs) (interned st.atoms p) with
  | [f], some I, some I' => widens os (os ++ imports xs) I I' &&
      fits (wideTable st p I'.names xs) (os ++ imports xs) f I' tp
  | _, _, _ => false

theorem imports_defined {xs : List Variant} : ∀ o ∈ imports xs, ∀ f, o ≠ .function f := by
  intro o ho f h
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp ho
  contradiction

/-- All functions of an accepted unit are in the fragment, and so is main. -/
theorem fits_flat {T : Table} {os : List Object} {f : C.fundef} {I : Start} {tp : Csyntax.program}
    {gs : List Block} (h : fits T os f I tp) (hN : T.names = I.names)
    (hp : place I.names os = some (gs, I.layout, I.mem)) (hC : I.code = calleeAt (gs.zip os)) :
    Flat I.names I.code ∧ nested f.fd_body = [] := by
  obtain ⟨xs, ys, m₀, rs, h⟩ := fits_sound h
  refine ⟨fun b g hg => ?_, ?_⟩
  · have hob : ∃ o, (gs.zip os).lookup b = some o := by
      rw [hC] at hg
      unfold calleeAt at hg
      cases h : (gs.zip os).lookup b with
      | none => rw [h] at hg; contradiction
      | some o => exact ⟨o, rfl⟩
    obtain ⟨o, ho⟩ := hob
    obtain ⟨xs', ys', hxs, _, _, _, _, _, hs', _, hc⟩ := place_sized hp
    rw [h.sizes] at hxs; cases hxs
    have hb := hc _ _ ho
    obtain ⟨e, he⟩ := hs' _ b hb
    obtain ⟨a, c, b', _, hc, _, hr⟩ := placed_symbol h.placed he
    rw [hb] at hc; cases hc
    cases (h.data _ hr).2.2 _ hg with
    | defined ht _ =>
      obtain ⟨h₁, h₂, _⟩ := trFun_inv ht
      rw [hN] at h₂
      exact ⟨h₁, h₂⟩
  · obtain ⟨f', _, hf, _⟩ := h.main
    exact (trFun_inv hf).1

theorem checkWide_behaviors [ExternalCalls] {st : C2C.State} {p : C.program} {os : List Object}
    {xs : List Variant} {tp : Csyntax.program} (h : checkWide st p os xs tp) {X : Model} (hX : Agrees X)
    (hP : xs = [] ∨ Plain X) {f : C.fundef} (hf : mains p = [f]) {I : Start}
    (hI : startOf p os (interned st.atoms p) = some I) {n : Nat} {r : Int32 × Trace}
    (run : runLinkedMain X n I f = some r) :
    ∀ beh, ProgramBehaves (Csem.semantics tp) beh ↔ beh = .Terminates r.2 r.1 := by
  simp only [checkWide, hf, hI] at h
  split at h <;> try contradiction
  rename_i g I₀ I' hg hI₀ hI'
  cases hg; cases hI₀
  simp only [Bool.and_eq_true] at h
  obtain ⟨hw, h⟩ := h
  obtain ⟨N, hN, hI⟩ := Option.bind_eq_some_iff.mp hI
  obtain ⟨⟨gs, Λ, m⟩, hp, hI⟩ := Option.bind_eq_some_iff.mp hI
  cases hI
  obtain ⟨N', hN', hI'⟩ := Option.bind_eq_some_iff.mp hI'
  rw [hN] at hN'; cases hN'
  obtain ⟨⟨gs', Λ', m'⟩, hp', hI'⟩ := Option.bind_eq_some_iff.mp hI'
  cases hI'
  obtain ⟨hflat, hnest⟩ := fits_flat h rfl hp' rfl
  exact fits_behaviors (T := wideTable st p N xs) hX hP h hp' rfl rfl atomOf_injective
    (widens_run hX.natural hw hp hp' hflat hnest run)

/-- The check of a converted unit whose calls may have arguments beyond the
    parameters. `tp` is a program with the imports `xs`. -/
def wideUnit (st : C2C.State) (p : C.program) (xs : List Variant) (tp : Csyntax.program) : Bool :=
  match objects p with
  | some os => checkWide st p (os ++ externals p os) xs tp
  | none => false

/-- **Exact Csem behaviours with variable arguments.** The program `tp` has
    an import for each kind of call with arguments beyond the parameters.
    Every execution, in any evaluation order, makes the events of the typed
    run and returns its result. -/
theorem wideUnit_behaviors [ExternalCalls] {st : C2C.State} {p : C.program} {xs : List Variant}
    {tp : Csyntax.program} (h : wideUnit st p xs tp) {X : Model} (hX : Agrees X)
    (hP : xs = [] ∨ Plain X) {t : Trace} {r : Int32} (run : Behaves X p t r) :
    ∀ beh, ProgramBehaves (Csem.semantics tp) beh ↔ beh = .Terminates t r := by
  obtain ⟨n, run⟩ := (Behaves.atoms .default (interned_distinct st.atoms p)).mp run
  obtain ⟨I, hI, run⟩ := Option.bind_eq_some_iff.mp run
  split at run <;> try contradiction
  rename_i f hf
  obtain ⟨N, hN, hI⟩ := Option.bind_eq_some_iff.mp hI
  obtain ⟨os, hos, hI⟩ := Option.bind_eq_some_iff.mp hI
  obtain ⟨⟨gs, Λ, m⟩, hp, hI⟩ := Option.bind_eq_some_iff.mp hI
  cases hI
  simp only [wideUnit, hos] at h
  refine checkWide_behaviors h hX hP hf (I := ⟨N, Λ, _, m⟩) ?_ run
  simp only [startOf, hN, hp, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

end LCC.Cfrontend.C2CProof.Objects
